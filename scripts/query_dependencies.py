#!/usr/bin/env python3
"""Follow source-labeled citations back to their dependents."""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
import json
from pathlib import Path


def read_jsonl(path: Path):
    with path.open(encoding="utf-8") as stream:
        for raw in stream:
            yield json.loads(raw)


def reachable(seeds: set[str], adj: dict[str, set[str]]) -> dict[str, int]:
    distances = dict.fromkeys(seeds, 0)
    queue = deque(sorted(seeds))
    while queue:
        current = queue.popleft()
        for child in sorted(adj[current]):
            if child not in distances:
                distances[child] = distances[current] + 1
                queue.append(child)
    return {key: dist for key, dist in distances.items() if dist > 0}


def impact(graph: Path, locators: list[str]) -> dict:
    nodes = {r["id"]: r for r in read_jsonl(graph / "nodes.jsonl")}
    rows = list(read_jsonl(graph / "references.jsonl"))
    incoming = {r["target"]: r for r in read_jsonl(graph / "incoming_references.jsonl")}
    edges = list(read_jsonl(graph / "cross_scope_edges.jsonl"))
    reverse_nodes = defaultdict(set)
    reverse_scopes = defaultdict(set)
    for edge in edges:
        reverse_scopes[edge["cited_scope"]].add(edge["dependent_scope"])
    for row in rows:
        if row["classification"] in {"declared_citation", "parenthetical_label"} and row["source_role"] == "main":
            for target in row["targets"]:
                reverse_nodes[target].add(row["source"])
    resolved = {}
    for locator in locators:
        keys = {ident for ident, node in nodes.items() if node["paragraph"] == locator}
        if locator in nodes:
            keys.add(locator)
        if not keys:
            raise ValueError(f"Unknown source locator: {locator}")
        resolved[locator] = keys

    result = {}
    for locator, keys in resolved.items():
        direct = []
        possible = []
        for target in sorted(keys):
            refs = incoming.get(target)
            for evidence in refs["unique_address_evidence"] if refs else []:
                row = rows[evidence - 1]
                direct.append(evidence_item(evidence, row, target))
            for evidence in refs["possible_address_evidence"] if refs else []:
                row = rows[evidence - 1]
                possible.append(evidence_item(evidence, row, target))
        internal = reachable(keys, reverse_nodes)
        scopes = {nodes[key]["scope"] for key in keys}
        scope_impact = reachable(scopes, reverse_scopes)
        result[locator] = {
            "nodes": sorted(keys),
            "containing_scopes": sorted(scopes),
            "direct_unique_address_uses": direct,
            "direct_possible_address_uses": possible,
            "main_citation_reach": internal,
            "main_scope_citation_reach": scope_impact,
        }
    return result


def evidence_item(index: int, row: dict, target: str) -> dict:
    return {
        "evidence": index, "target": target, "dependent": row["source"],
        "paragraph": row["source_paragraph"], "raw": row["raw"],
        "classification": row["classification"], "role": row["source_role"],
        "self": target == row["source"],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("locators", nargs="+")
    parser.add_argument("--graph", type=Path, default=Path("data/dependencies"))
    args = parser.parse_args()
    print(json.dumps(impact(args.graph, args.locators), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
