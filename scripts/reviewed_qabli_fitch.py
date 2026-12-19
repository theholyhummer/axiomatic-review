"""Exact reviewed Qabli rail repairs after exhaustive layout; never change proof text."""
import hashlib
import json
from pathlib import Path


W = "{http://schemas.openxmlformats.org/wordprocessingml/2006/main}"
PID = "{http://schemas.microsoft.com/office/word/2010/wordml}paraId"
LEDGER = Path(__file__).resolve().parents[1] / "review/qabli-one-ordered-native-review.json"
EDGES = ("top", "left", "bottom", "right", "insideH", "insideV")
MARKERS = frozenset(("4951E66D", "738E0F58"))

# All rows from each original number to discharge. A fingerprint includes the
# visible number run sequence, paraId and the exact reviewed text run sequence.
SCOPES = (
    ("4951E66D",
     ("4951E66D", "6601B74A", "6AE18DF6", "6A100EC6", "0513BE3D", "6175EABF"),
     "bf7167de1e8974cfc8f21b31bf10a03568aa5994ebda7c3926c71a56cbc97007",
     frozenset((0, 1, 2, 3)), "connect", 0),
    ("52126CBD",
     ("738E0F58", "2BEF9589", "21487845", "743ABE30", "0C9F3073", "52126CBD", "27E27B02"),
     "d225fcbd0077ad473a124537c11e5ec3a4b2fc3c9298f8c405498a2e0c5aa81c",
     frozenset(), "inline", 5),
)


def require(ok, problem):
    if not ok:
        raise ValueError(f"Reviewed Qabli Fitch: {problem}")


def text_runs(element):
    return [n.text or "" for n in element.iter(W + "t")]


def only(element, query):
    nodes = element.findall(query)
    require(len(nodes) == 1, f"expected one {query}, found {len(nodes)}")
    return nodes[0]


def edge_node(cell, side):
    return only(cell, W + "tcPr/" + W + "tcBorders/" + W + side)


def visible_edges(cell):
    border = only(cell, W + "tcPr/" + W + "tcBorders")
    require({c.tag for c in border} == {W + k for k in EDGES} and len(border) == len(EDGES),
            "cell does not have the exact six border properties")
    visible = set()
    for side in EDGES:
        node = edge_node(cell, side)
        nil = {W + "val": "nil"}
        line = {W + "val": "single", W + "sz": "5", W + "color": "555555", W + "space": "0"}
        require(dict(node.attrib) in (nil, line), f"unexpected border on {side}")
        require(len(node) == 0 and node.text is None, f"unexpected content on border {side}")
        if dict(node.attrib) == line:
            visible.add(side)
    return visible


def measure(cell):
    width = only(cell, W + "tcPr/" + W + "tcW")
    require(width.get(W + "type") == "dxa", "non-twip cell")
    spans = cell.findall(W + "tcPr/" + W + "gridSpan")
    require(len(spans) <= 1, "multiple cell spans")
    require(not cell.findall(W + "tcPr/" + W + "vMerge")
            and not cell.findall(W + "tcPr/" + W + "hMerge"), "unexpected merge")
    return int(width.get(W + "w")), int(spans[0].get(W + "val")) if spans else 1


def empty_rail(cell):
    require([c.tag for c in cell] == [W + "tcPr", W + "p"], "unexpected rail objects")
    p = cell[-1]
    allowed = {W + k for k in ("p", "pPr", "bidi", "snapToGrid", "spacing", "ind", "jc",
                                "r", "rPr", "rFonts", "sz", "szCs", "rtl", "lang", "t")}
    require(not p.attrib and all(n.tag in allowed and not n.text and not n.tail for n in p.iter()),
            "rail contains non-geometry material")


def locate_profile(root, ledger_path):
    ledger = json.loads(ledger_path.read_text(encoding="utf-8"))["paragraphs"]
    enabled = MARKERS & ledger.keys()
    if not enabled:
        return None
    require(enabled == MARKERS, f"incomplete B59 source: {sorted(enabled)}")
    return locate_linear_scopes(root, SCOPES)


def locate_linear_scopes(root, scopes, approved_rows=None):
    body = only(root, W + "body")
    expected_anchors = {pid for _, ids, *_ in scopes for pid in ids}
    seen = {}
    for p in body.iter(W + "p"):
        pid = p.get(PID)
        if pid in expected_anchors:
            require(pid not in seen, f"duplicate paragraph {pid}")
            seen[pid] = p
    require(seen.keys() == expected_anchors, f"missing anchors {sorted(expected_anchors - seen.keys())}")
    result = []
    for target, ids, fingerprint, active, kind, n in scopes:
        table = next(seen[target].iterancestors(W + "tbl"), None)
        require(table is not None and table.getparent() is body, f"{target}: not a direct body table")
        require(only(table, W + "tblPr/" + W + "tblCaption").get(W + "val") == "QabliFitch",
                f"{target}: wrong carrier caption")
        require([c.get(W + "w") for c in table.findall(W + "tblGrid/" + W + "gridCol")]
                == ["760", "175", "9531"], f"{target}: wrong carrier columns")
        proof_rows = table.findall(W + "tr")
        require(len(proof_rows) == len(ids), f"{target}: wrong row count")
        exact = []
        pending = None
        for i, (row, pid) in enumerate(zip(proof_rows, ids, strict=True)):
            cells = row.findall(W + "tc")
            require(len(cells) in (2, 3), f"{pid}: wrong cell count")
            p = only(cells[-1], W + "p")
            require(p is seen[pid], f"{pid}: wrong proof order or cell")
            require(not any(p.get(PID) for c in cells[:-1] for p in c.iter(W + "p")),
                    f"{pid}: anchored paragraph in number/rail cell")
            runs = text_runs(p)
            if approved_rows is not None:
                require(runs == approved_rows[pid]["after"], f"{pid}: Word differs from approved runs")
            exact.append((pid, text_runs(only(cells[0], W + "p")), runs))
            widths = [measure(c) for c in cells]
            edges = [visible_edges(c) for c in cells]
            linear = len(cells) == 2
            require(widths == ([(760, 1), (9706, 2)] if linear else
                               [(760, 1), (175, 1), (9531, 1)]), f"{pid}: changed geometry")
            if not linear:
                empty_rail(cells[1])
            if i == n:
                if kind == "connect":
                    require(not linear and edges in ([set(), {"right"}, {"bottom"}],
                                                      [set(), {"right", "bottom"}, {"bottom"}]),
                            f"{pid}: unexpected premise opening")
                    pending = "bottom" not in edges[1]
                else:
                    require(edges == ([set(), set()] if linear else [set(), {"right"}, {"bottom"}]),
                            f"{pid}: unexpected inline premise")
                    pending = not linear
                result.append((target, kind, row, cells, pending))
            elif i in active:
                require(not linear and edges == [set(), {"right"}, set()], f"{pid}: interrupted rail")
            else:
                require(linear and edges == [set(), set()], f"{pid}: unexpected root/discharge rails")
        sig = hashlib.sha256(json.dumps(exact, ensure_ascii=False, separators=(",", ":")).encode()).hexdigest()
        require(sig == fingerprint, f"{target}: reviewed number/text fingerprint drift")
    return result


# Optional theorem 6 profile: never runs unless its *own* exact revised source
# is selected. It is neither inferred from numbering nor inherited from 4/5.
TH6_OUTER = ("7D66EB56", "705F4165", "115CA2F9", "29E4F7DC", "50057EC0", "7DDC5EB1")
TH6_FIRST = ("0A29AF6E", "7C3BBDA3", "1AE71CA4")
TH6_SECOND = ("2F426DF6", "22813A8E")
TH6_ROOT_END = ("52B0184D", "48A11D16")
TH6_SEQUENCE = TH6_OUTER + TH6_FIRST + TH6_SECOND + TH6_ROOT_END
TH6_MARKERS = frozenset(("7D66EB56", "705F4165", "7DDC5EB1", "0A29AF6E", "2F426DF6", "48A11D16"))
TH6_APPROVED = "9fe1628b4c95ddb93697bc23d5f57be6287414be16ab9b5e1df29f398b0a3b7d"


def locate_theorem6(root, ledger_path):
    rows = json.loads(ledger_path.read_text(encoding="utf-8"))["paragraphs"]
    markers = TH6_MARKERS & rows.keys()
    if not markers:
        return None
    require(markers == TH6_MARKERS and set(TH6_SEQUENCE) <= rows.keys(), "incomplete theorem 6 source")
    body = only(root, W + "body")
    unique = {}
    for p in body.iter(W + "p"):
        pid = p.get(PID)
        if pid in TH6_SEQUENCE:
            require(pid not in unique, f"theorem 6 duplicate paragraph {pid}")
            unique[pid] = p
    require(set(unique) == set(TH6_SEQUENCE), "theorem 6 missing paragraphs")
    outer = next(unique[TH6_OUTER[0]].iterancestors(W + "tbl"), None)
    require(outer is not None and outer.getparent() is body, "theorem 6 no direct outer carrier")
    observed = []
    todo = []

    def caption(table):
        return only(table, W + "tblPr/" + W + "tblCaption").get(W + "val")

    def grid(table):
        return [c.get(W + "w") for c in table.findall(W + "tblGrid/" + W + "gridCol")]

    def check_row(row, widths):
        cells = row.findall(W + "tc")
        require([measure(c) for c in cells] == widths, "theorem 6 row widths changed")
        edges = [visible_edges(c) for c in cells]
        return cells, edges

    def add_row(pid, cells):
        p = only(cells[-1], W + "p")
        require(p is unique[pid], f"theorem 6 wrong order at {pid}")
        require(not any(x.get(PID) for c in cells[:-1] for x in c.iter(W + "p")),
                f"theorem 6 displaced numbered anchor {pid}")
        runs = text_runs(p)
        require(runs == rows[pid]["after"], f"theorem 6 source Word runs differ at {pid}")
        observed.append((pid, text_runs(only(cells[0], W + "p")), runs))

    def scoped_row(row, pid, widths, opening=None):
        cells, edges = check_row(row, widths)
        add_row(pid, cells)
        empty_rail(cells[1])
        old_tail = {"bottom"} if opening == "join" else set()
        complete = [set(), {"right", "bottom"}, {"bottom"}]
        if opening:
            require(edges in ([set(), {"right"}, old_tail], complete),
                    f"theorem 6 invalid opening geometry at {pid}")
            todo.append((pid, cells, edges != complete, opening == "add"))
        else:
            require(edges == [set(), {"right"}, set()], f"theorem 6 interrupted rail at {pid}")

    require(caption(outer) == "QabliFitch" and grid(outer) == ["760", "175", "175", "9356"],
            "theorem 6 invalid outer carrier")
    carrier_rows = outer.findall(W + "tr")
    require(len(carrier_rows) == 9, "theorem 6 expected nine outer rows")
    root_widths = [(760, 1), (9706, 3)]
    outer_widths = [(760, 1), (175, 1), (9531, 2)]
    for i, pid in enumerate(TH6_OUTER):
        if i == 0:
            cells, edges = check_row(carrier_rows[0], root_widths)
            require(edges == [set(), set()], "theorem 6 root has a rail")
            add_row(pid, cells)
        else:
            scoped_row(carrier_rows[i], pid, outer_widths, "join" if i == 1 else None)
    cells, edges = check_row(carrier_rows[6], outer_widths)
    require(edges == [set(), {"right"}, set()], "theorem 6 outer rail does not span both branches")
    empty_rail(cells[1])
    before_split, split, after_split = (
        cells[-1].findall(W + "tbl") if len(cells[-1].findall(W + "tbl")) == 3 else (None,) * 3
    )
    require(before_split is not None and [caption(t) for t in (before_split, split, after_split)] ==
            ["QabliDivisionConnector", "QabliExhaustiveDivision", "QabliDivisionConnector"],
            "theorem 6 missing native stem, split or rejoin")
    connectors = (
        (before_split, [[set(), {"right"}, set(), set()], [{"right"}, {"top"}, {"top", "right"}, set()]]),
        (after_split, [[{"right"}, {"bottom"}, {"bottom", "right"}, set()], [set(), {"right"}, set(), set()]]),
    )
    for table, expected in connectors:
        require(grid(table) == ["2382", "2382", "2382", "2385"], "theorem 6 connector columns changed")
        records = table.findall(W + "tr")
        require(len(records) == 2 and not any(p.get(PID) for p in table.iter(W + "p"))
                and not any(text_runs(table)), "theorem 6 connector contains proof material")
        for row, want in zip(records, expected, strict=True):
            # Connector rows reserve all four grid cells as geometry, no text.
            cc, found = check_row(row, [(2382, 1), (2382, 1), (2382, 1), (2385, 1)])
            require(found == want, "theorem 6 connector rails changed")
    require(grid(split) == ["4765", "4766"], "theorem 6 split widths changed")
    split_cells, split_edges = check_row(only(split, W + "tr"), [(4765, 1), (4766, 1)])
    require(split_edges == [set(), set()], "theorem 6 unexpected split border")
    for i, (cell, ids, width) in enumerate(zip(split_cells, (TH6_FIRST, TH6_SECOND), (3900, 3901), strict=True)):
        branch = only(cell, W + "tbl")
        require(caption(branch) == "QabliDivisionBranchProof" and grid(branch) == ["620", "125", str(width)],
                "theorem 6 branch carrier geometry changed")
        branch_rows = branch.findall(W + "tr")
        require(len(branch_rows) == len(ids), "theorem 6 branch rows changed")
        for j, (r, pid) in enumerate(zip(branch_rows, ids, strict=True)):
            scoped_row(r, pid, [(620, 1), (125, 1), (width, 1)], ("join","add")[i] if j == 0 else None)
    for i, pid in enumerate(TH6_ROOT_END, 7):
        cells, edges = check_row(carrier_rows[i], root_widths)
        require(edges == [set(), set()], f"theorem 6 residual rail after discharge at {pid}")
        add_row(pid, cells)
    require(hashlib.sha256(json.dumps(observed, ensure_ascii=False, separators=(",", ":")).encode()).hexdigest()
            == TH6_APPROVED, "theorem 6 exact approved numbered runs drift")
    return todo

# B60's two linear scopes are independent of any later proof work.
# Every numbered row is reviewed; a partial ledger never activates the repair.
TH11_12_SCOPES = (
    ("18B98019",
     ("18B98019", "1F740957", "4197024E", "594050E9", "136CEE0A", "54F49E9E",
      "4775FAF3", "1429172B", "076A8CC3", "1DA6DAE6", "25287D07"),
     "85c23331a9767138af94ab968067212df3b07ee01ede8e460ab0ec116a193fe3",
     frozenset(range(9)), "connect", 0),
    ("27069096",
     ("26FDB4CB", "6E0D8E75", "191F1FFC", "5A1AB53A", "4DA75221", "27069096",
      "41E580BE", "1C88BFFC"),
     "112f86ef68a17ceaab6f765f4afbfec6a181fcaa48b2f1c5b5903a428c5b49d0",
     frozenset((5, 6)), "connect", 5),
)
TH11_12_SEQUENCE = tuple(pid for _, ids, *_ in TH11_12_SCOPES for pid in ids)
TH11_12_LEDGER = "41389cc5bd6dc640a6afa6b963cb89b7b8339414575b44caf79625427ec251ac"


def locate_theorems_11_12(root, ledger_path):
    rows = json.loads(ledger_path.read_text(encoding="utf-8"))["paragraphs"]
    reviewed = set(TH11_12_SEQUENCE) & rows.keys()
    if not reviewed:
        return None
    require(reviewed == set(TH11_12_SEQUENCE), "incomplete B60 theorem 11/12 source")
    require(all(isinstance(rows[pid], dict) and
                all(isinstance(rows[pid].get(k), list) and
                    all(isinstance(v, str) for v in rows[pid][k])
                    for k in ("before", "after"))
                for pid in TH11_12_SEQUENCE), "invalid B60 theorem 11/12 run arrays")
    exact = [(pid, rows[pid]["before"], rows[pid]["after"]) for pid in TH11_12_SEQUENCE]
    digest = hashlib.sha256(json.dumps(exact, ensure_ascii=False, separators=(",", ":")).encode()).hexdigest()
    require(digest == TH11_12_LEDGER, "B60 theorem 11/12 exact source fingerprint drift")
    return locate_linear_scopes(root, TH11_12_SCOPES, rows)


# Theorem 14 (B61) owns one connected opening.  The first numbered step
# is at root; 2–7 form one reductio and 8 discharges it back at root.
# This profile is independent of the held theorem 13 and every B59/B60 profile.
TH14_SEQUENCE = (
    "43A683AB", "66160AAA", "76A409E6", "0E1CBD36", "7F936F72",
    "56275668", "3E2AC67F", "0A0DD380", "4F77956A",
)
TH14_SCOPES = (
    ("66160AAA", TH14_SEQUENCE,
     "1fd6ececee20e5e0f1f1099750820e0838f405bc3ed4e644d58fc5940f0b8779",
     frozenset(range(1, 7)), "connect", 1),
)
TH14_LEDGER = "5cd646a51f5fb2398a994188937a8f7689d727906f5a62e04b3a8e6e7a735956"


def locate_theorem14(root, ledger_path):
    rows = json.loads(ledger_path.read_text(encoding="utf-8"))["paragraphs"]
    selected = set(TH14_SEQUENCE) & rows.keys()
    if not selected:
        return None
    require(selected == set(TH14_SEQUENCE), "incomplete B61 theorem 14 source")
    require(all(isinstance(rows[pid], dict) and
                all(isinstance(rows[pid].get(k), list) and
                    all(isinstance(v, str) for v in rows[pid][k])
                    for k in ("before", "after"))
                for pid in TH14_SEQUENCE), "invalid B61 theorem 14 run arrays")
    exact = [(pid, rows[pid]["before"], rows[pid]["after"]) for pid in TH14_SEQUENCE]
    digest = hashlib.sha256(json.dumps(exact, ensure_ascii=False, separators=(",", ":")).encode()).hexdigest()
    require(digest == TH14_LEDGER, "B61 theorem 14 exact source fingerprint drift")
    result = locate_linear_scopes(root, TH14_SCOPES, rows)
    table = result[0][2].getparent()
    for row in table.findall(W + "tr"):
        cells = row.findall(W + "tc")
        require([n.tag for n in row] == [W + "trPr"] + [W + "tc"] * len(cells) and
                all([n.tag for n in cell] == [W + "tcPr", W + "p"] for cell in cells),
                "B61 theorem 14 found a non-linear proof object")
    return result


# B62 certifies exactly three linear reductios, not any held proofs or objections.
# m16: step 1 is root, scope 2–6, discharge 7.
# m18: scope 1–6, discharge 7.  m19: scope 1–5, discharge 6.
TH16_18_19_SCOPES = (
    ("1A0ECAD6",
     ("113E31F2", "1A0ECAD6", "448836E1", "38AE25FD", "0BF422FF", "2FEF3A13", "0793AF8A", "7944F2D5"),
     "76416028fc163f59938de107a86270e4e5fed9fc812be3632993c1c82a527925", frozenset(range(1, 6)), "connect", 1),
    ("2AAB306A",
     ("2AAB306A", "046D1CC4", "68F53EE7", "237B0A7F", "424E772A", "573E559B", "0D6702DD", "43E58CCF"),
     "d8973046028e26a4d7ec18d9acfa1bd60c72eac5fe16359eca9d0ed7f41bd2ee", frozenset(range(6)), "connect", 0),
    ("68A2A510",
     ("68A2A510", "42A3353A", "0A3DB775", "7CB3BE9E", "16A4BFAB", "4959B7CC", "462F3FAC"),
     "6289c2f1c3f3feaf3de0a03a2b5c7f05e5420fd40f2cdebe39c51c221d46cebc", frozenset(range(5)), "connect", 0),
)
TH16_18_19_SEQUENCE = tuple(pid for _, ids, *_ in TH16_18_19_SCOPES for pid in ids)
TH16_18_19_LEDGER = "5666e7f8e088a6f011640efa745d78ca7e4e91c9b9ae3a0f340371b4d9f297d5"


def locate_theorems_16_18_19(root, ledger_path):
    rows = json.loads(ledger_path.read_text(encoding="utf-8"))["paragraphs"]
    reviewed = set(TH16_18_19_SEQUENCE) & rows.keys()
    if not reviewed:
        return None
    require(reviewed == set(TH16_18_19_SEQUENCE), "incomplete B62 theorem 16/18/19 source")
    require(all(isinstance(rows[pid], dict) and
                all(isinstance(rows[pid].get(k), list) and
                    all(isinstance(v, str) for v in rows[pid][k])
                    for k in ("before", "after"))
                for pid in TH16_18_19_SEQUENCE), "invalid B62 theorem 16/18/19 run arrays")
    exact = [(pid, rows[pid]["before"], rows[pid]["after"]) for pid in TH16_18_19_SEQUENCE]
    digest = hashlib.sha256(json.dumps(exact, ensure_ascii=False, separators=(",", ":")).encode()).hexdigest()
    require(digest == TH16_18_19_LEDGER, "B62 theorem 16/18/19 exact source fingerprint drift")
    result = locate_linear_scopes(root, TH16_18_19_SCOPES, rows)
    tables = [row.getparent() for _, _, row, _, _ in result]
    body = only(root, W + "body")
    indexes = [body.index(table) for table in tables]
    require(indexes == sorted(set(indexes)), "B62 theorem 16/18/19 proof carriers out of order")
    for table in tables:
        require([element.tag for element in table] ==
                [W + "tblPr", W + "tblGrid"] + [W + "tr"] * len(table.findall(W + "tr")),
                "B62 theorem 16/18/19 found a non-linear table object")
        for row in table.findall(W + "tr"):
            cells = row.findall(W + "tc")
            require([element.tag for element in row] == [W + "trPr"] + [W + "tc"] * len(cells) and
                    all([element.tag for element in cell] == [W + "tcPr", W + "p"] for cell in cells),
                    "B62 theorem 16/18/19 found a non-linear proof object")
    pending = sum(change for *_, change in result)
    require(pending in (0, len(result)), "partial old/new B62 theorem 16/18/19 geometry")
    return result


def repair_reviewed_qabli_fitch(root, ledger_path=LEDGER):
    profile = locate_profile(root, ledger_path)
    th6 = locate_theorem6(root, ledger_path)
    th11_12 = locate_theorems_11_12(root, ledger_path)
    th14 = locate_theorem14(root, ledger_path)
    th16_18_19 = locate_theorems_16_18_19(root, ledger_path)
    if profile is None and th6 is None and th11_12 is None and th14 is None and th16_18_19 is None:
        return None
    todo = [(pid, kind, row, cells) for pid, kind, row, cells, pending in (profile or []) if pending]
    todo6 = [(pid, cells, needs_body) for pid, cells, pending, needs_body in (th6 or []) if pending]
    todo11_12 = [(pid, kind, row, cells) for pid, kind, row, cells, pending in (th11_12 or []) if pending]
    require(len(todo) in (0, len(profile or [])), "partial old/new geometry; refuse to normalize")
    require(len(todo6) in (0, len(th6 or [])), "partial old/new theorem 6 geometry; refuse to normalize")
    require(len(todo11_12) in (0, len(th11_12 or [])), "partial old/new theorem 11/12 geometry; refuse to normalize")
    todo14 = [(pid, kind, row, cells) for pid, kind, row, cells, pending in (th14 or []) if pending]
    todo16_18_19 = [(pid, kind, row, cells)
                   for pid, kind, row, cells, pending in (th16_18_19 or []) if pending]
    for _, kind, row, cells in todo + todo11_12 + todo14 + todo16_18_19:
        body_bottom = edge_node(cells[-1], "bottom")
        if kind == "connect":
            edge_node(cells[1], "bottom").attrib.update(body_bottom.attrib)
        else:
            body_props = only(cells[-1], W + "tcPr")
            width = only(body_props, W + "tcW")
            width.set(W + "w", "9706")
            span = body_props.makeelement(W + "gridSpan", {W + "val": "2"})
            body_props.insert(body_props.index(width) + 1, span)
            body_bottom.attrib.clear()
            body_bottom.set(W + "val", "nil")
            row.remove(cells[1])
    for _, cells, needs_body in todo6:
        # The unchanged right rail already supplies the exact native line style.
        base = edge_node(cells[1], "right").attrib
        edge_node(cells[1], "bottom").attrib.update(base)
        if needs_body:
            edge_node(cells[-1], "bottom").attrib.update(base)
    report = check_reviewed_qabli_fitch(root, ledger_path)
    return {**report, "changed": [pid for pid, *_ in todo] + [pid for pid, *_ in todo6]
            + [pid for pid, *_ in todo11_12] + [pid for pid, *_ in todo14]
            + [pid for pid, *_ in todo16_18_19]}


def check_reviewed_qabli_fitch(root, ledger_path=LEDGER):
    profile = locate_profile(root, ledger_path)
    th6 = locate_theorem6(root, ledger_path)
    th11_12 = locate_theorems_11_12(root, ledger_path)
    th14 = locate_theorem14(root, ledger_path)
    th16_18_19 = locate_theorems_16_18_19(root, ledger_path)
    if profile is None and th6 is None and th11_12 is None and th14 is None and th16_18_19 is None:
        return None
    active = []
    ids = []
    if profile is not None:
        require(not any(pending for *_, pending in profile), "final document still has a legacy rail")
        active.append("B59-th4-th5")
        ids.extend(pid for pid, *_ in profile)
    if th6 is not None:
        require(not any(pending for _, _, pending, _ in th6), "final theorem 6 still has a legacy opening")
        active.append("B59-th6")
        ids.extend(pid for pid, *_ in th6)
    if th11_12 is not None:
        require(not any(pending for *_, pending in th11_12), "final theorem 11/12 still has a legacy opening")
        active.append("B60-th11-th12")
        ids.extend(pid for pid, *_ in th11_12)
    if th14 is not None:
        require(not any(pending for *_, pending in th14), "final theorem 14 still has a legacy opening")
        active.append("B61-th14")
        ids.extend(pid for pid, *_ in th14)
    if th16_18_19 is not None:
        require(not any(pending for *_, pending in th16_18_19),
                "final B62 theorem 16/18/19 still has a legacy opening")
        active.append("B62-th16-th18-th19")
        ids.extend(pid for pid, *_ in th16_18_19)
    return {"status": "verified", "profile": "+".join(active), "rows": ids}
