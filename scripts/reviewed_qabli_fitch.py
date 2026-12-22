"""Exact reviewed Qabli rail repairs after exhaustive layout; never change proof text."""
import hashlib
import json
from copy import deepcopy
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


# B63's direct carriers and M23's already-authored nested split have different
# regeneration histories.  In later reruns the restore pass may keep M23's
# completed parent opening while restoring the ordinary carriers to legacy.
B63_ALL_IDS = ('22E48B28',
 '34BB2FCF',
 '0C25ED79',
 '2613E332',
 '63FFBD65',
 '6511A96D',
 '719D9D5A',
 '46AA6EF8',
 '137001E1',
 '4B04C9CA',
 '11BE14F1',
 '509730F5',
 '533E08DC',
 '0DE6C24E',
 '68B8F0C4',
 '19F98584',
 '1483EB87',
 '23EF53F7',
 '2F74EDDE',
 '33D62DE6',
 '3AAB98A3',
 '640B7503',
 '2E64EFAF',
 '714BD793',
 '059A1BCA',
 '0428D1C1',
 '2D038386',
 '7AD97E2C',
 '04CA5DAB',
 '62780A03',
 '32250B54',
 '617BF9DA',
 '6C2CFCE1',
 '14EE3808',
 '11E83ACA',
 '15240D7C',
 '23260712',
 '04E9F9C9',
 '1F2048FF',
 '349D2239',
 '0B36B868',
 '4D4D1D23',
 '515FBE49',
 '6113D740',
 '51359F32',
 '11291F0D',
 '7199000C',
 '15A3D3C2',
 '48FF75A5',
 '771404B4',
 '5605540B',
 '2575FE24',
 '3AA3843E',
 '2E151E35',
 '7B34AF5E',
 '2F389A5E',
 '2986CD4F',
 '337F1C47')
B63_IDS = ('22E48B28',
 '34BB2FCF',
 '0C25ED79',
 '2613E332',
 '63FFBD65',
 '6511A96D',
 '719D9D5A',
 '46AA6EF8',
 '137001E1',
 '4B04C9CA',
 '11BE14F1',
 '509730F5',
 '533E08DC',
 '0DE6C24E',
 '68B8F0C4',
 '19F98584',
 '1483EB87',
 '23EF53F7',
 '2F74EDDE',
 '33D62DE6',
 '3AAB98A3',
 '640B7503',
 '2E64EFAF',
 '714BD793',
 '059A1BCA',
 '0428D1C1',
 '2D038386',
 '7AD97E2C',
 '04CA5DAB',
 '62780A03',
 '32250B54',
 '617BF9DA',
 '6C2CFCE1',
 '14EE3808',
 '11E83ACA',
 '15240D7C',
 '23260712',
 '04E9F9C9',
 '1F2048FF',
 '349D2239',
 '0B36B868',
 '4D4D1D23',
 '515FBE49',
 '6113D740',
 '51359F32',
 '11291F0D',
 '7199000C',
 '15A3D3C2',
 '48FF75A5',
 '771404B4',
 '5605540B',
 '2575FE24',
 '3AA3843E',
 '2E151E35',
 '7B34AF5E',
 '2F389A5E',
 '2986CD4F',
 '337F1C47')
B63_ORDER = ('22E48B28', '509730F5', '2E64EFAF', '617BF9DA', '515FBE49', '771404B4')
B63_LINEAR = (('22E48B28',
  ('22E48B28',
   '34BB2FCF',
   '0C25ED79',
   '2613E332',
   '63FFBD65',
   '6511A96D',
   '719D9D5A',
   '46AA6EF8',
   '137001E1',
   '4B04C9CA',
   '11BE14F1'),
  'b00b62c87037e6c71e1896ab149c7244da75405c0f9c90abbb0b7c5a8bdc35b1',
  frozenset({0, 1, 2, 3, 4, 5, 6, 7, 8}),
  'connect',
  0),
 ('509730F5',
  ('509730F5',
   '533E08DC',
   '0DE6C24E',
   '68B8F0C4',
   '19F98584',
   '1483EB87',
   '23EF53F7',
   '2F74EDDE',
   '33D62DE6',
   '3AAB98A3',
   '640B7503'),
  'cf666412cd263a51f8390376255fc70312b3c5267774d1a70f6abe6170b1893a',
  frozenset({0, 1, 2, 3, 4, 5, 6, 7, 8}),
  'connect',
  0),
 ('2E64EFAF',
  ('2E64EFAF',
   '714BD793',
   '059A1BCA',
   '0428D1C1',
   '2D038386',
   '7AD97E2C',
   '04CA5DAB',
   '62780A03',
   '32250B54'),
  '5aeacfe284167241f721997b0f33e959281e1954a99ba0bbb04940c4764112f3',
  frozenset({0, 1, 2, 3, 4, 5, 6}),
  'connect',
  0),
 ('515FBE49',
  ('515FBE49', '6113D740', '51359F32', '11291F0D', '7199000C', '15A3D3C2', '48FF75A5'),
  'd706614a02be288aa562496a6462fd04777973c9baaae672284b9101a25c4ca0',
  frozenset({0, 1, 2, 3, 4}),
  'connect',
  0),
 ('771404B4',
  ('771404B4',
   '5605540B',
   '2575FE24',
   '3AA3843E',
   '2E151E35',
   '7B34AF5E',
   '2F389A5E',
   '2986CD4F',
   '337F1C47'),
  '6d6c6ff8dfc07951fd4913e7d867acdc067b2bbd76d268320e9248eff63629cb',
  frozenset({0, 1, 2, 3, 4, 5, 6}),
  'connect',
  0))
B63_M23_IDS = ('617BF9DA',
 '6C2CFCE1',
 '14EE3808',
 '11E83ACA',
 '15240D7C',
 '23260712',
 '04E9F9C9',
 '1F2048FF',
 '349D2239',
 '0B36B868',
 '4D4D1D23')
B63_M23_AFTER = "7019c9aee63b9511718e1092f3a1999128a348173d23b4cbcbbb8a42ee59eac3"
B63_LEDGER = "5ca2cadc5a58b69215cecfe8b30d57be22f8d0ba1c03247ad677d54a5206ae34"


def b63_caption(node):
    return only(node, W + "tblPr/" + W + "tblCaption").get(W + "val")


def b63_grid(node):
    return [int(c.get(W + "w")) for c in node.findall(W + "tblGrid/" + W + "gridCol")]


def b63_row(row, widths, shape, error):
    cells = row.findall(W + "tc")
    require([measure(c) for c in cells] == widths and
            [visible_edges(c) for c in cells] == shape, error)
    return cells


def b63_locate_m23(root, approved_rows):
    # The right-hand first branch witnesses no law for the specified transfer
    # route. The left-hand second branch witnesses a law of prohibition there.
    # Neither nested one-step case opens a locally persistent hypothesis.
    body = only(root, W + "body")
    seen = {}
    for p in body.iter(W + "p"):
        pid = p.get(PID)
        if pid in B63_M23_IDS:
            require(pid not in seen, f"B63 M23 duplicate {pid}")
            seen[pid] = p
    require(set(seen) == set(B63_M23_IDS), "B63 M23 incomplete proof anchors")
    target = B63_M23_IDS[0]
    carrier = next(seen[target].iterancestors(W + "tbl"), None)
    require(carrier is not None and carrier.getparent() is body and
            b63_caption(carrier) == "QabliFitch" and b63_grid(carrier) == [760, 175, 9531],
            "B63 M23 parent carrier geometry changed")
    require([p.get(PID) for p in carrier.iter(W + "p") if p.get(PID)] == list(B63_M23_IDS),
            "B63 M23 branch order or proof-anchor inventory changed")
    rows = carrier.findall(W + "tr")
    require(len(rows) == 10, "B63 M23 expected nine direct rows and one split wrapper")

    observed = []
    def read_numbered(row, cells, pid):
        require(all([n.tag for n in cell] == [W + "tcPr", W + "p"] for cell in cells),
                f"B63 M23 {pid}: expected direct numbered cells")
        number = only(cells[0], W + "p")
        p = only(cells[-1], W + "p")
        require(p is seen[pid], f"B63 M23 {pid}: misplaced proof paragraph")
        runs = text_runs(p)
        require(runs == approved_rows[pid]["after"], f"B63 M23 {pid}: Word differs from approved after-runs")
        observed.append((pid, text_runs(number), runs))

    scoped_widths = [(760, 1), (175, 1), (9531, 1)]
    root_widths = [(760, 1), (9706, 2)]
    open_cells = rows[0].findall(W + "tc")
    opened = [visible_edges(c) for c in open_cells]
    require(opened in ([set(), {"right"}, {"bottom"}], [set(), {"right", "bottom"}, {"bottom"}])
            and [measure(c) for c in open_cells] == scoped_widths, "B63 M23 invalid parent opening")
    empty_rail(open_cells[1])
    read_numbered(rows[0], open_cells, target)
    for row, pid in zip(rows[1:4], B63_M23_IDS[1:4], strict=True):
        cells = b63_row(row, scoped_widths, [set(), {"right"}, set()],
                        f"B63 M23 {pid}: interrupted parent rail before split")
        empty_rail(cells[1])
        read_numbered(row, cells, pid)

    wrapper = b63_row(rows[4], scoped_widths, [set(), {"right"}, set()], "B63 M23 split parent rail changed")
    empty_rail(wrapper[0])
    empty_rail(wrapper[1])
    require([n.tag for n in wrapper[-1]] == [W+"tcPr", W+"tbl", W+"tbl", W+"tbl", W+"p"] and
            not any(text_runs(wrapper[-1][-1])) and wrapper[-1][-1].get(PID) is None,
            "B63 M23 split wrapper expected two connectors and one division")
    before, split, after = wrapper[-1].findall(W + "tbl")
    require([b63_caption(t) for t in (before, split, after)] ==
            ["QabliDivisionConnector", "QabliExhaustiveDivision", "QabliDivisionConnector"],
            "B63 M23 native split topology changed")
    connector_edges = (
        [[set(), {"right"}, set(), set()], [{"right"}, {"top"}, {"top", "right"}, set()]],
        [[{"right"}, {"bottom"}, {"bottom", "right"}, set()], [set(), {"right"}, set(), set()]],
    )
    for node, expected_edges in zip((before, after), connector_edges, strict=True):
        require(b63_grid(node) == [2382, 2382, 2382, 2385], "B63 M23 connector widths changed")
        connector_rows = node.findall(W + "tr")
        require(len(connector_rows) == 2, "B63 M23 connector rows changed")
        for r, shape in zip(connector_rows, expected_edges, strict=True):
            cc = b63_row(r, [(2382, 1), (2382, 1), (2382, 1), (2385, 1)], shape,
                         "B63 M23 connector line topology changed")
            for cell in cc:
                empty_rail(cell)
    direction = only(split, W + "tblPr/" + W + "bidiVisual")
    require(direction.get(W+"val", "1") in ("1", "true", "on") and b63_grid(split) == [4765, 4766],
            "B63 M23 split RTL order or widths changed")
    split_cells = b63_row(only(split, W+"tr"), [(4765, 1), (4766, 1)], [set(), set()],
                          "B63 M23 split cells changed")
    for cell, pid, width in zip(split_cells, B63_M23_IDS[4:6], (4025, 4026), strict=True):
        require([n.tag for n in cell] == [W+"tcPr", W+"tbl", W+"p"] and not any(text_runs(cell[-1]))
                and cell[-1].get(PID) is None, "B63 M23 nested native branch object changed")
        table = only(cell, W+"tbl")
        require(b63_caption(table) == "QabliDivisionBranchProof" and b63_grid(table) == [620, width],
                "B63 M23 native one-step branch widths changed")
        r = only(table, W+"tr")
        cc = b63_row(r, [(620, 1), (width, 1)], [set(), set()],
                     "B63 M23 introduced a local rail in a one-step branch")
        read_numbered(r, cc, pid)

    for j, (r, pid) in enumerate(zip(rows[5:], B63_M23_IDS[6:], strict=True)):
        under = j < 3
        cc = b63_row(r, scoped_widths if under else root_widths,
                     [set(), {"right"}, set()] if under else [set(), set()],
                     f"B63 M23 {pid}: broken resumed parent rail or root discharge")
        if under:
            empty_rail(cc[1])
        read_numbered(r, cc, pid)

    fingerprint = hashlib.sha256(json.dumps(observed, ensure_ascii=False, separators=(",", ":")).encode()).hexdigest()
    require(fingerprint == B63_M23_AFTER, "B63 M23 exact numbered proof/split fingerprint drift")
    return target, "connect", rows[0], open_cells, "bottom" not in opened[1]


def locate_b63_qabli(root, ledger_path):
    rows = json.loads(ledger_path.read_text(encoding="utf-8"))["paragraphs"]
    owned = set(B63_ALL_IDS) & rows.keys()
    if not owned:
        return None
    require(owned == set(B63_IDS), "incomplete or unprofiled B63 source")
    for pid in B63_IDS:
        record = rows[pid]
        require(isinstance(record, dict) and all(isinstance(record.get(k), list) and
                all(isinstance(run, str) for run in record[k]) for k in ("before", "after")),
                f"invalid B63 run arrays at {pid}")
    exact = [(pid, rows[pid]["before"], rows[pid]["after"]) for pid in B63_IDS]
    digest = hashlib.sha256(json.dumps(exact, ensure_ascii=False, separators=(",", ":")).encode()).hexdigest()
    require(digest == B63_LEDGER, "B63 exact source fingerprint drift")

    linear = locate_linear_scopes(root, B63_LINEAR, rows)
    for _, _, row, _, _ in linear:
        table = row.getparent()
        require([e.tag for e in table] == [W+"tblPr", W+"tblGrid"] + [W+"tr"] * len(table.findall(W+"tr")),
                "B63 linear carrier contains a non-linear object")
        for r in table.findall(W+"tr"):
            require(all([e.tag for e in c] == [W+"tcPr", W+"p"] for c in r.findall(W+"tc")),
                    "B63 linear row contains a non-linear cell object")
    pending = sum(drift for *_, drift in linear)
    require(pending in (0,len(linear)), "partial old/new B63 linear profile")
    # M23's protected carrier may remain complete across restore.  Never
    # require it to enter the same legacy/new state as the five linear proofs.
    all_scopes = linear + [b63_locate_m23(root, rows)]
    by_opening = {r[0]:r for r in all_scopes}
    require(set(by_opening) == set(B63_ORDER), "B63 opening inventory changed")
    ordered = [by_opening[k] for k in B63_ORDER]
    body = only(root,W+"body")
    positions = [body.index(x[2].getparent()) for x in ordered]
    require(positions == sorted(set(positions)), "B63 proof carrier order changed")
    return ordered


# B64: fixed-order conditional sublemmas under one outer reductio; no case-table insertion.
B64_T2_IDS = ("3233ADD8","03A0F7B0","514AC19A","3BF2004C","4E0224CC",
       "434A80FF","1C439D24","68F03422","620CF62F")

B64_T2_M = "{http://schemas.openxmlformats.org/officeDocument/2006/math}"

B64_T2_NIL = {W+"val":"nil"}

B64_T2_LINE = {W+"val":"single",W+"sz":"5",W+"color":"555555",W+"space":"0"}

B64_T2_SCOPED = ((760, 1), (175, 1), (9531, 2))

B64_T2_PHANTOM = ((760, 1), (175, 1), (175, 1), (9356, 1))

B64_T2_ROOT = ((760, 1), (9706, 3))

B64_T2_E0 = frozenset()

B64_T2_R = frozenset({"right"})

B64_T2_B = frozenset({"bottom"})

B64_T2_RB = B64_T2_R | B64_T2_B

B64_T2_LEGACY_SHAPE = (
    (B64_T2_SCOPED,(B64_T2_E0,B64_T2_R,B64_T2_B)), (B64_T2_SCOPED,(B64_T2_E0,B64_T2_R,B64_T2_E0)),
    (B64_T2_PHANTOM,(B64_T2_E0,B64_T2_R,B64_T2_R,B64_T2_B)), (B64_T2_PHANTOM,(B64_T2_E0,B64_T2_R,B64_T2_R,B64_T2_B)),
    (B64_T2_PHANTOM,(B64_T2_E0,B64_T2_R,B64_T2_R,B64_T2_E0)), (B64_T2_PHANTOM,(B64_T2_E0,B64_T2_R,B64_T2_R,B64_T2_E0)), (B64_T2_PHANTOM,(B64_T2_E0,B64_T2_R,B64_T2_R,B64_T2_E0)),
    (B64_T2_SCOPED,(B64_T2_E0,B64_T2_R,B64_T2_E0)), (B64_T2_ROOT,(B64_T2_E0,B64_T2_E0)),
)

B64_T2_CORRECT_SHAPE = (
    (B64_T2_SCOPED,(B64_T2_E0,B64_T2_RB,B64_T2_B)), (B64_T2_SCOPED,(B64_T2_E0,B64_T2_R,B64_T2_E0)), (B64_T2_SCOPED,(B64_T2_E0,B64_T2_R,B64_T2_E0)), (B64_T2_SCOPED,(B64_T2_E0,B64_T2_R,B64_T2_E0)),
    (B64_T2_SCOPED,(B64_T2_E0,B64_T2_R,B64_T2_E0)), (B64_T2_SCOPED,(B64_T2_E0,B64_T2_R,B64_T2_E0)), (B64_T2_SCOPED,(B64_T2_E0,B64_T2_R,B64_T2_E0)),
    (B64_T2_ROOT,(B64_T2_E0,B64_T2_E0)), (B64_T2_ROOT,(B64_T2_E0,B64_T2_E0)),
)

def _b64_t2_need(ok, problem):
    if not ok:
        raise ValueError(f"T2 conditional Fitch: {problem}")

def _b64_t2_digest(v):
    return hashlib.sha256(json.dumps(v,ensure_ascii=False,separators=(",",":")).encode()).hexdigest()

def _b64_t2_locator(root, expected_rows):
    body = only(root,W+"body")
    found = {}
    for p in body.iter(W+"p"):
        pid = p.get(PID)
        if pid in B64_T2_IDS:
            _b64_t2_need(pid not in found, f"duplicate anchor {pid}")
            found[pid] = p
    _b64_t2_need(tuple(found) == B64_T2_IDS, "missing or reordered proof paragraphs")
    table = next(found[B64_T2_IDS[0]].iterancestors(W+"tbl"),None)
    _b64_t2_need(table is not None and table.getparent() is body and
         only(table,W+"tblPr/"+W+"tblCaption").get(W+"val")=="QabliFitch",
         "not the direct native proof carrier")
    _b64_t2_need([only(table,W+"tblPr/"+W+"tblW").get(W+"w"),
          only(table,W+"tblPr/"+W+"tblLayout").get(W+"type")] == ["10466","fixed"],
         "carrier width/layout drift")
    bidi = only(table,W+"tblPr/"+W+"bidiVisual")
    _b64_t2_need(bidi.get(W+"val","1") in ("1","true","on"), "carrier is not RTL")
    _b64_t2_need([int(c.get(W+"w")) for c in table.findall(W+"tblGrid/"+W+"gridCol")] == [760,175,175,9356],
         "grid mismatch")
    rows = table.findall(W+"tr")
    _b64_t2_need([n.tag for n in table]==[W+"tblPr",W+"tblGrid"]+[W+"tr"]*9 and len(rows)==9,
         "carrier is not exactly nine direct linear rows")
    observed = []
    geometry = []
    for i,(pid,row) in enumerate(zip(B64_T2_IDS,rows,strict=True),1):
        cc=row.findall(W+"tc")
        _b64_t2_need([n.tag for n in row]==[W+"trPr"]+[W+"tc"]*len(cc) and len(cc) in (2,3,4),
             f"non-linear object in step {i}")
        _b64_t2_need(all([n.tag for n in cell]==[W+"tcPr",W+"p"] for cell in cc),
             f"non-linear cell content in step {i}")
        number, proof = only(cc[0],W+"p"), only(cc[-1],W+"p")
        _b64_t2_need(proof is found[pid] and not number.get(PID), f"proof/number carrier moved at step {i}")
        _b64_t2_need(text_runs(number)==[str(i)+" "], f"printed number drift at step {i}")
        _b64_t2_need(len(text_runs(proof))==3 and text_runs(proof)[:2]==["",""],
             f"changed native proof runs at step {i}")
        _b64_t2_need(not list(proof.iter(B64_T2_M+"oMath")) and
             not list(proof.iter(W+"fldChar")) and not list(proof.iter(W+"instrText")),
             f"unexpected formula or field in step {i}")
        for e in cc[1:-1]:
            empty_rail(e)
        observed.append((pid,text_runs(number),text_runs(proof)))
        geometry.append((tuple(measure(c) for c in cc),
                         tuple(frozenset(visible_edges(c)) for c in cc)))
    _b64_t2_need(_b64_t2_digest(observed)==expected_rows,"exact numbered text witness drift")
    g=tuple(geometry)
    _b64_t2_need(g in (B64_T2_LEGACY_SHAPE,B64_T2_CORRECT_SHAPE), "unknown or mixed old/new geometry")
    return table,rows,g==B64_T2_CORRECT_SHAPE

def _b64_t2_set_attrs(node,attrs):
    node.attrib.clear()
    node.attrib.update(attrs)

def _b64_t2_text_span(cell,width,span):
    props=only(cell,W+"tcPr")
    size=only(props,W+"tcW")
    size.set(W+"w",str(width))
    nodes=props.findall(W+"gridSpan")
    _b64_t2_need(len(nodes)<=1,"unexpected duplicate text span")
    if nodes:
        nodes[0].set(W+"val",str(span))
    else:
        node=props.makeelement(W+"gridSpan",{W+"val":str(span)})
        props.insert(props.index(size)+1,node)

def _b64_t2_apply(root, expected_rows, *, repair):
    table,rows,already=_b64_t2_locator(root,expected_rows)
    if already:
        return []
    _b64_t2_need(repair,"legacy shared inner rail or discharge still present")
    # Preflight all nine rows before any mutation. The combined assumption in
    # row 1 opens the sole rail; conditional lemmas 3–6 do not open scopes.
    cc=rows[0].findall(W+"tc")
    _b64_t2_set_attrs(edge_node(cc[1],"bottom"),B64_T2_LINE)
    for i in range(2,7):
        row=rows[i]
        cc=row.findall(W+"tc")
        _b64_t2_text_span(cc[-1],9531,2)
        if i in (2,3):
            _b64_t2_set_attrs(edge_node(cc[-1],"bottom"),B64_T2_NIL)
        row.remove(cc[2])
    row=rows[7]
    cc=row.findall(W+"tc")
    _b64_t2_text_span(cc[-1],9706,3)
    row.remove(cc[1])
    _b64_t2_need(_b64_t2_locator(root,expected_rows)[2],"postcondition failed")
    return [B64_T2_IDS[i] for i in (0,2,3,4,5,6,7)]

def _b64_t2_geometry_stamp(table):
    def tree(n):
        if n is None:
            return None
        at=dict(n.attrib)
        if n.tag==W+"bidiVisual":
            at[W+"val"]="1" if at.get(W+"val","1") in ("1","true","on") else "0"
        return n.tag,sorted(at.items()),n.text or "",[tree(x) for x in n]
    def props(n,key):
        return tree(n.find(W+key))
    structured = (props(table,"tblPr"), props(table,"tblGrid"), [
        (props(row,"trPr"), [(props(cell,"tcPr"), props(cell.find(W+"p"),"pPr"))
         for cell in row.findall(W+"tc")]) for row in table.findall(W+"tr")])
    return _b64_t2_digest(structured)

B64_T2_NUMBERED_AFTER = "2cfabfbeef86ea64f1e09994bac32bc365c6539177ed3aab1ef856e29f286abd"
B64_T2_NUMBERED_BEFORE = "b6893f58d718b5f41809fc9bb3a164b54706fe7fa322d5a11897d3a3f20d3cfa"
B64_T2_SOURCE = "e9aaeb70ade624c4ff1b1fa486a102ba7b40353e078607976928d9c12eabd3c2"
B64_T2_COMPLETE_GEOMETRY = "f78623f04e9c86f1908b1a237c2f39df2ad8225d72ea74eb54019528f90ca651"

def _b64_t2_source(ledger_path):
    ledger = json.loads(ledger_path.read_text(encoding="utf-8"))["paragraphs"]
    enabled = set(B64_T2_IDS) & ledger.keys()
    if not enabled:
        return None
    _b64_t2_need(enabled == set(B64_T2_IDS), "incomplete B64 T2 source")
    for pid in B64_T2_IDS:
        _b64_t2_need(isinstance(ledger[pid], dict) and
                     all(isinstance(ledger[pid].get(k), list) and
                         all(isinstance(r, str) for r in ledger[pid][k]) for k in ("before", "after")),
                     f"invalid B64 T2 run arrays at {pid}")
    actual = [(p, ledger[p]["before"], ledger[p]["after"]) for p in B64_T2_IDS]
    _b64_t2_need(_b64_t2_digest(actual) == B64_T2_SOURCE, "B64 T2 source fingerprint drift")
    return ledger


def locate_b64_t2(root, ledger_path):
    if _b64_t2_source(ledger_path) is None:
        return None
    return _b64_t2_locator(root, B64_T2_NUMBERED_AFTER)


def published_b64_t2_carriers(root, ledger_path=LEDGER):
    # Run before preclassic restore touches authored legacy table structures.
    # Initial published baseline is old text + old geometry; a normal replay
    # can also start with approved after text still in legacy geometry.
    ledger = _b64_t2_source(ledger_path)
    if ledger is None:
        return set()
    body = only(root, W + "body")
    found = [p for p in body.iter(W + "p") if p.get(PID) in B64_T2_IDS]
    _b64_t2_need(tuple(p.get(PID) for p in found) == B64_T2_IDS,
                 "B64 T2 predecessor anchors incomplete or displaced")
    actual = {p.get(PID): text_runs(p) for p in found}
    state_before = all(actual[pid] == ledger[pid]["before"] for pid in B64_T2_IDS)
    state_after = all(actual[pid] == ledger[pid]["after"] for pid in B64_T2_IDS)
    _b64_t2_need(state_before or state_after, "B64 T2 successor prose is mixed or unknown")
    proof, _, finished = _b64_t2_locator(
        root, B64_T2_NUMBERED_BEFORE if state_before else B64_T2_NUMBERED_AFTER)
    if not finished:
        return set()
    _b64_t2_need(state_after and _b64_t2_geometry_stamp(proof) == B64_T2_COMPLETE_GEOMETRY,
                 "B64 T2 protected carrier lacks its exact approved prose or geometry")
    return {proof}


# B65 owns only T3* and M1. T3* has one reductio (steps 1--5).
# M1 has an outer reductio (2--13) and an independent nested one (4--9).
# All text and the numbered/body cell geometry are preserved. M2 is not selected.
B65_T3_IDS = ('5BE41E56', '596CB54A', '3A73AEE0', '03089CCC', '7C73F447', '076F5484', '4A238072')
B65_M1_IDS = ('27A4F24F',
 '7DF092D1',
 '113D5F21',
 '7A772A8F',
 '48A8AB48',
 '09BFC266',
 '1C918358',
 '15689AF7',
 '690DC0F5',
 '4FB05EEE',
 '3C36A7D4',
 '17D141EA',
 '51DA75F0',
 '44EB606A',
 '1CD13A8F')
B65_IDS = B65_T3_IDS + B65_M1_IDS
B65_OPENINGS = ("5BE41E56", "7DF092D1", "7A772A8F")
B65_LEDGER = "5f4351a1a737dff1bbeb3b8b78ec0216576cf51b5fc574308168dbefbb54c852"
B65_T3_AFTER = "206ce3a06e1a4825745d4e970bf8a968261d1c9426e0345c04516a9b93c8d6ef"
B65_M1_AFTER = "bafde6574a1e35a22baa7e6d879ba97bce2f954054a9a0554b140bcd01cb2bfa"


def _b65_numbered_carrier(root, approved, ids, fingerprint, depths, grid, openers):
    body = only(root, W + "body")
    seen = {}
    for p in body.iter(W + "p"):
        pid = p.get(PID)
        if pid in ids:
            require(pid not in seen, f"B65 duplicate proof anchor {pid}")
            seen[pid] = p
    require(tuple(seen) == ids, "B65 proof anchors missing or out of order")
    table = next(seen[ids[0]].iterancestors(W + "tbl"), None)
    require(table is not None and table.getparent() is body and
            only(table, W + "tblPr/" + W + "tblCaption").get(W + "val") == "QabliFitch",
            "B65 proof is not a direct native carrier")
    pr = only(table, W + "tblPr")
    require(only(pr, W + "bidiVisual").get(W + "val", "1") in ("1", "true", "on") and
            only(pr, W + "tblW").get(W + "w") == "10466" and
            only(pr, W + "tblLayout").get(W + "type") == "fixed",
            "B65 native RTL/fixed proof geometry drift")
    require([int(n.get(W + "w")) for n in table.findall(W + "tblGrid/" + W + "gridCol")] == grid,
            "B65 carrier columns changed")
    rows = table.findall(W + "tr")
    require(len(rows) == len(ids) and [n.tag for n in table] ==
            [W+"tblPr", W+"tblGrid"] + [W+"tr"]*len(ids), "B65 not an exact linear/nested-scope carrier")
    payload = []
    opened = []
    for step, (pid,row,depth) in enumerate(zip(ids,rows,depths,strict=True),1):
        cc = row.findall(W + "tc")
        require(len(cc)==depth+2 and [n.tag for n in row]==[W+"trPr"]+[W+"tc"]*len(cc),
                f"B65 {pid}: unexpected row/scope depth")
        require(all([n.tag for n in c] == [W+"tcPr",W+"p"] for c in cc),
                f"B65 {pid}: non-native proof object or nested split")
        number, p = only(cc[0],W+"p"), only(cc[-1],W+"p")
        require(p is seen[pid] and not number.get(PID), f"B65 {pid}: body or number moved")
        runs = text_runs(p)
        require(runs == approved[pid]["after"], f"B65 {pid}: approved after-run missing")
        number_runs = text_runs(number)
        require(number_runs == [str(step)+" "], f"B65 {pid}: printed number drift")
        payload.append((pid,number_runs,runs))
        for rail in cc[1:-1]:
            empty_rail(rail)
        text_width = (sum(grid[depth+1:]), len(grid)-depth-1)
        expect_width = [(grid[0],1)]+[(175,1)]*depth+[text_width]
        require([measure(c) for c in cc] == expect_width, f"B65 {pid}: changed cell dimensions")
        edges = [visible_edges(c) for c in cc]
        expected = [set()]+[{"right"} for _ in range(depth)]+[set()]
        if step in openers:
            k = openers[step]
            expected[-1] = {"bottom"}
            finished = [set(a) for a in expected]
            finished[k].add("bottom")
            require(edges in (expected,finished), f"B65 {pid}: invalid opening geometry")
            opened.append((pid,row,cc,k,edges==expected))
        else:
            require(edges == expected, f"B65 {pid}: interrupted rail or discharge drift")
    require(hashlib.sha256(json.dumps(payload,ensure_ascii=False,separators=(",",":")).encode()).hexdigest()
            == fingerprint, "B65 exact numbered proof fingerprint drift")
    return table, opened


def locate_b65(root, ledger_path):
    approved = json.loads(ledger_path.read_text(encoding="utf-8"))["paragraphs"]
    active = set(B65_IDS) & approved.keys()
    if not active:
        return None
    require(active==set(B65_IDS), "B65 partial T3/M1 source")
    for pid in B65_IDS:
        require(isinstance(approved[pid],dict) and
                all(isinstance(approved[pid].get(key),list) and
                    all(isinstance(t,str) for t in approved[pid][key]) for key in ("before","after")),
                f"B65 {pid}: invalid source run arrays")
    exact = [(pid,approved[pid]["before"],approved[pid]["after"]) for pid in B65_IDS]
    require(hashlib.sha256(json.dumps(exact,ensure_ascii=False,separators=(",",":")).encode()).hexdigest()
            == B65_LEDGER, "B65 exact source fingerprint drift")
    t3, first = _b65_numbered_carrier(root, approved, B65_T3_IDS, B65_T3_AFTER,
                                      (1,1,1,1,1,0,0), [760,175,9531], {1:1})
    m1, second = _b65_numbered_carrier(root, approved, B65_M1_IDS, B65_M1_AFTER,
                                       (0,1,1,2,2,2,2,2,2,1,1,1,1,0,0),
                                       [760,175,175,9356], {2:1,4:2})
    body = only(root,W+"body")
    require(body.index(t3)<body.index(m1), "B65 swapped whole proof carriers")
    findings=first+second
    require(tuple(k for k,*_ in findings)==B65_OPENINGS, "B65 opening inventory changed")
    pending=sum(p for *_,p in findings)
    require(pending in (0,len(findings)), "B65 partial old/new T3/M1 rail state")
    return findings


def _b65_join(findings):
    changed=[]
    for pid, _, cells, k, pending in (findings or []):
        if pending:
            edge_node(cells[k], "bottom").attrib.update(edge_node(cells[-1], "bottom").attrib)
            changed.append(pid)
    return changed



def _b65_keep_following(root, repair=False):
    """Keep the two existing labels with their text after B65's pagination."""
    body = only(root, W + "body")
    layout = {"7A00C2FE": ("التعريف 4*:", "0A4593C5"),
              "1722A873": ("برهانها بالخلف:", "27A4F24F")}
    changed = []
    for key, (expected_wording, following) in layout.items():
        matches = [p for p in body.findall(W + "p") if p.get(PID) == key]
        require(len(matches) == 1, f"B65 page label not unique: {key}")
        p = matches[0]
        successor = p.getnext()
        require(successor is not None and
                (successor.get(PID) == following or
                 any(q.get(PID) == following for q in successor.iter(W + "p"))) and
                "".join(text_runs(p)) == expected_wording, f"B65 page label ownership changed: {key}")
        props = only(p, W + "pPr")
        keeps = props.findall(W + "keepNext")
        if not keeps:
            require(repair, f"B65 page label can separate from its text: {key}")
            e = props.makeelement(W + "keepNext", {W + "val": "1"})
            style = props.find(W + "pStyle")
            props.insert(props.index(style) + 1 if style is not None else 0, e)
            changed.append(key)
        else:
            require(len(keeps) == 1 and keeps[0].attrib == {W + "val": "1"},
                    f"B65 page label keepNext drift: {key}")
    return changed

# B66 owns the opening corners of Qabli3 M2, M3 and M4 only.
# M2/M3 keep their already-authorized native RTL divisions; M4 remains linear.
# Ordinary restore retains both protected split carriers but may reopen M4.
B66_M2_IDS = ('4FE83799',
 '1AA9B888',
 '7C190BF9',
 '67ED561A',
 '170D0D06',
 '6AB95008',
 '62402D3A',
 '5314009B',
 '416821C9')
B66_M3_IDS = ('448128E1',
 '2A0A1528',
 '5FDA7C11',
 '5BD67E87',
 '4EC0DF87',
 '584C19C1',
 '7A84E789',
 '57B37E96',
 '1C0C183C')
B66_M4_IDS = ('185672C3',
 '477D7051',
 '324AA639',
 '74D7A787',
 '1042E98C',
 '72064AF1',
 '7675EA65',
 '24AE25CB',
 '47ECB563',
 '5EF76C3B')
B66_IDS = B66_M2_IDS + B66_M3_IDS + B66_M4_IDS
B66_OPENINGS = ("4FE83799", "448128E1", "477D7051")
B66_APPROVAL = "a89bbae3a126aca93323ad90e8e599d578f017d6956606682cdaf375bf216020"
B66_NUMBERED = ('6dba7f500eeae8df60c0ae3459a87c7832ef195b29e3904541258a3238989623',
 'b4e71cdd44e41760d6e330e18c64948874774b2993d3643bf318a0f6e5675173',
 '0a7c6e236de294f053a186e34de041cccc3cc00c1181704a4ec922e43aef36fa')
B66_GEOMETRY = ('acccbbe83646bf7b10e671a9d43bb4bf11e5040e2b3b84d1c530e99a5a617f5c',
 '4ca7bbb70b5be97de8dd4dc22d2f2c964c4a7169848027ef3ec0e08ff2621805',
 'b4f95e3117f6126421ba1ab3b9cf87db617b16420c77f4119e1e190a275af441')


def _b66_structural_digest(tree, exempt, keep_branch=None):
    def local(n):
        return n.tag.rsplit("}", 1)[-1]

    def value(t, suffix, attr):
        return only(t, W+"tblPr/"+W+suffix).get(W+attr)

    def shape(t):
        bidi=only(t,W+"tblPr/"+W+"bidiVisual") if t.findall(W+"tblPr/"+W+"bidiVisual") else None
        rtl=bidi is not None and bidi.get(W+"val","1") in ("1","true","on")
        rows=[]
        for row in t.findall(W+"tr"):
            cells=[]
            for cell in row.findall(W+"tc"):
                edges=visible_edges(cell)
                if cell is exempt:
                    edges.discard("bottom")
                cells.append((measure(cell),sorted(edges),[local(n) for n in cell],
                              [(p.get(PID),[local(n) for n in p]) for p in cell.findall(W+"p")],
                              [shape(n) for n in cell.findall(W+"tbl")]))
            physical=[local(n) for n in row]
            if row is keep_branch and physical[:1]==["trPr"]:
                rp=only(row,W+"trPr")
                require(len(rp)==1 and rp[0].tag==W+"cantSplit" and not rp.attrib and
                        not rp[0].attrib and len(rp[0])==0,"B66 introduced unsupported branch pagination properties")
                physical=physical[1:]
            rows.append((physical,cells))
        return (value(t,"tblCaption","val"),value(t,"tblW","w"),value(t,"tblLayout","type"),rtl,
                [n.get(W+"w") for n in t.findall(W+"tblGrid/"+W+"gridCol")],
                [local(n) for n in t],rows)
    return hashlib.sha256(json.dumps(shape(tree),ensure_ascii=False,separators=(",",":")).encode()).hexdigest()


def _b66_table(root, approved, ids, opening, numbered_hash, geometry_hash):
    body=only(root,W+"body")
    seen={}
    for p in body.iter(W+"p"):
        pid=p.get(PID)
        if pid in ids:
            require(pid not in seen,f"B66 duplicate {pid}")
            seen[pid]=p
    require(tuple(seen)==ids,"B66 missing or displaced proof anchors")
    table=next((t for t in seen[opening].iterancestors(W+"tbl") if t.getparent() is body),None)
    require(table is not None and [p.get(PID) for p in table.iter(W+"p") if p.get(PID)]==list(ids),
            "B66 carrier or branch anchor order changed")
    row=next(seen[opening].iterancestors(W+"tr"))
    require(row.getparent() is table,"B66 opening isn't directly in the linear parent scope")
    cells=row.findall(W+"tc")
    require(len(cells)==3 and [measure(c) for c in cells]==[(760,1),(175,1),(9531,1)],
            "B66 opening dimensions changed")
    empty_rail(cells[1])
    opening_edges=[visible_edges(c) for c in cells]
    require(opening_edges in ([set(),{"right"},{"bottom"}], [set(),{"right","bottom"},{"bottom"}]),
            "B66 invalid opening geometry")
    keep_branch=_b66_m3_split_row(table) if opening=="448128E1" else None
    require(_b66_structural_digest(table,cells[1],keep_branch)==geometry_hash,
            "B66 native RTL/branch/stem/discharge geometry drift")

    observed=[]
    numbers=set()
    for i,pid in enumerate(ids,1):
        p=seen[pid]
        r=next(p.iterancestors(W+"tr"))
        cs=r.findall(W+"tc")
        require(p is only(cs[-1],W+"p"),f"B66 {pid} moved out of native text cell")
        num=only(cs[0],W+"p")
        require(not num.get(PID) and text_runs(num)==[str(i)+" "],f"B66 {pid} printed number drift")
        runs=text_runs(p)
        require(runs==approved[pid]["after"],f"B66 {pid} approved after-run mismatch")
        numbers.add(num)
        observed.append((pid,text_runs(num),runs))
    for p in table.iter(W+"p"):
        if p in numbers or p.get(PID) in seen:
            continue
        require(not p.get(PID) and not p.attrib and not any(text_runs(p)) and
                not any(x.tag in {W+"drawing",W+"pict",W+"object",W+"fldChar",W+"instrText",
                                  W+"bookmarkStart",W+"bookmarkEnd",W+"hyperlink",W+"sdt",
                                  W+"footnoteReference",W+"commentReference"}
                        for x in p.iter()),
                "B66 hidden content in a geometry-only paragraph")
    require(hashlib.sha256(json.dumps(observed,ensure_ascii=False,separators=(",",":")).encode()).hexdigest()
            == numbered_hash,"B66 exact numbered proof fingerprint drift")
    return table, (opening,cells[1],cells[-1],"bottom" not in opening_edges[1])


def locate_b66(root, ledger_path):
    approved=json.loads(ledger_path.read_text(encoding="utf-8"))["paragraphs"]
    active=set(B66_IDS)&approved.keys()
    if not active:
        return None
    require(active==set(B66_IDS),"B66 partial M2--M4 source")
    for pid in B66_IDS:
        require(isinstance(approved[pid],dict) and
                all(isinstance(approved[pid].get(key),list) and
                    all(isinstance(t,str) for t in approved[pid][key]) for key in ("before","after")),
                f"B66 {pid} invalid source runs")
    selected=[(pid,approved[pid]["before"],approved[pid]["after"]) for pid in B66_IDS]
    require(hashlib.sha256(json.dumps(selected,ensure_ascii=False,separators=(",",":")).encode()).hexdigest()
            == B66_APPROVAL, "B66 exact source fingerprint drift")
    tables=[]
    found=[]
    for k,(ids,opening) in enumerate(zip((B66_M2_IDS,B66_M3_IDS,B66_M4_IDS),B66_OPENINGS,strict=True)):
        t, state=_b66_table(root,approved,ids,opening,B66_NUMBERED[k],B66_GEOMETRY[k])
        tables.append(t)
        found.append(state)
    body=only(root,W+"body")
    require([body.index(t) for t in tables]==sorted({body.index(t) for t in tables}),
            "B66 swapped whole proof carriers")
    require(tuple(p for *_,p in found) in ((True,True,True),(False,False,True),(False,False,False)),
            "B66 invalid mixed state; only simultaneous protection of M2/M3 can precede M4 repair")
    return found



def _b66_m3_split_row(table):
    rows=table.findall(W+"tr")
    require(len(rows)==6,"B66 M3 unexpected outer rows")
    for i,ids in ((1,["2A0A1528"]),(2,list(B66_M3_IDS[2:6])),(3,["7A84E789"])):
        actual=[p.get(PID) for p in rows[i].iter(W+"p") if p.get(PID)]
        require(actual==ids,("B66 M3 pagination anchor drift",i,actual))
    return rows[2]


def _b66_m3_keep_branch(found, repair=False):
    if not found:return []
    m3=next(r for pid,r,_,_ in found if pid=="448128E1")
    table=next(m3.iterancestors(W+"tbl"))
    row=_b66_m3_split_row(table)
    if row.find(W+"trPr") is not None:
        # Exact structure and no additional properties checked by _b66_structural_digest.
        return []
    require(repair,"B66 M3 connector may separate from its own cases")
    pr=row.makeelement(W+"trPr")
    pr.append(row.makeelement(W+"cantSplit"))
    row.insert(0,pr)
    return ["2A0A1528"]


def _b67_m6_keep(root, ledger_path, repair=False):
    """Keep the full binary branch row intact and the proof rubric with its first row."""
    approved = json.loads(Path(ledger_path).read_text(encoding="utf-8"))["paragraphs"]
    active = {"1D9EB8C0", "7E84D1D7", "4873229C", "04039E1B", "19D526B6", "213AD0BD"}
    if not active & approved.keys():
        return []
    require(active <= approved.keys(), "B67 partial M6 proof scope")
    wanted = active | {"54D8D636"}
    by = {}
    for paragraph in root.iter(W+"p"):
        pid = paragraph.get(PID)
        if pid in wanted:
            require(pid not in by, ("B67 duplicate M6 paragraph", pid))
            by[pid] = paragraph
    require(set(by)==wanted, "B67 lost native M6 paragraphs")
    for pid in active:
        require(text_runs(by[pid]) == approved[pid]["after"], ("B67 unexpected M6 run", pid))
    opening=by["7E84D1D7"]
    row=next(opening.iterancestors(W+"tr"))
    branch=row.getnext()
    require(branch is not None and branch.tag == W+"tr", "B67 branch row lost")
    require([p.get(PID) for p in branch.iter(W+"p") if p.get(PID)] ==
            ["4873229C", "04039E1B", "19D526B6"], "B67 altered M6 two branches")
    join=branch.getnext()
    require(join is not None and [p.get(PID) for p in join.iter(W+"p") if p.get(PID)] ==
            ["213AD0BD"], "B67 M6 branch join drift")
    changed=[]
    pr=branch.find(W+"trPr")
    if pr is None:
        require(repair, "B67 M6 opening connector split from its branch")
        pr=branch.makeelement(W+"trPr")
        pr.append(pr.makeelement(W+"cantSplit"))
        branch.insert(0,pr)
        changed.append("7E84D1D7")
    require(len(pr)==1 and pr[0].tag==W+"cantSplit" and not pr.attrib
            and not pr[0].attrib and len(pr[0])==0, "B67 branch pagination shape drift")
    for pid in ("54D8D636", "7E84D1D7"):
        pp=only(by[pid],W+"pPr")
        tag=pp.find(W+"keepNext")
        if tag is None:
            require(repair, ("B67 M6 opening keep-with-next absent",pid))
            tag=pp.makeelement(W+"keepNext",{W+"val":"1"})
            idx=1 if len(pp) and pp[0].tag==W+"pStyle" else 0
            pp.insert(idx,tag)
            if pid not in changed:
                changed.append(pid)
        require(len(pp.findall(W+"keepNext"))==1 and dict(tag.attrib)=={W+"val":"1"}
                and len(tag)==0, ("B67 M6 unexpected keep-with-next",pid))
    return changed

def _b66_connect(found):
    changed=[]
    for pid,rail,body,old in (found or []):
        if old:
            edge_node(rail,"bottom").attrib.update(edge_node(body,"bottom").attrib)
            changed.append(pid)
    return changed


B69_PROOFS = (
    # (title, statement, rubric, ordered proof steps, fork start, common)
    ("09ADAC4A", "66B75950", "22EA4860",
     ("10E75D73", "16F8BEB3", "5FB89C29", "484BC781", "1E318E4F", "6E2D3C7F", "5876BF22"), 2, 5),
    ("5E8F63E0", "3DF77120", "58BBAFEA",
     ("3358954D", "68647706", "71370907", "6762484D", "407CAE6E", "0A3C807D", "4E19FCAC"), 2, 6),
    ("55FF3457", "3A87CFFD", "0742E359",
     ("2C1876EB", "4196E7F1", "554CE8D5", "028D1CE2", "7A99B3FC", "759AB8FE", "4BB7CF26"), 2, 6),
)


def _b69_definition_scopes(root, ledger_path, repair=False):
    """Audit proof anchors first; repair only their native rails and pagination."""
    approved = json.loads(Path(ledger_path).read_text(encoding="utf-8"))["paragraphs"]
    steps = {k for _, _, _, rows, _, _ in B69_PROOFS for k in rows}
    if not steps & approved.keys():
        return None
    require(steps <= approved.keys(), "B69 partial definition proof")
    active = steps | {k for title, statement, rubric, _, _, _ in B69_PROOFS
                      for k in (title, statement, rubric)}
    by = {}
    for p in root.iter(W + "p"):
        key = p.get(PID)
        if key in active:
            require(key not in by, ("B69 duplicate anchor", key))
            by[key] = p
    require(set(by) == active, "B69 missing proof text")
    require(all(text_runs(by[key]) == approved[key]["after"] for key in steps),
            "B69 geometry applies only to exact approved text")
    changed = []

    def row(key):
        return next(by[key].iterancestors(W + "tr"))

    def true_keep(key):
        props = only(by[key], W + "pPr")
        tags = props.findall(W + "keepNext")
        require(len(tags) <= 1, ("B69 duplicate keepNext", key))
        if not tags:
            require(repair, ("B69 missing keepNext", key))
            p = props.makeelement(W + "keepNext", {W + "val": "1"})
            props.insert(1 if len(props) and props[0].tag == W + "pStyle" else 0, p)
            changed.append(key)
        else:
            require(not len(tags[0]) and tags[0].get(W + "val", "1") == "1",
                    ("B69 keepNext changed", key))

    for title, statement, rubric, keys, d_num, m_num in B69_PROOFS:
        opening, divider, merge = keys[0], keys[d_num - 1], keys[m_num - 1]
        fork = row(divider).getnext()
        require(fork is not None and fork.tag == W + "tr", ("B69 missing fork", divider))
        fork_ids = tuple(p.get(PID) for p in fork.iter(W + "p") if p.get(PID))
        require(fork_ids == keys[d_num:m_num - 1] and fork.getnext() is row(merge),
                ("B69 altered split or common row", divider, fork_ids))
        require(all(row(i) is not row(merge) for i in fork_ids),
                ("B69 branch leaked into common row", merge))
        props = fork.find(W + "trPr")
        lock = props.find(W + "cantSplit") if props is not None else None
        if lock is None:
            require(repair, ("B69 fork may be cut", divider))
            if props is None:
                props = fork.makeelement(W + "trPr")
                fork.insert(0, props)
            require(not len(props) and not props.attrib, ("B69 unexpected fork props", divider))
            props.append(props.makeelement(W + "cantSplit"))
            changed.append(divider)
        else:
            require(len(props) == 1 and not props.attrib and not lock.attrib and not len(lock),
                    ("B69 unexpected fork lock", divider))

        cells = row(opening).findall(W + "tc")
        require(len(cells) == 3 and not "".join(text_runs(cells[1])).strip(),
                ("B69 unexpected opening cells", opening))
        sb, tb = edge_node(cells[1], "bottom"), edge_node(cells[-1], "bottom")
        require(tb.get(W + "val") == "single", ("B69 missing opening line", opening))
        if sb.attrib != tb.attrib:
            require(repair and sb.get(W + "val") == "nil",
                    ("B69 unexpected parent rail gap", opening))
            sb.attrib.clear()
            sb.attrib.update(tb.attrib)
            changed.append(opening)

        common_cells = row(merge).findall(W + "tc")
        if len(common_cells) == 2 and merge == "0A3C807D":
            require(repair, "B69 T6 parent ends before the contradiction")
            div_cells = row(divider).findall(W + "tc")
            require(len(div_cells) == 3 and not "".join(text_runs(div_cells[1])).strip()
                    and not any(p.get(PID) for p in div_cells[1].iter(W + "p")),
                    "B69 T6 divider parent rail changed")
            body_props = only(common_cells[-1], W + "tcPr")
            width = only(body_props, W + "tcW")
            span = only(body_props, W + "gridSpan")
            require(width.get(W + "w") == "9706" and span.get(W + "val") == "2",
                    "B69 T6 common text cell geometry changed")
            width.set(W + "w", "9531")
            body_props.remove(span)
            row(merge).insert(row(merge).index(common_cells[-1]), deepcopy(div_cells[1]))
            changed.append(merge)
        common_cells = row(merge).findall(W + "tc")
        require(len(common_cells) == 3 and edge_node(common_cells[1], "right").get(W + "val") == "single",
                ("B69 merge must stay within parent", merge))
        discharge = keys[5] if d_num == 2 and m_num == 5 else keys[6]
        require(len(row(discharge).findall(W + "tc")) == 2,
                ("B69 unexpected parent rail at discharge", discharge))
        for key in (title, statement, rubric, opening, divider, fork_ids[0], fork_ids[-1]):
            true_keep(key)
    return list(dict.fromkeys(changed))


B70_PROOFS = (
    ("6592CDC7","4BED377D","66769B56",
     ("6F3225C7","71E046F0","440E6AEF","78293580","5FF6782B","0D6CEF74","272AE2D9","334D7108","120991E4")),
    ("44051713","0F828686","158B377C",
     ("18DC53C9","57870149","7149415B","225D3938","6D68E83E","6CA276A0","2FADCBBE","396DF5FD","4A82CD11")),
    ("1701DD12","3D8AB17D","0CC7D9DC",
     ("69FD9167","3FC01D5F","48339024","7D2D8B9E","575224BB","05580F5A","1E519503","3ACE5919","193CF917")),
)


def _b70_theorem_scopes(root, ledger_path, repair=False):
    approved = json.loads(Path(ledger_path).read_text(encoding="utf-8"))["paragraphs"]
    steps = {k for *_, rows in B70_PROOFS for k in rows}
    if not steps & approved.keys():
        return None
    require(steps <= approved.keys(), "B70 partial theorem scope")
    wanted = steps | {k for title, statement, rubric, _ in B70_PROOFS for k in (title, statement, rubric)}
    by = {}
    for p in root.iter(W + "p"):
        k = p.get(PID)
        if k in wanted:
            require(k not in by, ("B70 duplicated proof anchor", k))
            by[k] = p
    require(set(by) == wanted and all(text_runs(by[k]) == approved[k]["after"] for k in steps),
            "B70 geometry requires exact reviewed paragraphs")
    changed = []

    def row(k):
        return next(by[k].iterancestors(W + "tr"))

    def cells(k):
        return row(k).findall(W + "tc")

    def keep(k):
        pp = only(by[k], W + "pPr")
        keeps = pp.findall(W + "keepNext")
        require(len(keeps) <= 1, ("B70 duplicate keepNext", k))
        if not keeps:
            require(repair, ("B70 missing keepNext", k))
            idx = 1 if len(pp) and pp[0].tag == W + "pStyle" else 0
            pp.insert(idx, pp.makeelement(W + "keepNext", {W + "val": "1"}))
            changed.append(k)
        else:
            require(keeps[0].get(W + "val", "1") == "1" and not len(keeps[0]),
                    ("B70 bad keepNext", k))

    for k, depth in (("6F3225C7",1),("18DC53C9",1),("69FD9167",1),("3FC01D5F",2)):
        cs = cells(k)
        require(len(cs) == depth + 2 and not "".join(text_runs(cs[depth])).strip(),
                ("B70 opening row changed", k))
        require(all(visible_edges(c)=={"right"} for c in cs[1:depth]),
                ("B70 outer rail changed", k))
        own, body = edge_node(cs[depth], "bottom"), edge_node(cs[-1], "bottom")
        require(body.get(W + "val") == "single", ("B70 missing source opening stroke", k))
        if own.attrib != body.attrib:
            require(repair and visible_edges(cs[depth])=={"right"}, ("B70 missing rail connection", k))
            own.attrib.clear()
            own.attrib.update(body.attrib)
            changed.append(k)
        require(visible_edges(cs[depth])=={"right","bottom"}, ("B70 bad native opening", k))

    div = row("71E046F0")
    fork = div.getnext()
    require(fork is not None and fork.tag == W + "tr" and
            tuple(p.get(PID) for p in fork.iter(W + "p") if p.get(PID)) ==
            ("440E6AEF","78293580","5FF6782B") and fork.getnext() is row("0D6CEF74"),
            "B70 M10 native split no longer matches the proof")
    carrier_tables = fork.findall(".//" + W + "tbl")
    captions = [t.find(W + "tblPr/" + W + "tblCaption") for t in carrier_tables]
    labelled = [(t, cap.get(W + "val")) for t, cap in zip(carrier_tables, captions, strict=True)
                if cap is not None and cap.get(W + "val") in
                ("QabliDivisionConnector", "QabliExhaustiveDivision")]
    require([label for _, label in labelled] ==
            ["QabliDivisionConnector", "QabliExhaustiveDivision", "QabliDivisionConnector"],
            "B70 M10 connector geometry changed")
    half = labelled[1][0].findall(W + "tr/" + W + "tc")
    require([tuple(p.get(PID) for p in c.iter(W + "p") if p.get(PID)) for c in half] ==
            [("440E6AEF",), ("78293580", "5FF6782B")], "B70 M10 branch identity changed")
    require(len(cells("0D6CEF74"))==3 and len(cells("272AE2D9"))==3
            and len(cells("334D7108"))==2, "B70 M10 merge/discharge scope changed")
    pr = fork.find(W + "trPr")
    lock = pr.find(W + "cantSplit") if pr is not None else None
    if lock is None:
        require(repair and (pr is None or not len(pr) and not pr.attrib), "B70 M10 fork may split")
        if pr is None:
            pr = fork.makeelement(W + "trPr")
            fork.insert(0, pr)
        pr.append(pr.makeelement(W + "cantSplit"))
        changed.append("71E046F0")
    else:
        require(len(pr)==1 and not pr.attrib and not lock.attrib and not len(lock),
                "B70 M10 unexpected fork pagination")
    for k in ("6592CDC7","4BED377D","66769B56","6F3225C7","71E046F0","440E6AEF","5FF6782B"):
        keep(k)

    k="3ACE5919"
    cs=cells(k)
    if len(cs)==2:
        require(repair,"B70 M12 outer premise discharged too soon")
        source=cells("3FC01D5F")[1]
        require(visible_edges(source)=={"right"} and not any(p.get(PID) for p in source.iter(W + "p")),
                "B70 M12 preserved outer rail changed")
        body = only(cs[-1], W + "tcPr")
        width, span = (only(body, W+n) for n in ("tcW","gridSpan"))
        require(width.get(W + "w")=="9706" and span.get(W + "val")=="3",
                "B70 M12 legacy inner-discharge geometry changed")
        width.set(W + "w","9531")
        span.set(W + "val","2")
        row(k).insert(row(k).index(cs[-1]),deepcopy(source))
        changed.append(k)
    cs=cells(k)
    require(len(cs)==3 and visible_edges(cs[1])=={"right"} and
            only(only(cs[-1],W+"tcPr"),W+"tcW").get(W+"w")=="9531" and
            only(only(cs[-1],W+"tcPr"),W+"gridSpan").get(W+"val")=="2" and
            len(cells("193CF917"))==2 and len(cells("396DF5FD"))==2,
            "B70 outer proof scope changed")
    return list(dict.fromkeys(changed))


B71_PROOFS = (
    ("532C9523","706238E0","032CEF6D",
     ("6DE9DA6C","3F6D596C","610C5C46","323CD3AE","6291836A","036B651C","4A12905A","4538BAD7","58E964A2")),
    ("2C038BD0","1F176B3A","6079608B",
     ("2B79917C","71CF057B","2E122BCE","0A275BE0","22FC5248","44ED4695","5DB9A555","36089A9A")),
    ("031FCEEE","765230C9","4A26954B",
     ("453A3BFB","661BEEF0","58AA5676","19C3CE94","07D8B1DA","1F2BA082","67B96A6C","4F34B136","337F47C0","34F05024")),
)


def _b71_theorem_scopes(root, ledger_path, repair=False):
    approved = json.loads(Path(ledger_path).read_text(encoding="utf-8"))["paragraphs"]
    steps = {k for *_, rows in B71_PROOFS for k in rows}
    if not steps & approved.keys():
        return None
    require(steps <= approved.keys(), "B71 partial ordered theorem scope")
    wanted = steps | {k for title, statement, rubric, _ in B71_PROOFS for k in (title, statement, rubric)}
    by = {}
    for p in root.iter(W + "p"):
        k = p.get(PID)
        if k in wanted:
            require(k not in by, ("B71 duplicate proof anchor", k))
            by[k] = p
    def exact_round2(k):
        actual=text_runs(by[k]); old=approved[k]["after"]
        if actual==old:
            return True
        if repair or k not in {"2B79917C","22FC5248","44ED4695"}:
            return False
        from review_round2_overlay import SOURCE
        row=json.loads(SOURCE.read_text(encoding="utf-8"))["changed"][k]
        assert old == ["","",row["old"]] and row["old_slots"]==[row["old"]]
        assert row["new_slots"]==[row["new"]]
        return actual==["","",row["new"]]
    require(set(by) == wanted and all(exact_round2(k) for k in steps),
            "B71 geometry requires exact reviewed paragraphs")
    changed = []

    def row(k):
        return next(by[k].iterancestors(W + "tr"))

    def cells(k):
        return row(k).findall(W + "tc")

    for k in ("3F6D596C","2B79917C","661BEEF0"):
        cs = cells(k)
        require(len(cs)==3 and not "".join(text_runs(cs[1])).strip(),
                ("B71 opening geometry changed", k))
        own, body = edge_node(cs[1],"bottom"), edge_node(cs[-1],"bottom")
        require(body.get(W+"val")=="single", ("B71 missing opening stroke", k))
        if own.attrib != body.attrib:
            require(repair and visible_edges(cs[1])=={"right"}, ("B71 opening gap", k))
            own.attrib.clear()
            own.attrib.update(body.attrib)
            changed.append(k)
        require(visible_edges(cs[1])=={"right","bottom"}, ("B71 bad connected rail", k))

    for k,source in (("4A12905A","036B651C"),("4F34B136","67B96A6C")):
        cs=cells(k)
        if len(cs)==2:
            require(repair, ("B71 outer assumption discharged early", k))
            rail=cells(source)[1]
            require(visible_edges(rail)=={"right"} and not any(n.get(PID) for n in rail.iter(W+"p")),
                    ("B71 expected exact native outer rail", source))
            require(not "".join(text_runs(rail)).strip(), ("B71 rail is not empty",source))
            body=only(cs[-1],W+"tcPr")
            width,span=(only(body,W+n) for n in ("tcW","gridSpan"))
            require(width.get(W+"w")=="9706" and span.get(W+"val")=="2", ("B71 legacy cell width",k))
            width.set(W+"w","9531")
            body.remove(span)
            row(k).insert(row(k).index(cs[-1]),deepcopy(rail))
            changed.append(k)
        cs=cells(k)
        require(len(cs)==3 and visible_edges(cs[1])=={"right"}
                and only(cs[-1],W+"tcPr/"+W+"tcW").get(W+"w")=="9531"
                and cs[-1].find(W+"tcPr/"+W+"gridSpan") is None,
                ("B71 wrong proof scope through local conclusion", k))
    require(all(len(cells(k))==2 for k in ("6DE9DA6C","4538BAD7","58E964A2",
                                            "5DB9A555","36089A9A","453A3BFB","337F47C0","34F05024")),
            "B71 discharge or arbitrary resource scope changed")

    fork=row("0A275BE0").getnext()
    require(fork is not None and fork.tag==W+"tr" and fork.getnext() is row("5DB9A555"),
            "B71 M14 connector or common row absent")
    caps=[]
    for tbl in fork.iter(W+"tbl"):
        c=tbl.find(W+"tblPr/"+W+"tblCaption")
        if c is not None and c.get(W+"val") in ("QabliDivisionConnector","QabliExhaustiveDivision"):
            caps.append((tbl,c.get(W+"val")))
    require([v for _,v in caps]==["QabliDivisionConnector","QabliExhaustiveDivision","QabliDivisionConnector"],
            "B71 M14 detached native fork")
    halves=caps[1][0].findall(W+"tr/"+W+"tc")
    require([tuple(p.get(PID) for p in c.iter(W+"p") if p.get(PID)) for c in halves] ==
            [("22FC5248",),("44ED4695",)], "B71 M14 branch identity changed")
    pr=fork.find(W+"trPr")
    lock=pr.find(W+"cantSplit") if pr is not None else None
    if lock is None:
        require(repair and (pr is None or not len(pr) and not pr.attrib),
                "B71 M14 branch may split")
        if pr is None:
            pr=fork.makeelement(W+"trPr")
            fork.insert(0,pr)
        pr.append(pr.makeelement(W+"cantSplit"))
        changed.append("0A275BE0")
    else:
        require(len(pr)==1 and not pr.attrib and not lock.attrib and not len(lock),
                "B71 M14 fork pagination drift")

    for k in ("2C038BD0","1F176B3A","6079608B","2B79917C","0A275BE0","22FC5248","44ED4695"):
        props=only(by[k],W+"pPr")
        keep=props.find(W+"keepNext")
        if keep is None:
            require(repair,("B71 missing keepNext",k))
            i=1 if len(props) and props[0].tag==W+"pStyle" else 0
            props.insert(i,props.makeelement(W+"keepNext",{W+"val":"1"}))
            changed.append(k)
        else:
            require(len(props.findall(W+"keepNext"))==1 and not len(keep)
                    and keep.get(W+"val","1")=="1",("B71 bad keepNext",k))
    return list(dict.fromkeys(changed))


B72_PROOFS = (
    ("023F422F","4FDAB507","145FB0FA",
     ("361532B9","6647BD1E","692F26E6","50F44130","45759D0A","4C1650DD","0F290C06","34BEFE93")),
    ("1E391051","0E33AEC6","6FC49002",
     ("62D591C3","3645DB8E","310497C6","183F61D2","5298756D","3DDDC305","7F8F6A48","3BED59B2")),
    ("1B96E027","0621ED85","5EA1C761",
     ("7F6AB9B0","3C6292E4","2CAA1BB5","14F5B14B","309F491D","69C4A038","37437782","324C9709")),
)


def _b72_theorem_scopes(root, ledger_path, repair=False):
    approved=json.loads(Path(ledger_path).read_text(encoding="utf-8"))["paragraphs"]
    selected=[]
    for headings in B72_PROOFS:
        steps=set(headings[-1])
        if steps & approved.keys():
            require(steps <= approved.keys(), ("B72 partial single-theorem profile",headings[0]))
            selected.append(headings)
    if not selected:
        return None
    wanted={k for title,statement,rubric,steps in selected for k in (title,statement,rubric,*steps)}
    # Allow the identical historical M17 Arm A rail as a template when M17 is not edited.
    wanted.add("310497C6")
    by={}
    for p in root.iter(W+"p"):
        k=p.get(PID)
        if k in wanted:
            require(k not in by, ("B72 duplicate",k))
            by[k]=p
    require(wanted==by.keys() and all(text_runs(by[k])==approved[k]["after"]
            for *_,steps in selected for k in steps), "B72 text mismatch")
    changed=[]
    def row(k):
        return next(by[k].iterancestors(W+"tr"))
    def cells(k):
        return row(k).findall(W+"tc")
    def table(k):
        return next(row(k).iterancestors(W+"tbl"))
    def caption(t):
        return only(only(t,W+"tblPr"),W+"tblCaption").get(W+"val")
    def widths(t):
        return tuple(c.get(W+"w") for c in only(t,W+"tblGrid"))
    def width(c):
        return only(only(c,W+"tcPr"),W+"tcW")
    def empty(c):
        return not "".join(text_runs(c)).strip() and not any(p.get(PID) for p in c.iter(W+"p"))
    def join(k,w):
        cs=cells(k)
        require(len(cs)==3 and width(cs[1]).get(W+"w")==w and empty(cs[1]),
                ("B72 opening rail shape",k))
        own,body=edge_node(cs[1],"bottom"),edge_node(cs[-1],"bottom")
        require(body.get(W+"val")=="single", ("B72 missing stroke",k))
        if own.attrib!=body.attrib:
            require(repair and visible_edges(cs[1])=={"right"}, ("B72 opening gap",k))
            own.attrib.clear()
            own.attrib.update(body.attrib)
            changed.append(k)
        require(visible_edges(cs[1])=={"right","bottom"}, ("B72 wrong opening rail",k))
    def keep(k):
        props=only(by[k],W+"pPr")
        nodes=props.findall(W+"keepNext")
        if not nodes:
            require(repair,("B72 need next",k))
            i=1 if len(props) and props[0].tag==W+"pStyle" else 0
            props.insert(i,props.makeelement(W+"keepNext",{W+"val":"1"}))
            changed.append(k)
        else:
            require(len(nodes)==1 and nodes[0].get(W+"val","1")=="1",("B72 unexpected keep",k))
    for title,statement,rubric,steps in selected:
        s1,s2,s3,s4,s5,s6,s7,s8=steps
        join(s1,"175")
        base=table(s1)
        require(caption(base)=="QabliFitch" and base.getparent().tag==W+"body",
                ("B72 native parent",title))
        if title=="1B96E027":
            require(widths(base)==("760","175","9531")
                    and all(table(k) is base for k in steps)
                    and all(len(cells(k))==3 and visible_edges(cells(k)[1])=={"right"}
                            for k in steps[1:6])
                    and all(len(cells(k))==2 for k in steps[6:]),
                    "B72 M18 discharge/linear scope")
            continue
        require(widths(base)==("760","175","175","9356")
                and table(s2) is table(s7) is table(s8) is base,("B72 parent branches",title))
        require(len(cells(s2))==3 and visible_edges(cells(s2)[1])=={"right"},
                ("B72 divider parent rail",title))
        require(len(cells(s8))==2 and len(cells(s7))==(2 if title=="023F422F" else 3)
                and (title=="023F422F" or visible_edges(cells(s7)[1])=={"right"}),
                ("B72 common/discharge scope",title))
        a,b=table(s3),table(s4)
        require(caption(a)==caption(b)=="QabliDivisionBranchProof" and a is not b
                and all(table(k) is b for k in (s5,s6)),("B72 sibling split structure",title))
        if title=="023F422F" and widths(a)==("620","4025"):
            require(repair and len(cells(s3))==2 and width(cells(s3)[1]).get(W+"w")=="4025",
                    "B72 M16 A lacks native rail")
            template=cells("310497C6")
            require(len(template)==3 and width(template[1]).get(W+"w")=="125" and empty(template[1]),
                    "B72 M16 native branch template changed")
            source_bottom=edge_node(template[-1],"bottom")
            source_rail=deepcopy(template[1])
            r_edge=edge_node(source_rail,"bottom")
            r_edge.attrib.clear(); r_edge.attrib.update(source_bottom.attrib)
            grid=only(a,W+"tblGrid")
            grid[1].set(W+"w","3900")
            grid.insert(1,grid.makeelement(W+"gridCol",{W+"w":"125"}))
            body=cells(s3)[-1]
            width(body).set(W+"w","3900")
            bottom=edge_node(body,"bottom")
            bottom.attrib.clear()
            bottom.attrib.update(source_bottom.attrib)
            row(s3).insert(row(s3).index(body),source_rail)
            changed.append(s3)
        require(widths(a)==("620","125","3900") and widths(b)==("620","125","3901"),
                ("B72 branch grid",title))
        join(s3,"125")
        join(s4,"125")
        require(all(len(cells(k))==3 and visible_edges(cells(k)[1])=={"right"} for k in (s5,s6)),
                ("B72 local branch persists",title))
        carrier=row(s2).getnext()
        require(carrier is not None and carrier.getnext() is row(s7),
                ("B72 split/merge carrier shifted",title))
        items=[(t,caption(t)) for t in carrier.iter(W+"tbl")]
        known=[(t,name) for t,name in items if name in ("QabliDivisionConnector","QabliExhaustiveDivision")]
        require([name for _,name in known]==["QabliDivisionConnector","QabliExhaustiveDivision","QabliDivisionConnector"],
                ("B72 two connectors required",title))
        halves=known[1][0].findall(W+"tr/"+W+"tc")
        require([tuple(p.get(PID) for p in c.iter(W+"p") if p.get(PID)) for c in halves]==
                [(s3,),(s4,s5,s6)],("B72 numbered branch ordering",title))
        pr=carrier.find(W+"trPr")
        if pr is None:
            require(repair,("B72 no split lock",title))
            pr=carrier.makeelement(W+"trPr")
            carrier.insert(0,pr)
        locks=pr.findall(W+"cantSplit")
        if not locks:
            require(repair and not len(pr) and not pr.attrib,("B72 split lock changed",title))
            pr.append(pr.makeelement(W+"cantSplit"))
            changed.append(s2)
        else:
            require(len(pr)==len(locks)==1 and not locks[0].attrib,("B72 split lock",title))
        for k in (statement,rubric,s1,s2,s3,s6):
            keep(k)
    return list(dict.fromkeys(changed))


B73_PROOFS = (
    ("3F4B01D2","3B91AF0E","5EF576CA",
     ("09DB00E6","31BE1F0B","65B9B845","20DF0FA7","28683251","405F0D31","34B0F963")),
    ("588BA350","727D9D94","5EAAF4CD",
     ("5F7E4B84","0B23F600","7DA118D1","2841FA52","062CE0F4","02BE96DC","64AE1B76","066057CA")),
    ("3914834D","62FDED2C","4280A6C6",
     ("5C8AC216","52449CC2","2D3EA55B","575A5698","3FB8EA72","34070077","0BA9A209","05B9EDB8","48E15308")),
)


def _b73_theorem_scopes(root, ledger_path, repair=False):
    approved = json.loads(Path(ledger_path).read_text(encoding="utf-8"))["paragraphs"]
    wanted = {k for *_,keys in B73_PROOFS for k in keys}
    if not wanted & approved.keys():
        return None
    require(wanted <= approved.keys(), "B73 partial ordered native scope")
    targets = wanted | {k for h, s, r, _ in B73_PROOFS for k in (h,s,r)}
    by = {}
    for p in root.iter(W+"p"):
        k = p.get(PID)
        if k in targets:
            require(k not in by, ("B73 repeated paragraph anchor",k))
            by[k]=p
    def exact_approved(k):
        old=approved[k]["after"]
        actual=text_runs(by[k])
        if actual==old:
            return True
        if k!="575A5698":
            return False
        # The late Q12/prelim round corrects only the citation in this
        # one existing carrier. Verify its exact predecessor and native
        # slots, leaving the two original empty runs untouched.
        from review_round1_overlay import SOURCE
        row=json.loads(SOURCE.read_text(encoding="utf-8"))["changed"][k]
        assert [x for x in old if x]==row["old_slots"]
        assert "".join(old)==row["old"] and old[:2]==["",""]
        assert len(row["new_slots"])==1 and row["new_slots"][0]==row["new"]
        return actual==["","",row["new_slots"][0]]
    require(by.keys()==targets and all(exact_approved(k) for k in wanted),
            "B73 geometry is limited to exact approved prose")
    changes=[]
    for head,statement,rubric,keys in B73_PROOFS:
        rows=[next(by[k].iterancestors(W+"tr")) for k in keys]
        parent=next(rows[0].iterancestors(W+"tbl"))
        require(parent.getparent().tag==W+"body"
                and only(only(parent,W+"tblPr"),W+"tblCaption").get(W+"val")=="QabliFitch"
                and tuple(n.get(W+"w") for n in only(parent,W+"tblGrid"))==("760","175","9531")
                and parent.findall(W+"tr")==rows
                and tuple(n.get(PID) for n in parent.iter(W+"p") if n.get(PID))==keys,
                ("B73 carrier, order, or grid changed",head))
        for i,r in enumerate(rows):
            c=r.findall(W+"tc")
            require(len(c)==(3 if i<len(rows)-2 else 2),("B73 discharge moved",keys[i]))
            body=c[-1]
            target="9531" if i<len(rows)-2 else "9706"
            require(only(only(body,W+"tcPr"),W+"tcW").get(W+"w")==target,
                    ("B73 line width drift",keys[i]))
            if i>=len(rows)-2:
                require(only(only(body,W+"tcPr"),W+"gridSpan").get(W+"val")=="2",
                        ("B73 discharged rows not full-width",keys[i]))
                continue
            rail=c[1]
            require(not "".join(text_runs(rail)).strip()
                    and not any(p.get(PID) for p in rail.iter(W+"p")),
                    ("B73 rail not empty",keys[i]))
            if i==0:
                stroke,under=edge_node(rail,"bottom"),edge_node(body,"bottom")
                require(under.get(W+"val")=="single",("B73 opening body missing stroke",keys[0]))
                if stroke.attrib!=under.attrib:
                    require(repair and visible_edges(rail)=={"right"},
                            ("B73 detached assumption opening",keys[0]))
                    stroke.attrib.clear()
                    stroke.attrib.update(under.attrib)
                    changes.append(keys[0])
                require(visible_edges(rail)=={"right","bottom"},
                        ("B73 malformed joined opening",keys[0]))
            else:
                require(visible_edges(rail)=={"right"},("B73 open scope interrupted",keys[i]))
        for k in (head,statement,rubric):
            props=only(by[k],W+"pPr")
            opts=props.findall(W+"keepNext")
            if not opts:
                require(repair,("B73 heading not kept with proof",k))
                idx=1 if len(props) and props[0].tag==W+"pStyle" else 0
                props.insert(idx,props.makeelement(W+"keepNext",{W+"val":"1"}))
                changes.append(k)
            else:
                require(len(opts)==1 and not len(opts[0]) and opts[0].get(W+"val","1")=="1",
                        ("B73 heading pagination shifted",k))
    return changes


B74_PROOFS = (
    ("073B33AD","053A1831","20BEC6F3",
     ("51E32621","123A8F44","6B96DDEC","15CC85BF",
      "6233B026","73F991BF","48593476","213E783F")),
)


def _b74_theorem_scopes(root, ledger_path, repair=False):
    approved = json.loads(Path(ledger_path).read_text(encoding="utf-8"))["paragraphs"]
    wanted = {k for *_, keys in B74_PROOFS for k in keys}
    if not wanted & approved.keys():
        return None
    require(wanted <= approved.keys(), "B74 partial ordered native scope")
    targets = wanted | {k for h, s, r, _ in B74_PROOFS for k in (h, s, r)}
    by = {}
    for p in root.iter(W + "p"):
        key = p.get(PID)
        if key in targets:
            require(key not in by, ("B74 repeated paragraph anchor", key))
            by[key] = p
    require(by.keys() == targets and all(text_runs(by[k]) == approved[k]["after"] for k in wanted),
            "B74 geometry is limited to exact approved prose")
    changes = []
    for head, statement, rubric, keys in B74_PROOFS:
        rows = [next(by[k].iterancestors(W + "tr")) for k in keys]
        parent = next(rows[0].iterancestors(W + "tbl"))
        require(parent.getparent().tag == W + "body"
                and only(only(parent, W + "tblPr"), W + "tblCaption").get(W + "val") == "QabliFitch"
                and tuple(n.get(W + "w") for n in only(parent, W + "tblGrid")) == ("760", "175", "9531")
                and parent.findall(W + "tr") == rows
                and tuple(n.get(PID) for n in parent.iter(W + "p") if n.get(PID)) == keys,
                ("B74 carrier, order, or grid changed", head))
        for i, row in enumerate(rows):
            cells = row.findall(W + "tc")
            require(len(cells) == (3 if i < len(rows) - 2 else 2),
                    ("B74 discharge moved", keys[i]))
            proof = cells[-1]
            target = "9531" if i < len(rows) - 2 else "9706"
            require(only(only(proof, W + "tcPr"), W + "tcW").get(W + "w") == target,
                    ("B74 line width drift", keys[i]))
            if i >= len(rows) - 2:
                require(only(only(proof, W + "tcPr"), W + "gridSpan").get(W + "val") == "2",
                        ("B74 discharged rows not full-width", keys[i]))
                continue
            rail = cells[1]
            require(not "".join(text_runs(rail)).strip()
                    and not any(p.get(PID) for p in rail.iter(W + "p")),
                    ("B74 rail not empty", keys[i]))
            if i == 0:
                stroke, under = edge_node(rail, "bottom"), edge_node(proof, "bottom")
                require(under.get(W + "val") == "single",
                        ("B74 opening body missing stroke", keys[0]))
                if stroke.attrib != under.attrib:
                    require(repair and visible_edges(rail) == {"right"},
                            ("B74 detached assumption opening", keys[0]))
                    stroke.attrib.clear()
                    stroke.attrib.update(under.attrib)
                    changes.append(keys[0])
                require(visible_edges(rail) == {"right", "bottom"},
                        ("B74 malformed joined opening", keys[0]))
            else:
                require(visible_edges(rail) == {"right"},
                        ("B74 open scope interrupted", keys[i]))
        for key in (head, statement, rubric):
            props = only(by[key], W + "pPr")
            keep = props.findall(W + "keepNext")
            if not keep:
                require(repair, ("B74 heading not kept with proof", key))
                index = 1 if len(props) and props[0].tag == W + "pStyle" else 0
                props.insert(index, props.makeelement(W + "keepNext", {W + "val": "1"}))
                changes.append(key)
            else:
                require(len(keep) == 1 and not len(keep[0]) and keep[0].get(W + "val", "1") == "1",
                        ("B74 heading pagination shifted", key))
    return changes


def published_linear_qabli_carriers(root, ledger_path=LEDGER):
    """Keep reviewed carriers whose extra native rail is absent in preclassic."""
    # The legacy state has two cells at these exact closure anchors. Only
    # source-matched published carriers are exempted from historical restore.
    specs=(("3ACE5919",B70_PROOFS[2][3],_b70_theorem_scopes),
           ("4A12905A",B71_PROOFS[0][3],_b71_theorem_scopes),
           ("4F34B136",B71_PROOFS[2][3],_b71_theorem_scopes))
    wanted={k for marker,keys,_ in specs for k in keys}
    by={}
    for p in root.iter(W+"p"):
        pid=p.get(PID)
        if pid in wanted:
            require(pid not in by, ("published linear Qabli duplicate paragraph",pid))
            by[pid]=p
    exact=set()
    validated=set()
    body=only(root,W+"body")
    for marker, keys, guard in specs:
        if marker not in by:
            continue
        row=next(by[marker].iterancestors(W+"tr"),None)
        if row is None or len(row.findall(W+"tc"))==2:
            continue
        require(len(row.findall(W+"tc"))==3, ("published linear Qabli unknown carrier",marker))
        if guard not in validated:
            require(guard(root,ledger_path) is not None, ("published linear Qabli source missing",marker))
            validated.add(guard)
        table=next(row.iterancestors(W+"tbl"))
        require(table.getparent() is body and
                tuple(p.get(PID) for p in table.iter(W+"p") if p.get(PID))==keys and
                only(only(table,W+"tblPr"),W+"tblCaption").get(W+"val")=="QabliFitch",
                ("published linear Qabli identity changed",marker))
        exact.add(table)
    return exact


def repair_reviewed_qabli_fitch(root, ledger_path=LEDGER):
    profile = locate_profile(root, ledger_path)
    th6 = locate_theorem6(root, ledger_path)
    th11_12 = locate_theorems_11_12(root, ledger_path)
    th14 = locate_theorem14(root, ledger_path)
    th16_18_19 = locate_theorems_16_18_19(root, ledger_path)
    b63 = locate_b63_qabli(root, ledger_path)
    b64_t2 = locate_b64_t2(root, ledger_path)
    b65 = locate_b65(root, ledger_path)
    b66 = locate_b66(root, ledger_path)
    if profile is None and th6 is None and th11_12 is None and th14 is None and th16_18_19 is None and b63 is None and b64_t2 is None and b65 is None and b66 is None:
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
    todo63 = [(pid, kind, row, cells) for pid, kind, row, cells, pending in (b63 or []) if pending]
    for _, kind, row, cells in todo + todo11_12 + todo14 + todo16_18_19 + todo63:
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
    changed_b64 = _b64_t2_apply(root, B64_T2_NUMBERED_AFTER, repair=True) if b64_t2 is not None else []
    changed_b65 = _b65_join(b65)
    if b65 is not None:
        changed_b65.extend(_b65_keep_following(root, repair=True))
    changed_b66 = _b66_connect(b66)
    changed_b66.extend(_b66_m3_keep_branch(b66, repair=True))
    changed_b67 = _b67_m6_keep(root, ledger_path, repair=True)
    changed_b69 = _b69_definition_scopes(root, ledger_path, repair=True) or []
    changed_b70 = _b70_theorem_scopes(root, ledger_path, repair=True) or []
    changed_b71 = _b71_theorem_scopes(root, ledger_path, repair=True) or []
    changed_b72 = _b72_theorem_scopes(root, ledger_path, repair=True) or []
    changed_b73 = _b73_theorem_scopes(root, ledger_path, repair=True) or []
    changed_b74 = _b74_theorem_scopes(root, ledger_path, repair=True) or []
    report = check_reviewed_qabli_fitch(root, ledger_path)
    return {**report, "changed": [pid for pid, *_ in todo] + [pid for pid, *_ in todo6]
            + [pid for pid, *_ in todo11_12] + [pid for pid, *_ in todo14]
            + [pid for pid, *_ in todo16_18_19] + [pid for pid, *_ in todo63] + changed_b64 + changed_b65 + changed_b66 + changed_b67 + changed_b69 + changed_b70 + changed_b71 + changed_b72 + changed_b73 + changed_b74}


def check_reviewed_qabli_fitch(root, ledger_path=LEDGER):
    profile = locate_profile(root, ledger_path)
    th6 = locate_theorem6(root, ledger_path)
    th11_12 = locate_theorems_11_12(root, ledger_path)
    th14 = locate_theorem14(root, ledger_path)
    th16_18_19 = locate_theorems_16_18_19(root, ledger_path)
    b63 = locate_b63_qabli(root, ledger_path)
    b64_t2 = locate_b64_t2(root, ledger_path)
    b65 = locate_b65(root, ledger_path)
    b66 = locate_b66(root, ledger_path)
    if profile is None and th6 is None and th11_12 is None and th14 is None and th16_18_19 is None and b63 is None and b64_t2 is None and b65 is None and b66 is None:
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
    if b63 is not None:
        require(not any(pending for *_, pending in b63), "final B63 Qabli still has a legacy opening")
        active.append("B63-th20-25")
        ids.extend(pid for pid, *_ in b63)
    if b64_t2 is not None:
        _b64_t2_need(b64_t2[2], "final T2 still has the legacy shared branch or discharge")
        active.append("B64-t2-conditional")
        ids.extend(B64_T2_IDS[i] for i in (0, 2, 3, 4, 5, 6, 7))
    if b65 is not None:
        require(not any(pending for *_, pending in b65), "final B65 T3/M1 still has a legacy opening")
        _b65_keep_following(root)
        active.append("B65-t3-m1")
        ids.extend(B65_OPENINGS)
    if b66 is not None:
        require(not any(pending for *_, pending in b66), "final B66 M2--M4 still has a legacy opening")
        _b66_m3_keep_branch(b66)
        active.append("B66-m2-m4")
        ids.extend(B66_OPENINGS)
    _b67_m6_keep(root, ledger_path)
    if _b69_definition_scopes(root, ledger_path) is not None:
        active.append("B69-T5--T7")
        ids.extend(k for _, _, _, steps, _, _ in B69_PROOFS for k in steps)
    if _b70_theorem_scopes(root, ledger_path) is not None:
        active.append("B70-M10--M12")
        ids.extend(k for *_, steps in B70_PROOFS for k in steps)
    if _b71_theorem_scopes(root, ledger_path) is not None:
        active.append("B71-M13--M15")
        ids.extend(k for *_, steps in B71_PROOFS for k in steps)
    if _b72_theorem_scopes(root, ledger_path) is not None:
        active.append("B72-M16--M18")
        ids.extend(k for *_, steps in B72_PROOFS for k in steps)
    if _b73_theorem_scopes(root, ledger_path) is not None:
        active.append("B73-M19--M21")
        ids.extend(k for *_, steps in B73_PROOFS for k in steps)
    if _b74_theorem_scopes(root, ledger_path) is not None:
        active.append("B74-M22")
        ids.extend(k for *_, steps in B74_PROOFS for k in steps)
    return {"status": "verified", "profile": "+".join(active), "rows": ids}
