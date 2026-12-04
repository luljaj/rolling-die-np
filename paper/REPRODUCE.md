# Reproducing the rolling-die reduction

From the repository root, enter `supplement/` and run the following with Python 3.12. Leave assertions enabled. The proof checks and compiler use the standard library.

## The finite proof

```sh
python wiring_propagation.py
python audit/unit_tiles.py
python selector_check.py
```

- The first program starts from all 24 rotations and all local degree-two edge choices. It omits exterior pose assumptions. For the doubly guarded rigid tile the domain totals fall from 1,160 to 102 to 71 to 65, one option at each of 65 cells. For the frame they fall from 1,084 to 95 to 64 to 60. The program traces every resulting strand and checks the port pairs, port poses, cell coverage and upper-left starting pose. It also handles the other three guard configurations.
- The second program proves the same signatures using Boolean variables for internal edges, forced one clause at a time. Its imports from the SAT-checker file use only the standard library. The doubly guarded tile has 90 variables and the frame has 80. Both settle in seven rounds.
- The third program fixes each core pose from its collar edge and enumerates perfect matchings of the compatible core graph. Width five has exactly the two matchings drawn in Figure 4. The program also checks both die handedness conventions and a family of larger cores.

Section 7 of the paper proves the exterior hypotheses used by the finite checks for arbitrary widths, including operations against the right wall. Sections 2–5 and 9 prove the result for unbounded source size.

## Construct a board and decode a witness

`example.json` contains the three-town example before cutting the return arc. Vertices 0, 1 and 2 represent s, a and t. An arc ID is its zero-based position in `arcs`. Each `rotations[v]` lists the IDs incident at v in clockwise order in the same plane embedding. The general interface takes a plane directed graph of total degree at most three. Labels in the returned matrix are integers 1 through 6, with row zero at the top.

```python
import json
from pathlib import Path
from source_to_labels import compile_board

source = json.loads(Path("example.json").read_text())
arcs = [tuple(edge) for edge in source["arcs"]]
rows = compile_board(arcs, source["rotations"])
print(len(rows[0]), len(rows))
for row in rows[587:591]:
    print("".join(map(str, row[9:14])))
```

Expected output is the 18-column, 1,889-row board and the patch from the one-page explanation.

```text
18 1889
33333
56215
46314
22222
```

```sh
python readback.py example.json example.moves
python readback.py
```

The first command takes a source and an actual witness, recompiles its board, checks all rolls and distinct visits, reads the used rung at every physical core, and follows the selected arcs. It prints `[0, 1, 2, 0]`. A move file contains N, E, S and W, with optional whitespace. The route can start at either forced endpoint. The second command independently counts the local covers from the labels of this example and checks read-back in both directions. Expect 16 local covers, one spanning route and 34,001 rolls. Counts identify the two traversal directions of one path.

## Additional checks on the construction

```sh
python source_to_labels.py
python audit/plane_wirings.py
python audit/boundary_components.py
python label_only_check.py
python audit/row_transfer.py
```

The source test compares 4,608 directed prism orientations and two multigraph examples. The plane-wiring test compares exact circuit counts on 23,212 settings of 4,994 diagrams. The component checker follows every individual boundary circle and verifies the exact count against the components of the selected graph on 341,080 assignments. It also detects a deliberately reversed disk attachment. The last two programs independently impose the local physical rules. For finished boards of sizes 26 × 5,461 and 26 × 5,077 each finds 256 degree-constrained covers. Respectively zero and one cover span the board in a single path. These prism boards use the direct forced-arc cut in `ribbon_sweep.runs()`. The general `compile_board` interface uses the vertex split in Section 2.

For a larger source test run `python audit/source_graphs.py`. The program compares 316,412 source cases to direct tour counts. An optional independent SAT check of nine boards emitted by the general compiler uses MiniSat 2.2 through Python-SAT. In a disposable Python environment run

```sh
python -m pip install python-sat==1.9.dev25
python audit/sat_boards.py
```

On its cube fixtures with masks 0, 270 and 1295 the tour counts are 0, 1 and 2. The SAT checker takes only digits as input and removes detached cycles until the formula is exhausted. It also physically rolls the die on the recovered paths. These larger comparisons are regression tests.

## Typesetting

The `paper/` directory includes `paper.tex` and its five vector figures. Run `pdflatex -halt-on-error paper.tex` twice in `paper/` with a TeX Live installation. The supplied figures suffice to compile the paper. To redraw them and regenerate the one-page PDF, run `python illustrations.py` from `supplement/` with the ReportLab package installed. The numbers in the explainer are read directly from the compiled example.

## Lean 4.19.0

Clone https://github.com/luljaj/rolling-die-np and check out c907f974250fc6e1c7f2c3a5fc1e122ddfa15fd1. With elan installed, run the following in the repository root.

```sh
elan toolchain install leanprover/lean4:v4.19.0
lake build
lake env lean TryIt.lean
lake env lean Sanity.lean
```

The three final declarations are board_npComplete, marked_npComplete and corner_npComplete in DiceReduction.Plesnik.Layout. Each reports exactly propext, Classical.choice and Quot.sound. See STATEMENT.md in that revision for the definitions and the three starting conditions. The Python programs independently reproduce the manuscript examples.
