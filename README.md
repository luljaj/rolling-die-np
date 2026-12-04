# Checking the rolling-die reduction in Lean

## Manuscript

Luka Uljaj, [*Spanning a Fully Labeled Rectangle with a Rolling Die*](paper/paper.pdf), December 2026. This preprint has not received human peer review. AI systems assisted in developing the reduction, implementing the formalization and executable checks, searching the literature, drafting the manuscript and reviewing the argument. The author takes responsibility for the submitted work.

[Reproduce the computations](paper/REPRODUCE.md) or [compare the paper with the Lean development](paper/correspondence.md). The manuscript and figures are licensed under [CC BY 4.0](paper/LICENSE). The Lean code and Python supplement are licensed under [Apache-2.0](LICENSE).

## Formal statement

Lean proves that deciding whether a standard die can traverse a fully labeled rectangle exactly once per square is NP-complete. The result holds with a free start and also when the upper-left starting square and full initial orientation are prescribed, for either standard die handedness. The final theorems are `DiceReduction.Plesnik.Layout.board_npComplete` and `DiceReduction.Plesnik.Layout.marked_npComplete`. [FormulaBoardNPComplete.lean](DiceReduction/FormulaBoardNPComplete.lean)

## Run the checker

Install [elan](https://github.com/leanprover/elan), enter this directory and run

```sh
elan toolchain install leanprover/lean4:v4.19.0
lake build
lake env lean TryIt.lean
lake env lean Sanity.lean
```

The third theorem, `DiceReduction.Plesnik.Layout.corner_npComplete`, fixes the square and permits any orientation of the given die. [Read the trusted statement and audit](STATEMENT.md).

## What the puzzle asks

The input gives the dimensions of a rectangle and one digit per square. A solution visits every square exactly once, rolls the die across a shared edge at each move, and shows the printed digit on top at every visit. Lean states these three requirements in [Board.lean](DiceReduction/Board.lean).

The reduction starts with a Boolean formula. Its directed graph has a Hamiltonian cycle exactly when the formula has a satisfying assignment. The construction turns that graph into a rectangle whose legal die routes encode the same yes/no answer. Polynomial running time for writing the rectangle gives hardness. For membership in NP, a machine guesses a route and checks the squares, the rolls, and the digits. See [PolynomialReduction.lean](DiceReduction/PolynomialReduction.lean) and [BoardNPRecognizer.lean](DiceReduction/BoardNPRecognizer.lean).

## Try it on two whole boards

[TryIt.lean](TryIt.lean) builds two event streams. The first creates a pair of lanes and closes it. The second closes one pair before creating and closing another. Lean checks that the resulting 6-by-45 board has a spanning route and the 6-by-61 board cannot have one. The numbers 2 and 4 printed next to their dimensions are counts of Boolean colorings. A single loop can be colored either way. Two separate loops can be colored independently.

The same file compares every adjacency list of the empty formula with an independent 12-vertex table. For a one-variable formula with a repeated literal, it prints `(142, true)` when all 142 cyclic rows agree with the geometric construction.

To see a rejected claim, copy `TryIt.lean` to `MyTest.lean`, change the middle `false` to `true` in the five-column switch example, and run `lake env lean MyTest.lean`. The final commands check the two theorem types and print their foundational axioms. The test fails if either theorem uses an axiom outside `propext`, `Classical.choice`, and `Quot.sound`.

## What the checker establishes

| Statement | Lean entry point |
| --- | --- |
| One finite deterministic one-tape machine writes the board for every encoded three-literal formula within a polynomial clock. | [FormulaBoardNPComplete.lean](DiceReduction/FormulaBoardNPComplete.lean), `compileFormulaMachine` and `compileFormula_encode` |
| The sweep machine turns the embedded graph into the event stream consumed by the printer, including closing the outer boundary. | [PlaneBitCompiler.lean](DiceReduction/PlaneBitCompiler.lean), `sweepTransduction` and `sweepOutput_graphScene` |
| A polynomial one-tape machine reads a binary three-literal formula and writes its oriented layout, including crossing order and attachment slots. | [FormulaLayoutBitPrinter.lean](DiceReduction/FormulaLayoutBitPrinter.lean), `layoutTransduction` and `layoutBits_encode` |
| The polynomial-time row writer encodes exactly the geometric cyclic rows of every formula. A second machine resolves their edge references into numbered adjacency tables. | [FormulaBoardNPComplete.lean](DiceReduction/FormulaBoardNPComplete.lean), `numericRows_eq_physical` and `ribbonBits_layoutOf`, and [FormulaRibbon.lean](DiceReduction/FormulaRibbon.lean), `formulaRibbon_resolves` |
| A deterministic, polynomially clocked one-tape machine converts the input of any NP recognizer to a binary three-literal formula. The formula is satisfiable exactly when the recognizer accepts. | [CookBitCompiler.lean](DiceReduction/CookBitCompiler.lean), `Bit.recognizerFormulaTransduction` and `Bit.recognizerFormula_correct` |
| On every binary input the formula-to-board program preserves yes/no answers, rejects malformed formulas by producing a rejected word, and has an explicit polynomial output-length bound. | [FormulaBoard.lean](DiceReduction/FormulaBoard.lean), `binaryFormulaBoard_correct` and `binaryFormulaBoard_length` |
| Every directed arc in the numbered graph matches an oriented edge of the assembled spherical map, including all internal gadget arcs and the segments joining gadgets. | [PlesnikGlobalEdges.lean](DiceReduction/PlesnikGlobalEdges.lean), `surfaceArcWitnesses` and `board_of_formula` |
| The complete board printer takes an encoded width and gate list and writes the board bits on one tape within a polynomial clock, including for gates clipped by the edge. | [BoardBitPrinter.lean](DiceReduction/BoardBitPrinter.lean), `BoardBit.boardPrintTransduction` |
| A 3SAT formula gives a numbered, routed directed graph whose Hamiltonian cycles exist exactly for satisfiable formulas. Its vertex and arc counts have explicit polynomial bounds. | [PlesnikNumbering.lean](DiceReduction/PlesnikNumbering.lean), `Layout.numbered_hamiltonian`, and [PlesnikSize.lean](DiceReduction/PlesnikSize.lean) |
| A polynomially clocked one-tape nondeterministic Turing machine recognizes the binary board language, including rejection of malformed inputs. This proves NP membership. The fixed-start version accepts for a prescribed standard die. | [BoardNPRecognizer.lean](DiceReduction/BoardNPRecognizer.lean), `BoardStack.recognizer` and `BoardStack.fixedRecognizer` |
| Every formula has an assembled spherical map with its clause, variable, relay and crossing gadgets. The proof checks all cyclic edge orders and the face census. | [PlesnikSurface.lean](DiceReduction/PlesnikSurface.lean), `Layout.formula_surface` |
| Every vertex of the assembled map has three edge ends. Given a correspondence between its unordered incident triples and the numbered graph, a finite test recovers the cyclic orders needed by the board theorem. | [PlesnikSurfaceRead.lean](DiceReduction/PlesnikSurfaceRead.lean), `Layout.board_of_surface_rows` |
| Every segment on both sides of a double station connects the intended consecutive sockets, including the direct edge on an unused literal. Each clause occurrence connects to its numbered pair of clause vertices. | [PlesnikPolygonChains.lean](DiceReduction/PlesnikPolygonChains.lean), `polygon_slot_chain`, and [PlesnikPlacedStations.lean](DiceReduction/PlesnikPlacedStations.lean), `actual_clause_bypass` |
| Two deterministic one-tape polynomial-time reductions can run in sequence. The combined machine takes exactly the sum of their individual step counts. | [OneTapeComposition.lean](DiceReduction/OneTapeComposition.lean), `Complexity.stops_seq` and `Transduction.comp` |
| An original directed graph with one or two incoming and outgoing arcs at each vertex and a compatible spherical embedding compiles to a board. Hamiltonicity is equivalent to board solvability, including for a prescribed start. | [GraphSourceDCEL.lean](DiceReduction/GraphSourceDCEL.lean), `SourceDCEL.board` |
| A polynomially bounded binary witness is accepted exactly for solvable boards. The verifier has an explicit transition bound and bounds on register values. | [VerifierNP.lean](DiceReduction/VerifierNP.lean) and [VerifierWords.lean](DiceReduction/VerifierWords.lean) |
| A Hamiltonian cycle in the source digraph corresponds to connectivity of the chosen main/proxy wiring. | [GraphOrders.lean](DiceReduction/GraphOrders.lean), `source_cycle_iff_explicit_wiring` |
| A plane diagram with the stated finite embedding data compiles to a board of at most cubic area in its number of disks. Solvability is equivalent to connectivity for some choice. | [PlaneBoard.lean](DiceReduction/PlaneBoard.lean), `plane_board` |
| On any accepted event stream, having a legal spanning die route on the actual rectangle is equivalent in both directions to its one-component test. | [CompiledBoard.lean](DiceReduction/CompiledBoard.lean), `compiled_board_iff` |
| The same equivalence holds when the start is fixed to the upper-left square with a prescribed full pose, for either standard die after relabeling the printed digits. | [CompiledBoard.lean](DiceReduction/CompiledBoard.lean), `compiled_fixed_iff` |

For the empty formula, [PlesnikEmptyBoard.lean](DiceReduction/PlesnikEmptyBoard.lean) also verifies the reduction through an explicit 12-vertex graph and face table. For general formulas, `formulaBoard_correct` applies to both the ordinary puzzle and the stated fixed-start variants.
