# Manuscript and formal development

The two arguments meet at the graph wiring, physical pieces and spanning-path theorem. Lean constructs its own formula instances, layouts, printers and time bounds. It supplies no equivalence proof for the Python compiler.

| Paper | Lean entry point or difference |
| --- | --- |
| §1, Theorem 1 | FormulaBoardNPComplete.lean, board_npComplete and marked_npComplete (namespace DiceReduction.Plesnik.Layout); Corner.lean adds corner_npComplete. BoardNPRecognizer and Corner give actual one-tape recognizers. |
| §2, Lemma 1 (tree) | GraphOrders.lean, source_cycle_iff_explicit_wiring, and GraphSourceDCEL.lean, SourceDCEL.board. Lean constructs the Plesník graph from a numbered formula and uses its own graph encoding. The paper's generic normalization and Python vertex-split interface are separate. |
| §3, Lemma 2 (outline) | GraphOrders and GraphSourceDCEL give the one-component equivalence on the sphere. The paper's exact Euler-characteristic count for each assignment is a stronger intermediate description than the decision iff. |
| §4, strip drawing | PlaneBoard.lean, plane_board; PlaneBitCompiler.lean, sweepTransduction. Lean takes explicit rotation and face data through a combinatorial sweep. |
| §5, lane filling | CompiledBoard.lean, compiled_board_iff; the networks realize strip events. Printed dimensions and ordering need not match the Python compiler for a given graph. |
| §6, switch | DiceSwitch/Physical.lean and the DiceSwitch library; Printer.switchDigit produces a five-column, twenty-row band. TryIt tests the four displayed collar/core rows and allowed vertical moves. |
| §7, rigid and end pieces | TemplateDigits.lean and Printer.lean contain the same 13×3 rigid and 10×6 endpoint arrays (rows × columns). TilesRigidObserved.lean, rigid_section_observed, and TilesFrameRoute handle physical placement and routes. |
| §8, Lemma 3 (finite certificate) | The Lean tile proofs establish the local connections independently. The Python propagation transcripts, unit-clause counts and their implementation are separate certificates. |
| §9, converse and polynomial time | compiled_board_iff, compiled_fixed_iff, formulaBoard_correct, compileFormula_encode and compileFormulaMachine. The fixed-pose yes and unrestricted no cases for the same board also prove hardness of the corner/free-pose predicate. |
| §10, reproducibility | TryIt.lean and Sanity.lean check Lean examples and theorem dependencies. The 34,001-move file, Python decoder, finite comparison counts, and illustrations are executable supplement artifacts. |
