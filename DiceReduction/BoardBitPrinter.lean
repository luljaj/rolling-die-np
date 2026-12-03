import DiceReduction.BoardBitPrinterRows
import DiceReduction.BoardBitProgramMachine

namespace DiceReduction.BoardBit

/-- The board-program interpreter with the verified row writers installed. -/
def printerRows : ProgramMachine.Rows where
  header := RowMachine.header
  band := RowMachine.band
  bottom := RowMachine.bottom
  clock := RowMachine.rowClock
  header_run := RowMachine.within_header
  band_run := RowMachine.within_band
  bottom_run := RowMachine.within_bottom

/-- A polynomially clocked, finite-state one-tape printer for every raw binary input.
On malformed programs its output is empty. -/
def boardPrintTransduction : Cook.Complexity.Transduction boardPrintBits :=
  ProgramMachine.boardTransduction printerRows

theorem boardPrint_run {w : Nat} (wp : 0 < w) (gs : List Strip.Gate) :
    ∃ t ≤ boardPrintTransduction.clock.eval (encodeProgram w gs).length, ∃ final,
      Cook.Complexity.Stops boardPrintTransduction.device
        (boardPrintTransduction.device.tape.start (encodeProgram w gs)) t final ∧
      Cook.Complexity.Clean final (Encoding.input (Printer.render w wp gs)) := by
  simpa only [boardPrintBits_encodeProgram wp gs] using
    boardPrintTransduction.total (encodeProgram w gs)

end DiceReduction.BoardBit