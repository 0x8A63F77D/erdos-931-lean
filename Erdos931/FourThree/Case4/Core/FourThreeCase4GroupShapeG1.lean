module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4Witness

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4ShapePart12 :
    case4GroupsPart12.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart12 :
    (case4GroupsPart12.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

theorem case4ShapePart13 :
    case4GroupsPart13.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart13 :
    (case4GroupsPart13.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

theorem case4ShapePart14 :
    case4GroupsPart14.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart14 :
    (case4GroupsPart14.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

theorem case4ShapePart15 :
    case4GroupsPart15.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart15 :
    (case4GroupsPart15.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

theorem case4ShapePart16 :
    case4GroupsPart16.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart16 :
    (case4GroupsPart16.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

theorem case4ShapePart17 :
    case4GroupsPart17.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart17 :
    (case4GroupsPart17.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

theorem case4ShapePart18 :
    case4GroupsPart18.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart18 :
    (case4GroupsPart18.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

theorem case4ShapePart19 :
    case4GroupsPart19.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart19 :
    (case4GroupsPart19.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

theorem case4ShapePart20 :
    case4GroupsPart20.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart20 :
    (case4GroupsPart20.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

theorem case4ShapePart21 :
    case4GroupsPart21.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart21 :
    (case4GroupsPart21.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

theorem case4ShapePart22 :
    case4GroupsPart22.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart22 :
    (case4GroupsPart22.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree
