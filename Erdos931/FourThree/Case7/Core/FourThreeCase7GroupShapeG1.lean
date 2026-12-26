module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7Witness

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7ShapePart12 :
    case7GroupsPart12.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart12 :
    (case7GroupsPart12.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case7ShapePart13 :
    case7GroupsPart13.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart13 :
    (case7GroupsPart13.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case7ShapePart14 :
    case7GroupsPart14.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart14 :
    (case7GroupsPart14.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case7ShapePart15 :
    case7GroupsPart15.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart15 :
    (case7GroupsPart15.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case7ShapePart16 :
    case7GroupsPart16.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart16 :
    (case7GroupsPart16.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case7ShapePart17 :
    case7GroupsPart17.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart17 :
    (case7GroupsPart17.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case7ShapePart18 :
    case7GroupsPart18.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart18 :
    (case7GroupsPart18.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case7ShapePart19 :
    case7GroupsPart19.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart19 :
    (case7GroupsPart19.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case7ShapePart20 :
    case7GroupsPart20.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart20 :
    (case7GroupsPart20.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case7ShapePart21 :
    case7GroupsPart21.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart21 :
    (case7GroupsPart21.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case7ShapePart22 :
    case7GroupsPart22.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart22 :
    (case7GroupsPart22.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree
