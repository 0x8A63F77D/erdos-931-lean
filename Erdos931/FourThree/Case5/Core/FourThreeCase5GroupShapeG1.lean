module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5Witness

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5ShapePart9 :
    case5GroupsPart9.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 12))) = true := by decide +kernel

theorem case5TopCountPart9 :
    (case5GroupsPart9.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case5ShapePart10 :
    case5GroupsPart10.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 12))) = true := by decide +kernel

theorem case5TopCountPart10 :
    (case5GroupsPart10.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case5ShapePart11 :
    case5GroupsPart11.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 12))) = true := by decide +kernel

theorem case5TopCountPart11 :
    (case5GroupsPart11.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case5ShapePart12 :
    case5GroupsPart12.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 12))) = true := by decide +kernel

theorem case5TopCountPart12 :
    (case5GroupsPart12.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case5ShapePart13 :
    case5GroupsPart13.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 12))) = true := by decide +kernel

theorem case5TopCountPart13 :
    (case5GroupsPart13.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case5ShapePart14 :
    case5GroupsPart14.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 12))) = true := by decide +kernel

theorem case5TopCountPart14 :
    (case5GroupsPart14.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case5ShapePart15 :
    case5GroupsPart15.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 12))) = true := by decide +kernel

theorem case5TopCountPart15 :
    (case5GroupsPart15.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case5ShapePart16 :
    case5GroupsPart16.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 12))) = true := by decide +kernel

theorem case5TopCountPart16 :
    (case5GroupsPart16.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case5ShapePart17 :
    case5GroupsPart17.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 12))) = true := by decide +kernel

theorem case5TopCountPart17 :
    (case5GroupsPart17.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree
