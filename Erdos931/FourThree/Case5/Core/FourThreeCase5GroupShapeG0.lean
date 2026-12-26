module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5Witness

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5ShapePart0 :
    case5GroupsPart0.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 12))) = true := by decide +kernel

theorem case5TopCountPart0 :
    (case5GroupsPart0.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case5ShapePart1 :
    case5GroupsPart1.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 12))) = true := by decide +kernel

theorem case5TopCountPart1 :
    (case5GroupsPart1.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      1 := by decide

theorem case5ShapePart2 :
    case5GroupsPart2.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 12))) = true := by decide +kernel

theorem case5TopCountPart2 :
    (case5GroupsPart2.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case5ShapePart3 :
    case5GroupsPart3.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 12))) = true := by decide +kernel

theorem case5TopCountPart3 :
    (case5GroupsPart3.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case5ShapePart4 :
    case5GroupsPart4.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 12))) = true := by decide +kernel

theorem case5TopCountPart4 :
    (case5GroupsPart4.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case5ShapePart5 :
    case5GroupsPart5.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 12))) = true := by decide +kernel

theorem case5TopCountPart5 :
    (case5GroupsPart5.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case5ShapePart6 :
    case5GroupsPart6.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 12))) = true := by decide +kernel

theorem case5TopCountPart6 :
    (case5GroupsPart6.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case5ShapePart7 :
    case5GroupsPart7.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 12))) = true := by decide +kernel

theorem case5TopCountPart7 :
    (case5GroupsPart7.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case5ShapePart8 :
    case5GroupsPart8.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 12))) = true := by decide +kernel

theorem case5TopCountPart8 :
    (case5GroupsPart8.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree
