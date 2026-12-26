module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4Witness

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4ShapePart0 :
    case4GroupsPart0.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart0 :
    (case4GroupsPart0.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

theorem case4ShapePart1 :
    case4GroupsPart1.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart1 :
    (case4GroupsPart1.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      1 := by decide

theorem case4ShapePart2 :
    case4GroupsPart2.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart2 :
    (case4GroupsPart2.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

theorem case4ShapePart3 :
    case4GroupsPart3.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart3 :
    (case4GroupsPart3.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

theorem case4ShapePart4 :
    case4GroupsPart4.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart4 :
    (case4GroupsPart4.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

theorem case4ShapePart5 :
    case4GroupsPart5.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart5 :
    (case4GroupsPart5.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

theorem case4ShapePart6 :
    case4GroupsPart6.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart6 :
    (case4GroupsPart6.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

theorem case4ShapePart7 :
    case4GroupsPart7.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart7 :
    (case4GroupsPart7.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

theorem case4ShapePart8 :
    case4GroupsPart8.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart8 :
    (case4GroupsPart8.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

theorem case4ShapePart9 :
    case4GroupsPart9.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart9 :
    (case4GroupsPart9.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

theorem case4ShapePart10 :
    case4GroupsPart10.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart10 :
    (case4GroupsPart10.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

theorem case4ShapePart11 :
    case4GroupsPart11.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case4TopCountPart11 :
    (case4GroupsPart11.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree
