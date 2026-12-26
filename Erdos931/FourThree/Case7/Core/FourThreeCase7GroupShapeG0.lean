module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7Witness

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7ShapePart0 :
    case7GroupsPart0.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart0 :
    (case7GroupsPart0.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case7ShapePart1 :
    case7GroupsPart1.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart1 :
    (case7GroupsPart1.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      1 := by decide

theorem case7ShapePart2 :
    case7GroupsPart2.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart2 :
    (case7GroupsPart2.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case7ShapePart3 :
    case7GroupsPart3.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart3 :
    (case7GroupsPart3.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case7ShapePart4 :
    case7GroupsPart4.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart4 :
    (case7GroupsPart4.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case7ShapePart5 :
    case7GroupsPart5.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart5 :
    (case7GroupsPart5.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case7ShapePart6 :
    case7GroupsPart6.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart6 :
    (case7GroupsPart6.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case7ShapePart7 :
    case7GroupsPart7.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart7 :
    (case7GroupsPart7.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case7ShapePart8 :
    case7GroupsPart8.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart8 :
    (case7GroupsPart8.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case7ShapePart9 :
    case7GroupsPart9.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart9 :
    (case7GroupsPart9.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case7ShapePart10 :
    case7GroupsPart10.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart10 :
    (case7GroupsPart10.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

theorem case7ShapePart11 :
    case7GroupsPart11.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by decide +kernel

theorem case7TopCountPart11 :
    (case7GroupsPart11.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree
