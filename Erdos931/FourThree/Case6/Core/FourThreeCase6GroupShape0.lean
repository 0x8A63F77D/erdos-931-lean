module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6Witness

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6ShapePart0 :
    case6GroupsPart0.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by decide +kernel

theorem case6TopCountPart0 :
    (case6GroupsPart0.filter (fun g => decide (g.s=0 ∧ g.t=0))).length =
      1 := by decide

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6ShapePart1 :
    case6GroupsPart1.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by decide +kernel

theorem case6TopCountPart1 :
    (case6GroupsPart1.filter (fun g => decide (g.s=0 ∧ g.t=0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6ShapePart2 :
    case6GroupsPart2.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by decide +kernel

theorem case6TopCountPart2 :
    (case6GroupsPart2.filter (fun g => decide (g.s=0 ∧ g.t=0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6ShapePart3 :
    case6GroupsPart3.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by decide +kernel

theorem case6TopCountPart3 :
    (case6GroupsPart3.filter (fun g => decide (g.s=0 ∧ g.t=0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6ShapePart4 :
    case6GroupsPart4.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by decide +kernel

theorem case6TopCountPart4 :
    (case6GroupsPart4.filter (fun g => decide (g.s=0 ∧ g.t=0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6ShapePart5 :
    case6GroupsPart5.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by decide +kernel

theorem case6TopCountPart5 :
    (case6GroupsPart5.filter (fun g => decide (g.s=0 ∧ g.t=0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree
