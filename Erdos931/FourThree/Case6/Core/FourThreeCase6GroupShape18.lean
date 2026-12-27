module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6Witness

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6ShapePart18 :
    case6GroupsPart18.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by decide +kernel

theorem case6TopCountPart18 :
    (case6GroupsPart18.filter (fun g => decide (g.s=0 ∧ g.t=0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6ShapePart19 :
    case6GroupsPart19.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by decide +kernel

theorem case6TopCountPart19 :
    (case6GroupsPart19.filter (fun g => decide (g.s=0 ∧ g.t=0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree
