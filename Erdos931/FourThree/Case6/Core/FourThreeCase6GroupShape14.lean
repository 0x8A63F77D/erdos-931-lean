module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6Witness

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6ShapePart14 :
    case6GroupsPart14.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by decide +kernel

theorem case6TopCountPart14 :
    (case6GroupsPart14.filter (fun g => decide (g.s=0 ∧ g.t=0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree
