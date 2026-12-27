module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6Witness

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6ShapePart6 :
    case6GroupsPart6.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by decide +kernel

theorem case6TopCountPart6 :
    (case6GroupsPart6.filter (fun g => decide (g.s=0 ∧ g.t=0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6ShapePart7 :
    case6GroupsPart7.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by decide +kernel

theorem case6TopCountPart7 :
    (case6GroupsPart7.filter (fun g => decide (g.s=0 ∧ g.t=0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6ShapePart8 :
    case6GroupsPart8.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by decide +kernel

theorem case6TopCountPart8 :
    (case6GroupsPart8.filter (fun g => decide (g.s=0 ∧ g.t=0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6ShapePart9 :
    case6GroupsPart9.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by decide +kernel

theorem case6TopCountPart9 :
    (case6GroupsPart9.filter (fun g => decide (g.s=0 ∧ g.t=0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6ShapePart10 :
    case6GroupsPart10.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by decide +kernel

theorem case6TopCountPart10 :
    (case6GroupsPart10.filter (fun g => decide (g.s=0 ∧ g.t=0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6ShapePart11 :
    case6GroupsPart11.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by decide +kernel

theorem case6TopCountPart11 :
    (case6GroupsPart11.filter (fun g => decide (g.s=0 ∧ g.t=0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree
