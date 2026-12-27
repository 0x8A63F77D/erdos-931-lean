module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6Witness

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6ShapePart12 :
    case6GroupsPart12.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by decide +kernel

theorem case6TopCountPart12 :
    (case6GroupsPart12.filter (fun g => decide (g.s=0 ∧ g.t=0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6ShapePart13 :
    case6GroupsPart13.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by decide +kernel

theorem case6TopCountPart13 :
    (case6GroupsPart13.filter (fun g => decide (g.s=0 ∧ g.t=0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6ShapePart14 :
    case6GroupsPart14.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by decide +kernel

theorem case6TopCountPart14 :
    (case6GroupsPart14.filter (fun g => decide (g.s=0 ∧ g.t=0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6ShapePart15 :
    case6GroupsPart15.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by decide +kernel

theorem case6TopCountPart15 :
    (case6GroupsPart15.filter (fun g => decide (g.s=0 ∧ g.t=0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6ShapePart16 :
    case6GroupsPart16.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by decide +kernel

theorem case6TopCountPart16 :
    (case6GroupsPart16.filter (fun g => decide (g.s=0 ∧ g.t=0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6ShapePart17 :
    case6GroupsPart17.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by decide +kernel

theorem case6TopCountPart17 :
    (case6GroupsPart17.filter (fun g => decide (g.s=0 ∧ g.t=0))).length =
      0 := by decide

end Conjectures.Erdos.P931.FourThree
