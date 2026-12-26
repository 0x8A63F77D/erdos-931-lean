module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6GroupShape0
public import Erdos931.FourThree.Case6.Core.FourThreeCase6GroupShape1
public import Erdos931.FourThree.Case6.Core.FourThreeCase6GroupShape2
public import Erdos931.FourThree.Case6.Core.FourThreeCase6GroupShape3
public import Erdos931.FourThree.Case6.Core.FourThreeCase6GroupShape4
public import Erdos931.FourThree.Case6.Core.FourThreeCase6GroupShape5
public import Erdos931.FourThree.Case6.Core.FourThreeCase6GroupShape6
public import Erdos931.FourThree.Case6.Core.FourThreeCase6GroupShape7
public import Erdos931.FourThree.Case6.Core.FourThreeCase6GroupShape8
public import Erdos931.FourThree.Case6.Core.FourThreeCase6GroupShape9
public import Erdos931.FourThree.Case6.Core.FourThreeCase6GroupShape10
public import Erdos931.FourThree.Case6.Core.FourThreeCase6GroupShape11
public import Erdos931.FourThree.Case6.Core.FourThreeCase6GroupShape12
public import Erdos931.FourThree.Case6.Core.FourThreeCase6GroupShape13
public import Erdos931.FourThree.Case6.Core.FourThreeCase6GroupShape14
public import Erdos931.FourThree.Case6.Core.FourThreeCase6GroupShape15
public import Erdos931.FourThree.Case6.Core.FourThreeCase6GroupShape16
public import Erdos931.FourThree.Case6.Core.FourThreeCase6GroupShape17
public import Erdos931.FourThree.Case6.Core.FourThreeCase6GroupShape18
public import Erdos931.FourThree.Case6.Core.FourThreeCase6GroupShape19

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6GroupsShape :
    case6Groups.all (fun g => g.entries.all (fun e =>
      decide (e.1.s=g.s ∧ e.1.t=g.t ∧ e.1.v≤9))) = true := by
  simp only [case6Groups,List.all_append,case6ShapePart0, case6ShapePart1, case6ShapePart2, case6ShapePart3, case6ShapePart4, case6ShapePart5, case6ShapePart6, case6ShapePart7, case6ShapePart8, case6ShapePart9, case6ShapePart10, case6ShapePart11, case6ShapePart12, case6ShapePart13, case6ShapePart14, case6ShapePart15, case6ShapePart16, case6ShapePart17, case6ShapePart18, case6ShapePart19,Bool.true_and]

theorem case6TopFilterLen :
    (case6Groups.filter (fun g => decide (g.s=0 ∧ g.t=0))).length = 1 := by
  simp only [case6Groups,List.filter_append,List.length_append,case6TopCountPart0, case6TopCountPart1, case6TopCountPart2, case6TopCountPart3, case6TopCountPart4, case6TopCountPart5, case6TopCountPart6, case6TopCountPart7, case6TopCountPart8, case6TopCountPart9, case6TopCountPart10, case6TopCountPart11, case6TopCountPart12, case6TopCountPart13, case6TopCountPart14, case6TopCountPart15, case6TopCountPart16, case6TopCountPart17, case6TopCountPart18, case6TopCountPart19]

#print axioms case6GroupsShape
#print axioms case6TopFilterLen

end Conjectures.Erdos.P931.FourThree
