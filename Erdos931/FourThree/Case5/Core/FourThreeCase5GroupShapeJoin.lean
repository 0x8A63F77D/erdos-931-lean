module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5GroupShapeG0
public import Erdos931.FourThree.Case5.Core.FourThreeCase5GroupShapeG1

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5GroupsShape :
    case5Groups.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 12))) = true := by
  simp only [case5Groups, List.all_append, case5ShapePart0, case5ShapePart1, case5ShapePart2, case5ShapePart3, case5ShapePart4, case5ShapePart5, case5ShapePart6, case5ShapePart7, case5ShapePart8, case5ShapePart9, case5ShapePart10, case5ShapePart11, case5ShapePart12, case5ShapePart13, case5ShapePart14, case5ShapePart15, case5ShapePart16, case5ShapePart17, Bool.true_and]

theorem case5TopFilterLen :
    (case5Groups.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length = 1 := by
  simp only [case5Groups, List.filter_append, List.length_append, case5TopCountPart0, case5TopCountPart1, case5TopCountPart2, case5TopCountPart3, case5TopCountPart4, case5TopCountPart5, case5TopCountPart6, case5TopCountPart7, case5TopCountPart8, case5TopCountPart9, case5TopCountPart10, case5TopCountPart11, case5TopCountPart12, case5TopCountPart13, case5TopCountPart14, case5TopCountPart15, case5TopCountPart16, case5TopCountPart17]

#print axioms case5GroupsShape
#print axioms case5TopFilterLen

end Conjectures.Erdos.P931.FourThree
