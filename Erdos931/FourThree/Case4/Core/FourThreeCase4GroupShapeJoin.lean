module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4GroupShapeG0
public import Erdos931.FourThree.Case4.Core.FourThreeCase4GroupShapeG1

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4GroupsShape :
    case4Groups.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by
  simp only [case4Groups, List.all_append, case4ShapePart0, case4ShapePart1, case4ShapePart2, case4ShapePart3, case4ShapePart4, case4ShapePart5, case4ShapePart6, case4ShapePart7, case4ShapePart8, case4ShapePart9, case4ShapePart10, case4ShapePart11, case4ShapePart12, case4ShapePart13, case4ShapePart14, case4ShapePart15, case4ShapePart16, case4ShapePart17, case4ShapePart18, case4ShapePart19, case4ShapePart20, case4ShapePart21, case4ShapePart22, Bool.true_and]

theorem case4TopFilterLen :
    (case4Groups.filter (fun g => decide (g.s = 7 ∧ g.t = 0))).length = 1 := by
  simp only [case4Groups, List.filter_append, List.length_append, case4TopCountPart0, case4TopCountPart1, case4TopCountPart2, case4TopCountPart3, case4TopCountPart4, case4TopCountPart5, case4TopCountPart6, case4TopCountPart7, case4TopCountPart8, case4TopCountPart9, case4TopCountPart10, case4TopCountPart11, case4TopCountPart12, case4TopCountPart13, case4TopCountPart14, case4TopCountPart15, case4TopCountPart16, case4TopCountPart17, case4TopCountPart18, case4TopCountPart19, case4TopCountPart20, case4TopCountPart21, case4TopCountPart22]

#print axioms case4GroupsShape
#print axioms case4TopFilterLen

end Conjectures.Erdos.P931.FourThree
