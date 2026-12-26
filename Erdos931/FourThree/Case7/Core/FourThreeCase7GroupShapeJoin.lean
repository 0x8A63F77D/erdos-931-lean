module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7GroupShapeG0
public import Erdos931.FourThree.Case7.Core.FourThreeCase7GroupShapeG1

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7GroupsShape :
    case7Groups.all (fun g => g.entries.all (fun e =>
      decide (e.1.s = g.s ∧ e.1.t = g.t ∧ e.1.v ≤ 11))) = true := by
  simp only [case7Groups, List.all_append, case7ShapePart0, case7ShapePart1, case7ShapePart2, case7ShapePart3, case7ShapePart4, case7ShapePart5, case7ShapePart6, case7ShapePart7, case7ShapePart8, case7ShapePart9, case7ShapePart10, case7ShapePart11, case7ShapePart12, case7ShapePart13, case7ShapePart14, case7ShapePart15, case7ShapePart16, case7ShapePart17, case7ShapePart18, case7ShapePart19, case7ShapePart20, case7ShapePart21, case7ShapePart22, Bool.true_and]

theorem case7TopFilterLen :
    (case7Groups.filter (fun g => decide (g.s = 6 ∧ g.t = 0))).length = 1 := by
  simp only [case7Groups, List.filter_append, List.length_append, case7TopCountPart0, case7TopCountPart1, case7TopCountPart2, case7TopCountPart3, case7TopCountPart4, case7TopCountPart5, case7TopCountPart6, case7TopCountPart7, case7TopCountPart8, case7TopCountPart9, case7TopCountPart10, case7TopCountPart11, case7TopCountPart12, case7TopCountPart13, case7TopCountPart14, case7TopCountPart15, case7TopCountPart16, case7TopCountPart17, case7TopCountPart18, case7TopCountPart19, case7TopCountPart20, case7TopCountPart21, case7TopCountPart22]

#print axioms case7GroupsShape
#print axioms case7TopFilterLen

end Conjectures.Erdos.P931.FourThree
