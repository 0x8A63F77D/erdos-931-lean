module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BGroup0
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BGroup1
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BGroup2
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BGroup3
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BGroup4

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5BTableValid :
    case5BTable.all (fun e => decide (e.2 = case5BSparse e.1)) = true := by
  rw [case5BTableCover, List.all_flatMap]
  apply List.all_eq_true.mpr
  intro i hi
  change (case5BBatch i).all case5BEntryCheck = true
  exact case5AllBCases (P := fun j => (case5BBatch j).all case5BEntryCheck = true)
    case5BBatchValid0 case5BBatchValid1 case5BBatchValid2 case5BBatchValid3 case5BBatchValid4 case5BBatchValid5 case5BBatchValid6 case5BBatchValid7 case5BBatchValid8 case5BBatchValid9 case5BBatchValid10 case5BBatchValid11 case5BBatchValid12 i (List.mem_range.mp hi)

#print axioms case5BTableValid

end Conjectures.Erdos.P931.FourThree
