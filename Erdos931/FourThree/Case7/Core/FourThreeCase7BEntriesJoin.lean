module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7BGroup0
public import Erdos931.FourThree.Case7.Core.FourThreeCase7BGroup1
public import Erdos931.FourThree.Case7.Core.FourThreeCase7BGroup2
public import Erdos931.FourThree.Case7.Core.FourThreeCase7BGroup3

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7BTableValid :
    case7BTable.all (fun e => decide (e.2 = case7BSparse e.1)) = true := by
  rw [case7BTableCover, List.all_flatMap]
  apply List.all_eq_true.mpr
  intro i hi
  change (case7BBatch i).all case7BEntryCheck = true
  exact case7AllBCases (P := fun j => (case7BBatch j).all case7BEntryCheck = true)
    case7BBatchValid0 case7BBatchValid1 case7BBatchValid2 case7BBatchValid3 case7BBatchValid4 case7BBatchValid5 case7BBatchValid6 case7BBatchValid7 case7BBatchValid8 case7BBatchValid9 case7BBatchValid10 case7BBatchValid11 i (List.mem_range.mp hi)

#print axioms case7BTableValid

end Conjectures.Erdos.P931.FourThree
