module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4BGroup0
public import Erdos931.FourThree.Case4.Core.FourThreeCase4BGroup1
public import Erdos931.FourThree.Case4.Core.FourThreeCase4BGroup2
public import Erdos931.FourThree.Case4.Core.FourThreeCase4BGroup3

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4BTableValid :
    case4BTable.all (fun e => decide (e.2 = case4BSparse e.1)) = true := by
  rw [case4BTableCover, List.all_flatMap]
  apply List.all_eq_true.mpr
  intro i hi
  change (case4BBatch i).all case4BEntryCheck = true
  exact case4AllBCases (P := fun j => (case4BBatch j).all case4BEntryCheck = true)
    case4BBatchValid0 case4BBatchValid1 case4BBatchValid2 case4BBatchValid3 case4BBatchValid4 case4BBatchValid5 case4BBatchValid6 case4BBatchValid7 case4BBatchValid8 case4BBatchValid9 case4BBatchValid10 i (List.mem_range.mp hi)

#print axioms case4BTableValid

end Conjectures.Erdos.P931.FourThree
