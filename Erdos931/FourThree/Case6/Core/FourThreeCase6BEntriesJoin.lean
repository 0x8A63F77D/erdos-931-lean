module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BChunk0
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BChunk1
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BChunk2
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BChunk3
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BChunk4
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BChunk5
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BChunk6
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BChunk7
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BChunk8

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6BTableValid :
    case6BTable.all (fun e => decide (e.2 = case6BSparse e.1)) = true := by
  rw [case6BTableCover,List.all_flatMap]
  apply List.all_eq_true.mpr
  intro i hi
  change (case6BBatch i).all case6BEntryCheck = true
  exact fourThreeNineCases (P:=fun j => (case6BBatch j).all case6BEntryCheck=true)
    case6BBatchValid0 case6BBatchValid1 case6BBatchValid2 case6BBatchValid3 case6BBatchValid4 case6BBatchValid5 case6BBatchValid6 case6BBatchValid7 case6BBatchValid8 i (List.mem_range.mp hi)

#print axioms case6BTableValid

end Conjectures.Erdos.P931.FourThree
