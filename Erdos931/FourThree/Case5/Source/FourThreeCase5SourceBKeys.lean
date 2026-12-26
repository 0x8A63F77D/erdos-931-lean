module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BEntriesJoin
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BKeysGroup0
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BKeysGroup1
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BKeysGroup2
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BKeysGroup3
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BKeysGroup4

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5BKeyDisjoint (i j : ℕ) (hi : i < 13) (hj : j < 13) (hij : i < j) :
    List.Disjoint (case5BKeyBatch i) (case5BKeyBatch j) := by
  have hrow := case5AllBCases (P := fun k => (List.range 13).all (case5BKeyPairOK k) = true)
    case5BKeyCrossRow0 case5BKeyCrossRow1 case5BKeyCrossRow2 case5BKeyCrossRow3 case5BKeyCrossRow4 case5BKeyCrossRow5 case5BKeyCrossRow6 case5BKeyCrossRow7 case5BKeyCrossRow8 case5BKeyCrossRow9 case5BKeyCrossRow10 case5BKeyCrossRow11 case5BKeyCrossRow12 i hi
  have h := List.all_eq_true.mp hrow j (List.mem_range.mpr hj)
  unfold case5BKeyPairOK at h
  rw [ite_eq_left hij] at h
  exact fourThreeSourceDisjointOfAll _ _ h

theorem case5BKeysNodup : (case5BTable.map Prod.fst).Nodup := by
  rw [case5BTableCover, List.map_flatMap]
  change ((List.range 13).flatMap case5BKeyBatch).Nodup
  apply case5AllBFlatMapNodup case5BKeyBatch
  · exact case5AllBCases (P := fun j => (case5BKeyBatch j).Nodup) case5BKeyBatchNodup0 case5BKeyBatchNodup1 case5BKeyBatchNodup2 case5BKeyBatchNodup3 case5BKeyBatchNodup4 case5BKeyBatchNodup5 case5BKeyBatchNodup6 case5BKeyBatchNodup7 case5BKeyBatchNodup8 case5BKeyBatchNodup9 case5BKeyBatchNodup10 case5BKeyBatchNodup11 case5BKeyBatchNodup12
  · exact case5BKeyDisjoint

#print axioms case5BKeyDisjoint
#print axioms case5BKeysNodup

end Conjectures.Erdos.P931.FourThree
