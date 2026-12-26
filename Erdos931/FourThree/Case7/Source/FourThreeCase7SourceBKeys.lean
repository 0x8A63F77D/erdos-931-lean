module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7BEntriesJoin
public import Erdos931.FourThree.Case7.Core.FourThreeCase7BKeysGroup0
public import Erdos931.FourThree.Case7.Core.FourThreeCase7BKeysGroup1
public import Erdos931.FourThree.Case7.Core.FourThreeCase7BKeysGroup2
public import Erdos931.FourThree.Case7.Core.FourThreeCase7BKeysGroup3

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7BKeyDisjoint (i j : ℕ) (hi : i < 12) (hj : j < 12) (hij : i < j) :
    List.Disjoint (case7BKeyBatch i) (case7BKeyBatch j) := by
  have hrow := case7AllBCases (P := fun k => (List.range 12).all (case7BKeyPairOK k) = true)
    case7BKeyCrossRow0 case7BKeyCrossRow1 case7BKeyCrossRow2 case7BKeyCrossRow3 case7BKeyCrossRow4 case7BKeyCrossRow5 case7BKeyCrossRow6 case7BKeyCrossRow7 case7BKeyCrossRow8 case7BKeyCrossRow9 case7BKeyCrossRow10 case7BKeyCrossRow11 i hi
  have h := List.all_eq_true.mp hrow j (List.mem_range.mpr hj)
  unfold case7BKeyPairOK at h
  rw [ite_eq_left hij] at h
  exact fourThreeSourceDisjointOfAll _ _ h

theorem case7BKeysNodup : (case7BTable.map Prod.fst).Nodup := by
  rw [case7BTableCover, List.map_flatMap]
  change ((List.range 12).flatMap case7BKeyBatch).Nodup
  apply case7AllBFlatMapNodup case7BKeyBatch
  · exact case7AllBCases (P := fun j => (case7BKeyBatch j).Nodup) case7BKeyBatchNodup0 case7BKeyBatchNodup1 case7BKeyBatchNodup2 case7BKeyBatchNodup3 case7BKeyBatchNodup4 case7BKeyBatchNodup5 case7BKeyBatchNodup6 case7BKeyBatchNodup7 case7BKeyBatchNodup8 case7BKeyBatchNodup9 case7BKeyBatchNodup10 case7BKeyBatchNodup11
  · exact case7BKeyDisjoint

#print axioms case7BKeyDisjoint
#print axioms case7BKeysNodup

end Conjectures.Erdos.P931.FourThree
