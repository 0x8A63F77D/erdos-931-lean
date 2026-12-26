module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4BEntriesJoin
public import Erdos931.FourThree.Case4.Core.FourThreeCase4BKeysGroup0
public import Erdos931.FourThree.Case4.Core.FourThreeCase4BKeysGroup1
public import Erdos931.FourThree.Case4.Core.FourThreeCase4BKeysGroup2
public import Erdos931.FourThree.Case4.Core.FourThreeCase4BKeysGroup3

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4BKeyDisjoint (i j : ℕ) (hi : i < 11) (hj : j < 11) (hij : i < j) :
    List.Disjoint (case4BKeyBatch i) (case4BKeyBatch j) := by
  have hrow := case4AllBCases (P := fun k => (List.range 11).all (case4BKeyPairOK k) = true)
    case4BKeyCrossRow0 case4BKeyCrossRow1 case4BKeyCrossRow2 case4BKeyCrossRow3 case4BKeyCrossRow4 case4BKeyCrossRow5 case4BKeyCrossRow6 case4BKeyCrossRow7 case4BKeyCrossRow8 case4BKeyCrossRow9 case4BKeyCrossRow10 i hi
  have h := List.all_eq_true.mp hrow j (List.mem_range.mpr hj)
  unfold case4BKeyPairOK at h
  rw [ite_eq_left hij] at h
  exact fourThreeSourceDisjointOfAll _ _ h

theorem case4BKeysNodup : (case4BTable.map Prod.fst).Nodup := by
  rw [case4BTableCover, List.map_flatMap]
  change ((List.range 11).flatMap case4BKeyBatch).Nodup
  apply case4AllBFlatMapNodup case4BKeyBatch
  · exact case4AllBCases (P := fun j => (case4BKeyBatch j).Nodup) case4BKeyBatchNodup0 case4BKeyBatchNodup1 case4BKeyBatchNodup2 case4BKeyBatchNodup3 case4BKeyBatchNodup4 case4BKeyBatchNodup5 case4BKeyBatchNodup6 case4BKeyBatchNodup7 case4BKeyBatchNodup8 case4BKeyBatchNodup9 case4BKeyBatchNodup10
  · exact case4BKeyDisjoint

#print axioms case4BKeyDisjoint
#print axioms case4BKeysNodup

end Conjectures.Erdos.P931.FourThree
