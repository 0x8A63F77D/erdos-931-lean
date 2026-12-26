module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BEntriesJoin
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BKeysChunk0
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BKeysChunk1
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BKeysChunk2
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BKeysChunk3
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BKeysChunk4
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BKeysChunk5
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BKeysChunk6
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BKeysChunk7
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BKeysChunk8

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6BKeyDisjoint (i j : ℕ) (hi : i < 9) (hj : j < 9) (hij : i < j) :
    List.Disjoint (case6BKeyBatch i) (case6BKeyBatch j) := by
  have hrow := fourThreeNineCases (P := fun k => (List.range 9).all (case6BKeyPairOK k) = true)
    case6BKeyCrossRow0 case6BKeyCrossRow1 case6BKeyCrossRow2 case6BKeyCrossRow3 case6BKeyCrossRow4 case6BKeyCrossRow5 case6BKeyCrossRow6 case6BKeyCrossRow7 case6BKeyCrossRow8 i hi
  have h := List.all_eq_true.mp hrow j (List.mem_range.mpr hj)
  unfold case6BKeyPairOK at h
  rw [ite_eq_left hij] at h
  exact fourThreeSourceDisjointOfAll _ _ h

theorem case6BKeysNodup : (case6BTable.map Prod.fst).Nodup := by
  rw [case6BTableCover, List.map_flatMap]
  change ((List.range 9).flatMap case6BKeyBatch).Nodup
  apply fourThreeNineFlatMapNodup case6BKeyBatch
  · exact fourThreeNineCases (P := fun j => (case6BKeyBatch j).Nodup) case6BKeyBatchNodup0 case6BKeyBatchNodup1 case6BKeyBatchNodup2 case6BKeyBatchNodup3 case6BKeyBatchNodup4 case6BKeyBatchNodup5 case6BKeyBatchNodup6 case6BKeyBatchNodup7 case6BKeyBatchNodup8
  · exact case6BKeyDisjoint

#print axioms case6BKeysNodup

end Conjectures.Erdos.P931.FourThree
