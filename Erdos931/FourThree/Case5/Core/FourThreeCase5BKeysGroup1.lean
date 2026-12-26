module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5BKeyBatchNodup3 : (case5BKeyBatch 3).Nodup := by decide +kernel

theorem case5BKeyCrossRow3 :
    (List.range 13).all (case5BKeyPairOK 3) = true := by decide +kernel

theorem case5BKeyBatchNodup4 : (case5BKeyBatch 4).Nodup := by decide +kernel

theorem case5BKeyCrossRow4 :
    (List.range 13).all (case5BKeyPairOK 4) = true := by decide +kernel

theorem case5BKeyBatchNodup5 : (case5BKeyBatch 5).Nodup := by decide +kernel

theorem case5BKeyCrossRow5 :
    (List.range 13).all (case5BKeyPairOK 5) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
