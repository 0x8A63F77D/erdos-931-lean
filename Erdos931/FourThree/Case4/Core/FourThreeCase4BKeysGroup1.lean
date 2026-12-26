module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4BKeyBatchNodup3 : (case4BKeyBatch 3).Nodup := by decide +kernel

theorem case4BKeyCrossRow3 :
    (List.range 11).all (case4BKeyPairOK 3) = true := by decide +kernel

theorem case4BKeyBatchNodup4 : (case4BKeyBatch 4).Nodup := by decide +kernel

theorem case4BKeyCrossRow4 :
    (List.range 11).all (case4BKeyPairOK 4) = true := by decide +kernel

theorem case4BKeyBatchNodup5 : (case4BKeyBatch 5).Nodup := by decide +kernel

theorem case4BKeyCrossRow5 :
    (List.range 11).all (case4BKeyPairOK 5) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
