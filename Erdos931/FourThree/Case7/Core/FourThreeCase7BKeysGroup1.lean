module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7BKeyBatchNodup3 : (case7BKeyBatch 3).Nodup := by decide +kernel

theorem case7BKeyCrossRow3 :
    (List.range 12).all (case7BKeyPairOK 3) = true := by decide +kernel

theorem case7BKeyBatchNodup4 : (case7BKeyBatch 4).Nodup := by decide +kernel

theorem case7BKeyCrossRow4 :
    (List.range 12).all (case7BKeyPairOK 4) = true := by decide +kernel

theorem case7BKeyBatchNodup5 : (case7BKeyBatch 5).Nodup := by decide +kernel

theorem case7BKeyCrossRow5 :
    (List.range 12).all (case7BKeyPairOK 5) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
