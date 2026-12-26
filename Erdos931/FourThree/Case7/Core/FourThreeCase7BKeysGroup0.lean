module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7BKeyBatchNodup0 : (case7BKeyBatch 0).Nodup := by decide +kernel

theorem case7BKeyCrossRow0 :
    (List.range 12).all (case7BKeyPairOK 0) = true := by decide +kernel

theorem case7BKeyBatchNodup1 : (case7BKeyBatch 1).Nodup := by decide +kernel

theorem case7BKeyCrossRow1 :
    (List.range 12).all (case7BKeyPairOK 1) = true := by decide +kernel

theorem case7BKeyBatchNodup2 : (case7BKeyBatch 2).Nodup := by decide +kernel

theorem case7BKeyCrossRow2 :
    (List.range 12).all (case7BKeyPairOK 2) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
