module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7BKeyBatchNodup9 : (case7BKeyBatch 9).Nodup := by decide +kernel

theorem case7BKeyCrossRow9 :
    (List.range 12).all (case7BKeyPairOK 9) = true := by decide +kernel

theorem case7BKeyBatchNodup10 : (case7BKeyBatch 10).Nodup := by decide +kernel

theorem case7BKeyCrossRow10 :
    (List.range 12).all (case7BKeyPairOK 10) = true := by decide +kernel

theorem case7BKeyBatchNodup11 : (case7BKeyBatch 11).Nodup := by decide +kernel

theorem case7BKeyCrossRow11 :
    (List.range 12).all (case7BKeyPairOK 11) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
