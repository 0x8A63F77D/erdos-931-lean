module
public import Erdos931.FourThree.Case7.Core.FourThreeCase7BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7BKeyBatchNodup6 : (case7BKeyBatch 6).Nodup := by decide +kernel

theorem case7BKeyCrossRow6 :
    (List.range 12).all (case7BKeyPairOK 6) = true := by decide +kernel

theorem case7BKeyBatchNodup7 : (case7BKeyBatch 7).Nodup := by decide +kernel

theorem case7BKeyCrossRow7 :
    (List.range 12).all (case7BKeyPairOK 7) = true := by decide +kernel

theorem case7BKeyBatchNodup8 : (case7BKeyBatch 8).Nodup := by decide +kernel

theorem case7BKeyCrossRow8 :
    (List.range 12).all (case7BKeyPairOK 8) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
