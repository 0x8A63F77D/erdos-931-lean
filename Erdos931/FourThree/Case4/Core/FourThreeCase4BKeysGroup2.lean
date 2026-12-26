module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4BKeyBatchNodup6 : (case4BKeyBatch 6).Nodup := by decide +kernel

theorem case4BKeyCrossRow6 :
    (List.range 11).all (case4BKeyPairOK 6) = true := by decide +kernel

theorem case4BKeyBatchNodup7 : (case4BKeyBatch 7).Nodup := by decide +kernel

theorem case4BKeyCrossRow7 :
    (List.range 11).all (case4BKeyPairOK 7) = true := by decide +kernel

theorem case4BKeyBatchNodup8 : (case4BKeyBatch 8).Nodup := by decide +kernel

theorem case4BKeyCrossRow8 :
    (List.range 11).all (case4BKeyPairOK 8) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
