module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4BKeyBatchNodup0 : (case4BKeyBatch 0).Nodup := by decide +kernel

theorem case4BKeyCrossRow0 :
    (List.range 11).all (case4BKeyPairOK 0) = true := by decide +kernel

theorem case4BKeyBatchNodup1 : (case4BKeyBatch 1).Nodup := by decide +kernel

theorem case4BKeyCrossRow1 :
    (List.range 11).all (case4BKeyPairOK 1) = true := by decide +kernel

theorem case4BKeyBatchNodup2 : (case4BKeyBatch 2).Nodup := by decide +kernel

theorem case4BKeyCrossRow2 :
    (List.range 11).all (case4BKeyPairOK 2) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
