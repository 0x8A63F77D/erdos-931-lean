module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5BKeyBatchNodup0 : (case5BKeyBatch 0).Nodup := by decide +kernel

theorem case5BKeyCrossRow0 :
    (List.range 13).all (case5BKeyPairOK 0) = true := by decide +kernel

theorem case5BKeyBatchNodup1 : (case5BKeyBatch 1).Nodup := by decide +kernel

theorem case5BKeyCrossRow1 :
    (List.range 13).all (case5BKeyPairOK 1) = true := by decide +kernel

theorem case5BKeyBatchNodup2 : (case5BKeyBatch 2).Nodup := by decide +kernel

theorem case5BKeyCrossRow2 :
    (List.range 13).all (case5BKeyPairOK 2) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
