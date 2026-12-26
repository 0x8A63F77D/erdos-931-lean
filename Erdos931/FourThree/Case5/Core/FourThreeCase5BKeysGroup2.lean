module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5BKeyBatchNodup6 : (case5BKeyBatch 6).Nodup := by decide +kernel

theorem case5BKeyCrossRow6 :
    (List.range 13).all (case5BKeyPairOK 6) = true := by decide +kernel

theorem case5BKeyBatchNodup7 : (case5BKeyBatch 7).Nodup := by decide +kernel

theorem case5BKeyCrossRow7 :
    (List.range 13).all (case5BKeyPairOK 7) = true := by decide +kernel

theorem case5BKeyBatchNodup8 : (case5BKeyBatch 8).Nodup := by decide +kernel

theorem case5BKeyCrossRow8 :
    (List.range 13).all (case5BKeyPairOK 8) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
