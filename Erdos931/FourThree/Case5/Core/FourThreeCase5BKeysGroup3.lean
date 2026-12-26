module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5BKeyBatchNodup9 : (case5BKeyBatch 9).Nodup := by decide +kernel

theorem case5BKeyCrossRow9 :
    (List.range 13).all (case5BKeyPairOK 9) = true := by decide +kernel

theorem case5BKeyBatchNodup10 : (case5BKeyBatch 10).Nodup := by decide +kernel

theorem case5BKeyCrossRow10 :
    (List.range 13).all (case5BKeyPairOK 10) = true := by decide +kernel

theorem case5BKeyBatchNodup11 : (case5BKeyBatch 11).Nodup := by decide +kernel

theorem case5BKeyCrossRow11 :
    (List.range 13).all (case5BKeyPairOK 11) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
