module
public import Erdos931.FourThree.Case4.Core.FourThreeCase4BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4BKeyBatchNodup9 : (case4BKeyBatch 9).Nodup := by decide +kernel

theorem case4BKeyCrossRow9 :
    (List.range 11).all (case4BKeyPairOK 9) = true := by decide +kernel

theorem case4BKeyBatchNodup10 : (case4BKeyBatch 10).Nodup := by decide +kernel

theorem case4BKeyCrossRow10 :
    (List.range 11).all (case4BKeyPairOK 10) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
