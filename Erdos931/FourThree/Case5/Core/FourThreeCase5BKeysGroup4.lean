module
public import Erdos931.FourThree.Case5.Core.FourThreeCase5BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5BKeyBatchNodup12 : (case5BKeyBatch 12).Nodup := by decide +kernel

theorem case5BKeyCrossRow12 :
    (List.range 13).all (case5BKeyPairOK 12) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
