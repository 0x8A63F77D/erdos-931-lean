module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6BKeyBatchNodup3 : (case6BKeyBatch 3).Nodup := by decide +kernel

theorem case6BKeyCrossRow3 :
    (List.range 9).all (case6BKeyPairOK 3) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
