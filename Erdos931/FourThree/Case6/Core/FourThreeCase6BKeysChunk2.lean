module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6BKeyBatchNodup2 : (case6BKeyBatch 2).Nodup := by decide +kernel

theorem case6BKeyCrossRow2 :
    (List.range 9).all (case6BKeyPairOK 2) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
