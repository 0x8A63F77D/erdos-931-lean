module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6BKeyBatchNodup1 : (case6BKeyBatch 1).Nodup := by decide +kernel

theorem case6BKeyCrossRow1 :
    (List.range 9).all (case6BKeyPairOK 1) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
