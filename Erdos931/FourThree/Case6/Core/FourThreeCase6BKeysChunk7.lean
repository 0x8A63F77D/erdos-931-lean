module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6BCheckCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6BKeyBatchNodup7 : (case6BKeyBatch 7).Nodup := by decide +kernel

theorem case6BKeyCrossRow7 :
    (List.range 9).all (case6BKeyPairOK 7) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
