module
public import Conjectures.Erdos.P931.FourThreeCase6SupportCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6ColumnSupportPart19 :
    (case6GroupsPart19.flatMap (fun g => g.entries)).all
      (fun a => decide (Case6ColumnOK a.1)) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
