module
public import Erdos931.FourThree.Case6.Support.FourThreeCase6SupportCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case6ColumnSupportPart16 :
    (case6GroupsPart16.flatMap (fun g => g.entries)).all
      (fun a => decide (Case6ColumnOK a.1)) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6ColumnSupportPart17 :
    (case6GroupsPart17.flatMap (fun g => g.entries)).all
      (fun a => decide (Case6ColumnOK a.1)) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6ColumnSupportPart18 :
    (case6GroupsPart18.flatMap (fun g => g.entries)).all
      (fun a => decide (Case6ColumnOK a.1)) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree

namespace Conjectures.Erdos.P931.FourThree


theorem case6ColumnSupportPart19 :
    (case6GroupsPart19.flatMap (fun g => g.entries)).all
      (fun a => decide (Case6ColumnOK a.1)) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
