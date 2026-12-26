module
public import Erdos931.FourThree.Case5.Support.FourThreeCase5SupportCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5ColumnSupportPart9 :
    (case5GroupsPart9.flatMap (fun g => g.entries)).all
      (fun a => decide (Case5ColumnOK a.1)) = true := by decide +kernel

theorem case5ColumnSupportPart10 :
    (case5GroupsPart10.flatMap (fun g => g.entries)).all
      (fun a => decide (Case5ColumnOK a.1)) = true := by decide +kernel

theorem case5ColumnSupportPart11 :
    (case5GroupsPart11.flatMap (fun g => g.entries)).all
      (fun a => decide (Case5ColumnOK a.1)) = true := by decide +kernel

theorem case5ColumnSupportPart12 :
    (case5GroupsPart12.flatMap (fun g => g.entries)).all
      (fun a => decide (Case5ColumnOK a.1)) = true := by decide +kernel

theorem case5ColumnSupportPart13 :
    (case5GroupsPart13.flatMap (fun g => g.entries)).all
      (fun a => decide (Case5ColumnOK a.1)) = true := by decide +kernel

theorem case5ColumnSupportPart14 :
    (case5GroupsPart14.flatMap (fun g => g.entries)).all
      (fun a => decide (Case5ColumnOK a.1)) = true := by decide +kernel

theorem case5ColumnSupportPart15 :
    (case5GroupsPart15.flatMap (fun g => g.entries)).all
      (fun a => decide (Case5ColumnOK a.1)) = true := by decide +kernel

theorem case5ColumnSupportPart16 :
    (case5GroupsPart16.flatMap (fun g => g.entries)).all
      (fun a => decide (Case5ColumnOK a.1)) = true := by decide +kernel

theorem case5ColumnSupportPart17 :
    (case5GroupsPart17.flatMap (fun g => g.entries)).all
      (fun a => decide (Case5ColumnOK a.1)) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
