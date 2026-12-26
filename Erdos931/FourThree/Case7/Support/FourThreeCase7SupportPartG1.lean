module
public import Erdos931.FourThree.Case7.Support.FourThreeCase7SupportCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7ColumnSupportPart12 :
    (case7GroupsPart12.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

theorem case7ColumnSupportPart13 :
    (case7GroupsPart13.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

theorem case7ColumnSupportPart14 :
    (case7GroupsPart14.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

theorem case7ColumnSupportPart15 :
    (case7GroupsPart15.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

theorem case7ColumnSupportPart16 :
    (case7GroupsPart16.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

theorem case7ColumnSupportPart17 :
    (case7GroupsPart17.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

theorem case7ColumnSupportPart18 :
    (case7GroupsPart18.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

theorem case7ColumnSupportPart19 :
    (case7GroupsPart19.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

theorem case7ColumnSupportPart20 :
    (case7GroupsPart20.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

theorem case7ColumnSupportPart21 :
    (case7GroupsPart21.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

theorem case7ColumnSupportPart22 :
    (case7GroupsPart22.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
