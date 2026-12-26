module
public import Erdos931.FourThree.Case4.Support.FourThreeCase4SupportCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4ColumnSupportPart12 :
    (case4GroupsPart12.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

theorem case4ColumnSupportPart13 :
    (case4GroupsPart13.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

theorem case4ColumnSupportPart14 :
    (case4GroupsPart14.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

theorem case4ColumnSupportPart15 :
    (case4GroupsPart15.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

theorem case4ColumnSupportPart16 :
    (case4GroupsPart16.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

theorem case4ColumnSupportPart17 :
    (case4GroupsPart17.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

theorem case4ColumnSupportPart18 :
    (case4GroupsPart18.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

theorem case4ColumnSupportPart19 :
    (case4GroupsPart19.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

theorem case4ColumnSupportPart20 :
    (case4GroupsPart20.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

theorem case4ColumnSupportPart21 :
    (case4GroupsPart21.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

theorem case4ColumnSupportPart22 :
    (case4GroupsPart22.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
