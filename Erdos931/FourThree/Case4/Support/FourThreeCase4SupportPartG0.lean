module
public import Erdos931.FourThree.Case4.Support.FourThreeCase4SupportCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4ColumnSupportPart0 :
    (case4GroupsPart0.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

theorem case4ColumnSupportPart1 :
    (case4GroupsPart1.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

theorem case4ColumnSupportPart2 :
    (case4GroupsPart2.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

theorem case4ColumnSupportPart3 :
    (case4GroupsPart3.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

theorem case4ColumnSupportPart4 :
    (case4GroupsPart4.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

theorem case4ColumnSupportPart5 :
    (case4GroupsPart5.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

theorem case4ColumnSupportPart6 :
    (case4GroupsPart6.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

theorem case4ColumnSupportPart7 :
    (case4GroupsPart7.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

theorem case4ColumnSupportPart8 :
    (case4GroupsPart8.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

theorem case4ColumnSupportPart9 :
    (case4GroupsPart9.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

theorem case4ColumnSupportPart10 :
    (case4GroupsPart10.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

theorem case4ColumnSupportPart11 :
    (case4GroupsPart11.flatMap (fun g => g.entries)).all
      (fun a => decide (Case4ColumnOK a.1)) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
