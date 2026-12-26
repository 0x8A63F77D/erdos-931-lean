module
public import Erdos931.FourThree.Case7.Support.FourThreeCase7SupportCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7ColumnSupportPart0 :
    (case7GroupsPart0.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

theorem case7ColumnSupportPart1 :
    (case7GroupsPart1.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

theorem case7ColumnSupportPart2 :
    (case7GroupsPart2.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

theorem case7ColumnSupportPart3 :
    (case7GroupsPart3.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

theorem case7ColumnSupportPart4 :
    (case7GroupsPart4.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

theorem case7ColumnSupportPart5 :
    (case7GroupsPart5.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

theorem case7ColumnSupportPart6 :
    (case7GroupsPart6.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

theorem case7ColumnSupportPart7 :
    (case7GroupsPart7.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

theorem case7ColumnSupportPart8 :
    (case7GroupsPart8.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

theorem case7ColumnSupportPart9 :
    (case7GroupsPart9.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

theorem case7ColumnSupportPart10 :
    (case7GroupsPart10.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

theorem case7ColumnSupportPart11 :
    (case7GroupsPart11.flatMap (fun g => g.entries)).all
      (fun a => decide (Case7ColumnOK a.1)) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
