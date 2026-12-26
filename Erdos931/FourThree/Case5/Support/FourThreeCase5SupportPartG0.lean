module
public import Erdos931.FourThree.Case5.Support.FourThreeCase5SupportCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5ColumnSupportPart0 :
    (case5GroupsPart0.flatMap (fun g => g.entries)).all
      (fun a => decide (Case5ColumnOK a.1)) = true := by decide +kernel

theorem case5ColumnSupportPart1 :
    (case5GroupsPart1.flatMap (fun g => g.entries)).all
      (fun a => decide (Case5ColumnOK a.1)) = true := by decide +kernel

theorem case5ColumnSupportPart2 :
    (case5GroupsPart2.flatMap (fun g => g.entries)).all
      (fun a => decide (Case5ColumnOK a.1)) = true := by decide +kernel

theorem case5ColumnSupportPart3 :
    (case5GroupsPart3.flatMap (fun g => g.entries)).all
      (fun a => decide (Case5ColumnOK a.1)) = true := by decide +kernel

theorem case5ColumnSupportPart4 :
    (case5GroupsPart4.flatMap (fun g => g.entries)).all
      (fun a => decide (Case5ColumnOK a.1)) = true := by decide +kernel

theorem case5ColumnSupportPart5 :
    (case5GroupsPart5.flatMap (fun g => g.entries)).all
      (fun a => decide (Case5ColumnOK a.1)) = true := by decide +kernel

theorem case5ColumnSupportPart6 :
    (case5GroupsPart6.flatMap (fun g => g.entries)).all
      (fun a => decide (Case5ColumnOK a.1)) = true := by decide +kernel

theorem case5ColumnSupportPart7 :
    (case5GroupsPart7.flatMap (fun g => g.entries)).all
      (fun a => decide (Case5ColumnOK a.1)) = true := by decide +kernel

theorem case5ColumnSupportPart8 :
    (case5GroupsPart8.flatMap (fun g => g.entries)).all
      (fun a => decide (Case5ColumnOK a.1)) = true := by decide +kernel

end Conjectures.Erdos.P931.FourThree
