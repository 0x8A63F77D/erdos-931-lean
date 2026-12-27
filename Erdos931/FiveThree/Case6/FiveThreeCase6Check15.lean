module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_594 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_594_bind : case6MRow_594 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_594_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 594 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_594_ok : checkLimbsB 32 4294967296 1009 1601 594 0 (spComb 0 case6MRow_594 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_595 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_595_bind : case6MRow_595 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_595_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 595 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_595_ok : checkLimbsB 32 4294967296 1009 1601 595 0 (spComb 0 case6MRow_595 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_596 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_596_bind : case6MRow_596 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_596_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 596 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_596_ok : checkLimbsB 32 4294967296 1009 1601 596 0 (spComb 0 case6MRow_596 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_597 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_597_bind : case6MRow_597 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_597_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 597 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_597_ok : checkLimbsB 32 4294967296 1009 1601 597 0 (spComb 0 case6MRow_597 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_598 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_598_bind : case6MRow_598 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_598_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 598 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_598_ok : checkLimbsB 32 4294967296 1009 1601 598 0 (spComb 0 case6MRow_598 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_599 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_599_bind : case6MRow_599 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_599_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 599 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_599_ok : checkLimbsB 32 4294967296 1009 1601 599 0 (spComb 0 case6MRow_599 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_600 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_600_bind : case6MRow_600 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_600_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 600 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_600_ok : checkLimbsB 32 4294967296 1009 1601 600 0 (spComb 0 case6MRow_600 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_601 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 601 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_601_bind : case6MRow_601 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 601 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_601_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 601 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_601_ok : checkLimbsB 32 4294967296 1009 1601 601 0 (spComb 0 case6MRow_601 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_602 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 602 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_602_bind : case6MRow_602 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 602 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_602_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 602 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_602_ok : checkLimbsB 32 4294967296 1009 1601 602 0 (spComb 0 case6MRow_602 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_603 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 603 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_603_bind : case6MRow_603 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 603 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_603_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 603 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_603_ok : checkLimbsB 32 4294967296 1009 1601 603 0 (spComb 0 case6MRow_603 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_604 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 604 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_604_bind : case6MRow_604 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 604 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_604_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 604 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_604_ok : checkLimbsB 32 4294967296 1009 1601 604 0 (spComb 0 case6MRow_604 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_605 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 605 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_605_bind : case6MRow_605 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 605 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_605_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 605 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_605_ok : checkLimbsB 32 4294967296 1009 1601 605 0 (spComb 0 case6MRow_605 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_606 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 606 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_606_bind : case6MRow_606 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 606 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_606_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 606 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_606_ok : checkLimbsB 32 4294967296 1009 1601 606 0 (spComb 0 case6MRow_606 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_607 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 607 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_607_bind : case6MRow_607 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 607 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_607_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 607 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_607_ok : checkLimbsB 32 4294967296 1009 1601 607 0 (spComb 0 case6MRow_607 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_608 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 608 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_608_bind : case6MRow_608 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 608 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_608_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 608 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_608_ok : checkLimbsB 32 4294967296 1009 1601 608 0 (spComb 0 case6MRow_608 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_609 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 609 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_609_bind : case6MRow_609 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 609 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_609_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 609 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_609_ok : checkLimbsB 32 4294967296 1009 1601 609 0 (spComb 0 case6MRow_609 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_610 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 610 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_610_bind : case6MRow_610 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 610 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_610_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 610 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_610_ok : checkLimbsB 32 4294967296 1009 1601 610 0 (spComb 0 case6MRow_610 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_611 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 611 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_611_bind : case6MRow_611 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 611 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_611_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 611 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_611_ok : checkLimbsB 32 4294967296 1009 1601 611 0 (spComb 0 case6MRow_611 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_612 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 612 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_612_bind : case6MRow_612 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 612 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_612_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 612 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_612_ok : checkLimbsB 32 4294967296 1009 1601 612 0 (spComb 0 case6MRow_612 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_613 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 613 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_613_bind : case6MRow_613 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 613 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_613_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 613 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_613_ok : checkLimbsB 32 4294967296 1009 1601 613 0 (spComb 0 case6MRow_613 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_614 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 614 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_614_bind : case6MRow_614 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 614 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_614_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 614 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_614_ok : checkLimbsB 32 4294967296 1009 1601 614 0 (spComb 0 case6MRow_614 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_615 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 615 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_615_bind : case6MRow_615 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 615 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_615_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 615 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_615_ok : checkLimbsB 32 4294967296 1009 1601 615 0 (spComb 0 case6MRow_615 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_616 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 616 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_616_bind : case6MRow_616 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 616 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_616_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 616 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_616_ok : checkLimbsB 32 4294967296 1009 1601 616 0 (spComb 0 case6MRow_616 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_617 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 617 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_617_bind : case6MRow_617 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 617 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_617_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 617 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_617_ok : checkLimbsB 32 4294967296 1009 1601 617 0 (spComb 0 case6MRow_617 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_618 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 618 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_618_bind : case6MRow_618 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 618 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_618_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 618 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_618_ok : checkLimbsB 32 4294967296 1009 1601 618 0 (spComb 0 case6MRow_618 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_619 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_619_bind : case6MRow_619 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_619_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 619 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_619_ok : checkLimbsB 32 4294967296 1009 1601 619 0 (spComb 0 case6MRow_619 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_620 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_620_bind : case6MRow_620 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_620_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 620 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_620_ok : checkLimbsB 32 4294967296 1009 1601 620 0 (spComb 0 case6MRow_620 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_621 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_621_bind : case6MRow_621 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_621_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 621 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_621_ok : checkLimbsB 32 4294967296 1009 1601 621 0 (spComb 0 case6MRow_621 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_622 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_622_bind : case6MRow_622 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_622_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 622 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_622_ok : checkLimbsB 32 4294967296 1009 1601 622 0 (spComb 0 case6MRow_622 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_623 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_623_bind : case6MRow_623 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_623_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 623 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_623_ok : checkLimbsB 32 4294967296 1009 1601 623 0 (spComb 0 case6MRow_623 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_624 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 624 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_624_bind : case6MRow_624 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 624 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_624_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 624 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_624_ok : checkLimbsB 32 4294967296 1009 1601 624 0 (spComb 0 case6MRow_624 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_625 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 625 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_625_bind : case6MRow_625 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 625 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_625_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 625 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_625_ok : checkLimbsB 32 4294967296 1009 1601 625 0 (spComb 0 case6MRow_625 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_626 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 626 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_626_bind : case6MRow_626 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 626 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_626_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 626 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_626_ok : checkLimbsB 32 4294967296 1009 1601 626 0 (spComb 0 case6MRow_626 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_627 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_627_bind : case6MRow_627 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_627_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 627 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_627_ok : checkLimbsB 32 4294967296 1009 1601 627 0 (spComb 0 case6MRow_627 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_15 : List (List ℕ) := [
  case6MRow_594, case6MRow_595, case6MRow_596, case6MRow_597, case6MRow_598, case6MRow_599, case6MRow_600, case6MRow_601,
  case6MRow_602, case6MRow_603, case6MRow_604, case6MRow_605, case6MRow_606, case6MRow_607, case6MRow_608, case6MRow_609,
  case6MRow_610, case6MRow_611, case6MRow_612, case6MRow_613, case6MRow_614, case6MRow_615, case6MRow_616, case6MRow_617,
  case6MRow_618, case6MRow_619, case6MRow_620, case6MRow_621, case6MRow_622, case6MRow_623, case6MRow_624, case6MRow_625,
  case6MRow_626, case6MRow_627
]
theorem case6MRows_15_len : case6MRows_15.length = 34 := by simp only [case6MRows_15, List.length_cons, List.length_nil]

theorem case6NBound_c15 (i : ℕ) (h1 : 594 ≤ i) (h2 : i < 628) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 611
    (Packed53.rangeSplit 602
      (Packed53.rangeSplit 598
        (Packed53.rangeSplit 596
          (Packed53.rangeSplit 595
            (Packed53.rangeOne case6NBound_594_ok)
            (Packed53.rangeOne case6NBound_595_ok))
          (Packed53.rangeSplit 597
            (Packed53.rangeOne case6NBound_596_ok)
            (Packed53.rangeOne case6NBound_597_ok)))
        (Packed53.rangeSplit 600
          (Packed53.rangeSplit 599
            (Packed53.rangeOne case6NBound_598_ok)
            (Packed53.rangeOne case6NBound_599_ok))
          (Packed53.rangeSplit 601
            (Packed53.rangeOne case6NBound_600_ok)
            (Packed53.rangeOne case6NBound_601_ok))))
      (Packed53.rangeSplit 606
        (Packed53.rangeSplit 604
          (Packed53.rangeSplit 603
            (Packed53.rangeOne case6NBound_602_ok)
            (Packed53.rangeOne case6NBound_603_ok))
          (Packed53.rangeSplit 605
            (Packed53.rangeOne case6NBound_604_ok)
            (Packed53.rangeOne case6NBound_605_ok)))
        (Packed53.rangeSplit 608
          (Packed53.rangeSplit 607
            (Packed53.rangeOne case6NBound_606_ok)
            (Packed53.rangeOne case6NBound_607_ok))
          (Packed53.rangeSplit 609
            (Packed53.rangeOne case6NBound_608_ok)
            (Packed53.rangeSplit 610
              (Packed53.rangeOne case6NBound_609_ok)
              (Packed53.rangeOne case6NBound_610_ok))))))
    (Packed53.rangeSplit 619
      (Packed53.rangeSplit 615
        (Packed53.rangeSplit 613
          (Packed53.rangeSplit 612
            (Packed53.rangeOne case6NBound_611_ok)
            (Packed53.rangeOne case6NBound_612_ok))
          (Packed53.rangeSplit 614
            (Packed53.rangeOne case6NBound_613_ok)
            (Packed53.rangeOne case6NBound_614_ok)))
        (Packed53.rangeSplit 617
          (Packed53.rangeSplit 616
            (Packed53.rangeOne case6NBound_615_ok)
            (Packed53.rangeOne case6NBound_616_ok))
          (Packed53.rangeSplit 618
            (Packed53.rangeOne case6NBound_617_ok)
            (Packed53.rangeOne case6NBound_618_ok))))
      (Packed53.rangeSplit 623
        (Packed53.rangeSplit 621
          (Packed53.rangeSplit 620
            (Packed53.rangeOne case6NBound_619_ok)
            (Packed53.rangeOne case6NBound_620_ok))
          (Packed53.rangeSplit 622
            (Packed53.rangeOne case6NBound_621_ok)
            (Packed53.rangeOne case6NBound_622_ok)))
        (Packed53.rangeSplit 625
          (Packed53.rangeSplit 624
            (Packed53.rangeOne case6NBound_623_ok)
            (Packed53.rangeOne case6NBound_624_ok))
          (Packed53.rangeSplit 626
            (Packed53.rangeOne case6NBound_625_ok)
            (Packed53.rangeSplit 627
              (Packed53.rangeOne case6NBound_626_ok)
              (Packed53.rangeOne case6NBound_627_ok)))))))

theorem case6MRow_bind_c15 (i : ℕ) (h1 : 594 ≤ i) (h2 : i < 628) :
    case6MRows_15.getD (i - 594) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 611
    (Packed53.rangeSplit 602
      (Packed53.rangeSplit 598
        (Packed53.rangeSplit 596
          (Packed53.rangeSplit 595
            (Packed53.rangeOne case6MRow_594_bind)
            (Packed53.rangeOne case6MRow_595_bind))
          (Packed53.rangeSplit 597
            (Packed53.rangeOne case6MRow_596_bind)
            (Packed53.rangeOne case6MRow_597_bind)))
        (Packed53.rangeSplit 600
          (Packed53.rangeSplit 599
            (Packed53.rangeOne case6MRow_598_bind)
            (Packed53.rangeOne case6MRow_599_bind))
          (Packed53.rangeSplit 601
            (Packed53.rangeOne case6MRow_600_bind)
            (Packed53.rangeOne case6MRow_601_bind))))
      (Packed53.rangeSplit 606
        (Packed53.rangeSplit 604
          (Packed53.rangeSplit 603
            (Packed53.rangeOne case6MRow_602_bind)
            (Packed53.rangeOne case6MRow_603_bind))
          (Packed53.rangeSplit 605
            (Packed53.rangeOne case6MRow_604_bind)
            (Packed53.rangeOne case6MRow_605_bind)))
        (Packed53.rangeSplit 608
          (Packed53.rangeSplit 607
            (Packed53.rangeOne case6MRow_606_bind)
            (Packed53.rangeOne case6MRow_607_bind))
          (Packed53.rangeSplit 609
            (Packed53.rangeOne case6MRow_608_bind)
            (Packed53.rangeSplit 610
              (Packed53.rangeOne case6MRow_609_bind)
              (Packed53.rangeOne case6MRow_610_bind))))))
    (Packed53.rangeSplit 619
      (Packed53.rangeSplit 615
        (Packed53.rangeSplit 613
          (Packed53.rangeSplit 612
            (Packed53.rangeOne case6MRow_611_bind)
            (Packed53.rangeOne case6MRow_612_bind))
          (Packed53.rangeSplit 614
            (Packed53.rangeOne case6MRow_613_bind)
            (Packed53.rangeOne case6MRow_614_bind)))
        (Packed53.rangeSplit 617
          (Packed53.rangeSplit 616
            (Packed53.rangeOne case6MRow_615_bind)
            (Packed53.rangeOne case6MRow_616_bind))
          (Packed53.rangeSplit 618
            (Packed53.rangeOne case6MRow_617_bind)
            (Packed53.rangeOne case6MRow_618_bind))))
      (Packed53.rangeSplit 623
        (Packed53.rangeSplit 621
          (Packed53.rangeSplit 620
            (Packed53.rangeOne case6MRow_619_bind)
            (Packed53.rangeOne case6MRow_620_bind))
          (Packed53.rangeSplit 622
            (Packed53.rangeOne case6MRow_621_bind)
            (Packed53.rangeOne case6MRow_622_bind)))
        (Packed53.rangeSplit 625
          (Packed53.rangeSplit 624
            (Packed53.rangeOne case6MRow_623_bind)
            (Packed53.rangeOne case6MRow_624_bind))
          (Packed53.rangeSplit 626
            (Packed53.rangeOne case6MRow_625_bind)
            (Packed53.rangeSplit 627
              (Packed53.rangeOne case6MRow_626_bind)
              (Packed53.rangeOne case6MRow_627_bind)))))))

theorem case6Row_ok_c15 (i : ℕ) (h1 : 594 ≤ i) (h2 : i < 628) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_15.getD (i - 594) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 611
    (Packed53.rangeSplit 602
      (Packed53.rangeSplit 598
        (Packed53.rangeSplit 596
          (Packed53.rangeSplit 595
            (Packed53.rangeOne case6Row_594_ok)
            (Packed53.rangeOne case6Row_595_ok))
          (Packed53.rangeSplit 597
            (Packed53.rangeOne case6Row_596_ok)
            (Packed53.rangeOne case6Row_597_ok)))
        (Packed53.rangeSplit 600
          (Packed53.rangeSplit 599
            (Packed53.rangeOne case6Row_598_ok)
            (Packed53.rangeOne case6Row_599_ok))
          (Packed53.rangeSplit 601
            (Packed53.rangeOne case6Row_600_ok)
            (Packed53.rangeOne case6Row_601_ok))))
      (Packed53.rangeSplit 606
        (Packed53.rangeSplit 604
          (Packed53.rangeSplit 603
            (Packed53.rangeOne case6Row_602_ok)
            (Packed53.rangeOne case6Row_603_ok))
          (Packed53.rangeSplit 605
            (Packed53.rangeOne case6Row_604_ok)
            (Packed53.rangeOne case6Row_605_ok)))
        (Packed53.rangeSplit 608
          (Packed53.rangeSplit 607
            (Packed53.rangeOne case6Row_606_ok)
            (Packed53.rangeOne case6Row_607_ok))
          (Packed53.rangeSplit 609
            (Packed53.rangeOne case6Row_608_ok)
            (Packed53.rangeSplit 610
              (Packed53.rangeOne case6Row_609_ok)
              (Packed53.rangeOne case6Row_610_ok))))))
    (Packed53.rangeSplit 619
      (Packed53.rangeSplit 615
        (Packed53.rangeSplit 613
          (Packed53.rangeSplit 612
            (Packed53.rangeOne case6Row_611_ok)
            (Packed53.rangeOne case6Row_612_ok))
          (Packed53.rangeSplit 614
            (Packed53.rangeOne case6Row_613_ok)
            (Packed53.rangeOne case6Row_614_ok)))
        (Packed53.rangeSplit 617
          (Packed53.rangeSplit 616
            (Packed53.rangeOne case6Row_615_ok)
            (Packed53.rangeOne case6Row_616_ok))
          (Packed53.rangeSplit 618
            (Packed53.rangeOne case6Row_617_ok)
            (Packed53.rangeOne case6Row_618_ok))))
      (Packed53.rangeSplit 623
        (Packed53.rangeSplit 621
          (Packed53.rangeSplit 620
            (Packed53.rangeOne case6Row_619_ok)
            (Packed53.rangeOne case6Row_620_ok))
          (Packed53.rangeSplit 622
            (Packed53.rangeOne case6Row_621_ok)
            (Packed53.rangeOne case6Row_622_ok)))
        (Packed53.rangeSplit 625
          (Packed53.rangeSplit 624
            (Packed53.rangeOne case6Row_623_ok)
            (Packed53.rangeOne case6Row_624_ok))
          (Packed53.rangeSplit 626
            (Packed53.rangeOne case6Row_625_ok)
            (Packed53.rangeSplit 627
              (Packed53.rangeOne case6Row_626_ok)
              (Packed53.rangeOne case6Row_627_ok)))))))

end Conjectures.Erdos.P931
