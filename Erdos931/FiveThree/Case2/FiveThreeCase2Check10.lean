module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case2.FiveThreeCase2NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case2MRow_580 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 580 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_580_bind : case2MRow_580 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 580 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_580_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 580 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_580_ok : checkLimbsB 32 4294967296 1009 1050 580 0 (spComb 0 case2MRow_580 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_581 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 581 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_581_bind : case2MRow_581 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 581 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_581_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 581 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_581_ok : checkLimbsB 32 4294967296 1009 1050 581 0 (spComb 0 case2MRow_581 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_582 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 582 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_582_bind : case2MRow_582 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 582 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_582_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 582 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_582_ok : checkLimbsB 32 4294967296 1009 1050 582 0 (spComb 0 case2MRow_582 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_583 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 583 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_583_bind : case2MRow_583 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 583 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_583_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 583 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_583_ok : checkLimbsB 32 4294967296 1009 1050 583 0 (spComb 0 case2MRow_583 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_584 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 584 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_584_bind : case2MRow_584 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 584 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_584_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 584 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_584_ok : checkLimbsB 32 4294967296 1009 1050 584 0 (spComb 0 case2MRow_584 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_585 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 585 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_585_bind : case2MRow_585 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 585 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_585_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 585 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_585_ok : checkLimbsB 32 4294967296 1009 1050 585 0 (spComb 0 case2MRow_585 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_586 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 586 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_586_bind : case2MRow_586 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 586 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_586_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 586 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_586_ok : checkLimbsB 32 4294967296 1009 1050 586 0 (spComb 0 case2MRow_586 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_587 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 587 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_587_bind : case2MRow_587 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 587 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_587_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 587 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_587_ok : checkLimbsB 32 4294967296 1009 1050 587 0 (spComb 0 case2MRow_587 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_588 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 588 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_588_bind : case2MRow_588 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 588 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_588_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 588 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_588_ok : checkLimbsB 32 4294967296 1009 1050 588 0 (spComb 0 case2MRow_588 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_589 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 589 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_589_bind : case2MRow_589 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 589 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_589_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 589 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_589_ok : checkLimbsB 32 4294967296 1009 1050 589 0 (spComb 0 case2MRow_589 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_590 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 590 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_590_bind : case2MRow_590 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 590 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_590_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 590 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_590_ok : checkLimbsB 32 4294967296 1009 1050 590 0 (spComb 0 case2MRow_590 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_591 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 591 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_591_bind : case2MRow_591 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 591 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_591_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 591 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_591_ok : checkLimbsB 32 4294967296 1009 1050 591 0 (spComb 0 case2MRow_591 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_592 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 592 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_592_bind : case2MRow_592 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 592 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_592_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 592 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_592_ok : checkLimbsB 32 4294967296 1009 1050 592 0 (spComb 0 case2MRow_592 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_593 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 593 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_593_bind : case2MRow_593 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 593 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_593_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 593 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_593_ok : checkLimbsB 32 4294967296 1009 1050 593 0 (spComb 0 case2MRow_593 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_594 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_594_bind : case2MRow_594 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_594_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 594 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_594_ok : checkLimbsB 32 4294967296 1009 1050 594 0 (spComb 0 case2MRow_594 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_595 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_595_bind : case2MRow_595 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_595_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 595 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_595_ok : checkLimbsB 32 4294967296 1009 1050 595 0 (spComb 0 case2MRow_595 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_596 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_596_bind : case2MRow_596 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_596_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 596 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_596_ok : checkLimbsB 32 4294967296 1009 1050 596 0 (spComb 0 case2MRow_596 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_597 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_597_bind : case2MRow_597 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_597_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 597 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_597_ok : checkLimbsB 32 4294967296 1009 1050 597 0 (spComb 0 case2MRow_597 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_598 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_598_bind : case2MRow_598 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_598_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 598 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_598_ok : checkLimbsB 32 4294967296 1009 1050 598 0 (spComb 0 case2MRow_598 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_599 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_599_bind : case2MRow_599 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_599_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 599 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_599_ok : checkLimbsB 32 4294967296 1009 1050 599 0 (spComb 0 case2MRow_599 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_600 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_600_bind : case2MRow_600 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_600_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 600 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_600_ok : checkLimbsB 32 4294967296 1009 1050 600 0 (spComb 0 case2MRow_600 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_601 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 601 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_601_bind : case2MRow_601 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 601 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_601_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 601 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_601_ok : checkLimbsB 32 4294967296 1009 1050 601 0 (spComb 0 case2MRow_601 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_602 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 602 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_602_bind : case2MRow_602 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 602 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_602_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 602 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_602_ok : checkLimbsB 32 4294967296 1009 1050 602 0 (spComb 0 case2MRow_602 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_603 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 603 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_603_bind : case2MRow_603 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 603 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_603_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 603 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_603_ok : checkLimbsB 32 4294967296 1009 1050 603 0 (spComb 0 case2MRow_603 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_604 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 604 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_604_bind : case2MRow_604 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 604 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_604_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 604 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_604_ok : checkLimbsB 32 4294967296 1009 1050 604 0 (spComb 0 case2MRow_604 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_605 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 605 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_605_bind : case2MRow_605 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 605 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_605_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 605 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_605_ok : checkLimbsB 32 4294967296 1009 1050 605 0 (spComb 0 case2MRow_605 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_606 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 606 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_606_bind : case2MRow_606 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 606 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_606_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 606 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_606_ok : checkLimbsB 32 4294967296 1009 1050 606 0 (spComb 0 case2MRow_606 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_607 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 607 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_607_bind : case2MRow_607 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 607 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_607_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 607 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_607_ok : checkLimbsB 32 4294967296 1009 1050 607 0 (spComb 0 case2MRow_607 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_608 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 608 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_608_bind : case2MRow_608 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 608 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_608_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 608 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_608_ok : checkLimbsB 32 4294967296 1009 1050 608 0 (spComb 0 case2MRow_608 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_609 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 609 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_609_bind : case2MRow_609 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 609 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_609_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 609 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_609_ok : checkLimbsB 32 4294967296 1009 1050 609 0 (spComb 0 case2MRow_609 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_610 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 610 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_610_bind : case2MRow_610 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 610 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_610_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 610 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_610_ok : checkLimbsB 32 4294967296 1009 1050 610 0 (spComb 0 case2MRow_610 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_611 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 611 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_611_bind : case2MRow_611 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 611 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_611_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 611 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_611_ok : checkLimbsB 32 4294967296 1009 1050 611 0 (spComb 0 case2MRow_611 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_612 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 612 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_612_bind : case2MRow_612 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 612 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_612_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 612 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_612_ok : checkLimbsB 32 4294967296 1009 1050 612 0 (spComb 0 case2MRow_612 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_613 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 613 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_613_bind : case2MRow_613 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 613 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_613_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 613 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_613_ok : checkLimbsB 32 4294967296 1009 1050 613 0 (spComb 0 case2MRow_613 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_614 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 614 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_614_bind : case2MRow_614 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 614 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_614_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 614 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_614_ok : checkLimbsB 32 4294967296 1009 1050 614 0 (spComb 0 case2MRow_614 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_615 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 615 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_615_bind : case2MRow_615 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 615 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_615_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 615 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_615_ok : checkLimbsB 32 4294967296 1009 1050 615 0 (spComb 0 case2MRow_615 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_616 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 616 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_616_bind : case2MRow_616 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 616 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_616_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 616 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_616_ok : checkLimbsB 32 4294967296 1009 1050 616 0 (spComb 0 case2MRow_616 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_617 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 617 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_617_bind : case2MRow_617 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 617 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_617_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 617 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_617_ok : checkLimbsB 32 4294967296 1009 1050 617 0 (spComb 0 case2MRow_617 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_618 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 618 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_618_bind : case2MRow_618 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 618 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_618_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 618 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_618_ok : checkLimbsB 32 4294967296 1009 1050 618 0 (spComb 0 case2MRow_618 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_619 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_619_bind : case2MRow_619 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_619_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 619 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_619_ok : checkLimbsB 32 4294967296 1009 1050 619 0 (spComb 0 case2MRow_619 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_620 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_620_bind : case2MRow_620 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_620_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 620 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_620_ok : checkLimbsB 32 4294967296 1009 1050 620 0 (spComb 0 case2MRow_620 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_621 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_621_bind : case2MRow_621 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_621_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 621 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_621_ok : checkLimbsB 32 4294967296 1009 1050 621 0 (spComb 0 case2MRow_621 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_622 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_622_bind : case2MRow_622 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_622_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 622 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_622_ok : checkLimbsB 32 4294967296 1009 1050 622 0 (spComb 0 case2MRow_622 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_623 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_623_bind : case2MRow_623 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_623_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 623 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_623_ok : checkLimbsB 32 4294967296 1009 1050 623 0 (spComb 0 case2MRow_623 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_624 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 624 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_624_bind : case2MRow_624 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 624 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_624_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 624 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_624_ok : checkLimbsB 32 4294967296 1009 1050 624 0 (spComb 0 case2MRow_624 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_625 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 625 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_625_bind : case2MRow_625 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 625 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_625_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 625 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_625_ok : checkLimbsB 32 4294967296 1009 1050 625 0 (spComb 0 case2MRow_625 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_626 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 626 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_626_bind : case2MRow_626 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 626 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_626_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 626 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_626_ok : checkLimbsB 32 4294967296 1009 1050 626 0 (spComb 0 case2MRow_626 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_627 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_627_bind : case2MRow_627 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_627_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 627 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_627_ok : checkLimbsB 32 4294967296 1009 1050 627 0 (spComb 0 case2MRow_627 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_628 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_628_bind : case2MRow_628 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_628_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 628 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_628_ok : checkLimbsB 32 4294967296 1009 1050 628 0 (spComb 0 case2MRow_628 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_629 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_629_bind : case2MRow_629 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_629_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 629 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_629_ok : checkLimbsB 32 4294967296 1009 1050 629 0 (spComb 0 case2MRow_629 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_630 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_630_bind : case2MRow_630 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_630_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 630 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_630_ok : checkLimbsB 32 4294967296 1009 1050 630 0 (spComb 0 case2MRow_630 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_631 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_631_bind : case2MRow_631 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_631_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 631 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_631_ok : checkLimbsB 32 4294967296 1009 1050 631 0 (spComb 0 case2MRow_631 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_632 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_632_bind : case2MRow_632 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_632_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 632 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_632_ok : checkLimbsB 32 4294967296 1009 1050 632 0 (spComb 0 case2MRow_632 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_633 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_633_bind : case2MRow_633 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_633_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 633 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_633_ok : checkLimbsB 32 4294967296 1009 1050 633 0 (spComb 0 case2MRow_633 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_634 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_634_bind : case2MRow_634 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_634_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 634 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_634_ok : checkLimbsB 32 4294967296 1009 1050 634 0 (spComb 0 case2MRow_634 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_635 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_635_bind : case2MRow_635 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_635_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 635 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_635_ok : checkLimbsB 32 4294967296 1009 1050 635 0 (spComb 0 case2MRow_635 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_636 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_636_bind : case2MRow_636 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_636_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 636 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_636_ok : checkLimbsB 32 4294967296 1009 1050 636 0 (spComb 0 case2MRow_636 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_637 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_637_bind : case2MRow_637 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_637_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 637 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_637_ok : checkLimbsB 32 4294967296 1009 1050 637 0 (spComb 0 case2MRow_637 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_638 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_638_bind : case2MRow_638 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_638_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 638 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_638_ok : checkLimbsB 32 4294967296 1009 1050 638 0 (spComb 0 case2MRow_638 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_639 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_639_bind : case2MRow_639 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_639_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 639 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_639_ok : checkLimbsB 32 4294967296 1009 1050 639 0 (spComb 0 case2MRow_639 case2NPacked) = true := case2Product (by decide +kernel)

end Conjectures.Erdos.P931
