module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case8.FiveThreeCase8NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case8MRow_580 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 580 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_580_bind : case8MRow_580 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 580 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_580_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 580 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_580_ok : checkLimbsB 32 4294967296 1009 1286 580 0 (spComb 0 case8MRow_580 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_581 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 581 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_581_bind : case8MRow_581 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 581 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_581_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 581 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_581_ok : checkLimbsB 32 4294967296 1009 1286 581 0 (spComb 0 case8MRow_581 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_582 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 582 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_582_bind : case8MRow_582 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 582 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_582_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 582 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_582_ok : checkLimbsB 32 4294967296 1009 1286 582 0 (spComb 0 case8MRow_582 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_583 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 583 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_583_bind : case8MRow_583 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 583 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_583_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 583 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_583_ok : checkLimbsB 32 4294967296 1009 1286 583 0 (spComb 0 case8MRow_583 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_584 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 584 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_584_bind : case8MRow_584 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 584 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_584_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 584 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_584_ok : checkLimbsB 32 4294967296 1009 1286 584 0 (spComb 0 case8MRow_584 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_585 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 585 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_585_bind : case8MRow_585 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 585 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_585_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 585 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_585_ok : checkLimbsB 32 4294967296 1009 1286 585 0 (spComb 0 case8MRow_585 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_586 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 586 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_586_bind : case8MRow_586 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 586 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_586_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 586 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_586_ok : checkLimbsB 32 4294967296 1009 1286 586 0 (spComb 0 case8MRow_586 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_587 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 587 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_587_bind : case8MRow_587 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 587 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_587_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 587 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_587_ok : checkLimbsB 32 4294967296 1009 1286 587 0 (spComb 0 case8MRow_587 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_588 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 588 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_588_bind : case8MRow_588 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 588 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_588_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 588 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_588_ok : checkLimbsB 32 4294967296 1009 1286 588 0 (spComb 0 case8MRow_588 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_589 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 589 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_589_bind : case8MRow_589 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 589 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_589_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 589 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_589_ok : checkLimbsB 32 4294967296 1009 1286 589 0 (spComb 0 case8MRow_589 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_590 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 590 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_590_bind : case8MRow_590 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 590 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_590_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 590 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_590_ok : checkLimbsB 32 4294967296 1009 1286 590 0 (spComb 0 case8MRow_590 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_591 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 591 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_591_bind : case8MRow_591 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 591 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_591_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 591 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_591_ok : checkLimbsB 32 4294967296 1009 1286 591 0 (spComb 0 case8MRow_591 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_592 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 592 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_592_bind : case8MRow_592 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 592 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_592_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 592 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_592_ok : checkLimbsB 32 4294967296 1009 1286 592 0 (spComb 0 case8MRow_592 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_593 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 593 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_593_bind : case8MRow_593 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 593 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_593_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 593 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_593_ok : checkLimbsB 32 4294967296 1009 1286 593 0 (spComb 0 case8MRow_593 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_594 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_594_bind : case8MRow_594 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_594_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 594 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_594_ok : checkLimbsB 32 4294967296 1009 1286 594 0 (spComb 0 case8MRow_594 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_595 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_595_bind : case8MRow_595 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_595_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 595 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_595_ok : checkLimbsB 32 4294967296 1009 1286 595 0 (spComb 0 case8MRow_595 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_596 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_596_bind : case8MRow_596 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_596_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 596 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_596_ok : checkLimbsB 32 4294967296 1009 1286 596 0 (spComb 0 case8MRow_596 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_597 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_597_bind : case8MRow_597 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_597_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 597 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_597_ok : checkLimbsB 32 4294967296 1009 1286 597 0 (spComb 0 case8MRow_597 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_598 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_598_bind : case8MRow_598 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_598_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 598 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_598_ok : checkLimbsB 32 4294967296 1009 1286 598 0 (spComb 0 case8MRow_598 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_599 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_599_bind : case8MRow_599 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_599_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 599 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_599_ok : checkLimbsB 32 4294967296 1009 1286 599 0 (spComb 0 case8MRow_599 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_600 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_600_bind : case8MRow_600 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_600_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 600 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_600_ok : checkLimbsB 32 4294967296 1009 1286 600 0 (spComb 0 case8MRow_600 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_601 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 601 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_601_bind : case8MRow_601 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 601 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_601_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 601 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_601_ok : checkLimbsB 32 4294967296 1009 1286 601 0 (spComb 0 case8MRow_601 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_602 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 602 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_602_bind : case8MRow_602 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 602 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_602_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 602 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_602_ok : checkLimbsB 32 4294967296 1009 1286 602 0 (spComb 0 case8MRow_602 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_603 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 603 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_603_bind : case8MRow_603 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 603 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_603_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 603 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_603_ok : checkLimbsB 32 4294967296 1009 1286 603 0 (spComb 0 case8MRow_603 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_604 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 604 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_604_bind : case8MRow_604 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 604 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_604_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 604 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_604_ok : checkLimbsB 32 4294967296 1009 1286 604 0 (spComb 0 case8MRow_604 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_605 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 605 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_605_bind : case8MRow_605 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 605 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_605_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 605 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_605_ok : checkLimbsB 32 4294967296 1009 1286 605 0 (spComb 0 case8MRow_605 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_606 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 606 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_606_bind : case8MRow_606 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 606 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_606_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 606 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_606_ok : checkLimbsB 32 4294967296 1009 1286 606 0 (spComb 0 case8MRow_606 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_607 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 607 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_607_bind : case8MRow_607 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 607 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_607_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 607 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_607_ok : checkLimbsB 32 4294967296 1009 1286 607 0 (spComb 0 case8MRow_607 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_608 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 608 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_608_bind : case8MRow_608 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 608 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_608_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 608 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_608_ok : checkLimbsB 32 4294967296 1009 1286 608 0 (spComb 0 case8MRow_608 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_609 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 609 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_609_bind : case8MRow_609 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 609 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_609_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 609 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_609_ok : checkLimbsB 32 4294967296 1009 1286 609 0 (spComb 0 case8MRow_609 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_610 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 610 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_610_bind : case8MRow_610 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 610 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_610_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 610 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_610_ok : checkLimbsB 32 4294967296 1009 1286 610 0 (spComb 0 case8MRow_610 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_611 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 611 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_611_bind : case8MRow_611 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 611 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_611_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 611 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_611_ok : checkLimbsB 32 4294967296 1009 1286 611 0 (spComb 0 case8MRow_611 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_612 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 612 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_612_bind : case8MRow_612 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 612 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_612_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 612 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_612_ok : checkLimbsB 32 4294967296 1009 1286 612 0 (spComb 0 case8MRow_612 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_613 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 613 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_613_bind : case8MRow_613 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 613 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_613_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 613 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_613_ok : checkLimbsB 32 4294967296 1009 1286 613 0 (spComb 0 case8MRow_613 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_614 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 614 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_614_bind : case8MRow_614 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 614 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_614_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 614 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_614_ok : checkLimbsB 32 4294967296 1009 1286 614 0 (spComb 0 case8MRow_614 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_615 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 615 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_615_bind : case8MRow_615 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 615 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_615_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 615 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_615_ok : checkLimbsB 32 4294967296 1009 1286 615 0 (spComb 0 case8MRow_615 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_616 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 616 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_616_bind : case8MRow_616 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 616 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_616_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 616 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_616_ok : checkLimbsB 32 4294967296 1009 1286 616 0 (spComb 0 case8MRow_616 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_617 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 617 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_617_bind : case8MRow_617 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 617 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_617_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 617 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_617_ok : checkLimbsB 32 4294967296 1009 1286 617 0 (spComb 0 case8MRow_617 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_618 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 618 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_618_bind : case8MRow_618 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 618 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_618_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 618 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_618_ok : checkLimbsB 32 4294967296 1009 1286 618 0 (spComb 0 case8MRow_618 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_619 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_619_bind : case8MRow_619 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_619_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 619 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_619_ok : checkLimbsB 32 4294967296 1009 1286 619 0 (spComb 0 case8MRow_619 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_620 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_620_bind : case8MRow_620 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_620_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 620 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_620_ok : checkLimbsB 32 4294967296 1009 1286 620 0 (spComb 0 case8MRow_620 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_621 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_621_bind : case8MRow_621 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_621_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 621 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_621_ok : checkLimbsB 32 4294967296 1009 1286 621 0 (spComb 0 case8MRow_621 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_622 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_622_bind : case8MRow_622 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_622_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 622 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_622_ok : checkLimbsB 32 4294967296 1009 1286 622 0 (spComb 0 case8MRow_622 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_623 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_623_bind : case8MRow_623 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_623_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 623 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_623_ok : checkLimbsB 32 4294967296 1009 1286 623 0 (spComb 0 case8MRow_623 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_624 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 624 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_624_bind : case8MRow_624 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 624 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_624_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 624 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_624_ok : checkLimbsB 32 4294967296 1009 1286 624 0 (spComb 0 case8MRow_624 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_625 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 625 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_625_bind : case8MRow_625 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 625 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_625_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 625 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_625_ok : checkLimbsB 32 4294967296 1009 1286 625 0 (spComb 0 case8MRow_625 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_626 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 626 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_626_bind : case8MRow_626 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 626 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_626_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 626 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_626_ok : checkLimbsB 32 4294967296 1009 1286 626 0 (spComb 0 case8MRow_626 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_627 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_627_bind : case8MRow_627 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_627_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 627 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_627_ok : checkLimbsB 32 4294967296 1009 1286 627 0 (spComb 0 case8MRow_627 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRows_12 : List (List ℕ) := [
  case8MRow_580, case8MRow_581, case8MRow_582, case8MRow_583, case8MRow_584, case8MRow_585, case8MRow_586, case8MRow_587,
  case8MRow_588, case8MRow_589, case8MRow_590, case8MRow_591, case8MRow_592, case8MRow_593, case8MRow_594, case8MRow_595,
  case8MRow_596, case8MRow_597, case8MRow_598, case8MRow_599, case8MRow_600, case8MRow_601, case8MRow_602, case8MRow_603,
  case8MRow_604, case8MRow_605, case8MRow_606, case8MRow_607, case8MRow_608, case8MRow_609, case8MRow_610, case8MRow_611,
  case8MRow_612, case8MRow_613, case8MRow_614, case8MRow_615, case8MRow_616, case8MRow_617, case8MRow_618, case8MRow_619,
  case8MRow_620, case8MRow_621, case8MRow_622, case8MRow_623, case8MRow_624, case8MRow_625, case8MRow_626, case8MRow_627
]
theorem case8MRows_12_len : case8MRows_12.length = 48 := by simp only [case8MRows_12, List.length_cons, List.length_nil]

theorem case8NBound_c12 (i : ℕ) (h1 : 580 ≤ i) (h2 : i < 628) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 604
    (Packed53.rangeSplit 592
      (Packed53.rangeSplit 586
        (Packed53.rangeSplit 583
          (Packed53.rangeSplit 581
            (Packed53.rangeOne case8NBound_580_ok)
            (Packed53.rangeSplit 582
              (Packed53.rangeOne case8NBound_581_ok)
              (Packed53.rangeOne case8NBound_582_ok)))
          (Packed53.rangeSplit 584
            (Packed53.rangeOne case8NBound_583_ok)
            (Packed53.rangeSplit 585
              (Packed53.rangeOne case8NBound_584_ok)
              (Packed53.rangeOne case8NBound_585_ok))))
        (Packed53.rangeSplit 589
          (Packed53.rangeSplit 587
            (Packed53.rangeOne case8NBound_586_ok)
            (Packed53.rangeSplit 588
              (Packed53.rangeOne case8NBound_587_ok)
              (Packed53.rangeOne case8NBound_588_ok)))
          (Packed53.rangeSplit 590
            (Packed53.rangeOne case8NBound_589_ok)
            (Packed53.rangeSplit 591
              (Packed53.rangeOne case8NBound_590_ok)
              (Packed53.rangeOne case8NBound_591_ok)))))
      (Packed53.rangeSplit 598
        (Packed53.rangeSplit 595
          (Packed53.rangeSplit 593
            (Packed53.rangeOne case8NBound_592_ok)
            (Packed53.rangeSplit 594
              (Packed53.rangeOne case8NBound_593_ok)
              (Packed53.rangeOne case8NBound_594_ok)))
          (Packed53.rangeSplit 596
            (Packed53.rangeOne case8NBound_595_ok)
            (Packed53.rangeSplit 597
              (Packed53.rangeOne case8NBound_596_ok)
              (Packed53.rangeOne case8NBound_597_ok))))
        (Packed53.rangeSplit 601
          (Packed53.rangeSplit 599
            (Packed53.rangeOne case8NBound_598_ok)
            (Packed53.rangeSplit 600
              (Packed53.rangeOne case8NBound_599_ok)
              (Packed53.rangeOne case8NBound_600_ok)))
          (Packed53.rangeSplit 602
            (Packed53.rangeOne case8NBound_601_ok)
            (Packed53.rangeSplit 603
              (Packed53.rangeOne case8NBound_602_ok)
              (Packed53.rangeOne case8NBound_603_ok))))))
    (Packed53.rangeSplit 616
      (Packed53.rangeSplit 610
        (Packed53.rangeSplit 607
          (Packed53.rangeSplit 605
            (Packed53.rangeOne case8NBound_604_ok)
            (Packed53.rangeSplit 606
              (Packed53.rangeOne case8NBound_605_ok)
              (Packed53.rangeOne case8NBound_606_ok)))
          (Packed53.rangeSplit 608
            (Packed53.rangeOne case8NBound_607_ok)
            (Packed53.rangeSplit 609
              (Packed53.rangeOne case8NBound_608_ok)
              (Packed53.rangeOne case8NBound_609_ok))))
        (Packed53.rangeSplit 613
          (Packed53.rangeSplit 611
            (Packed53.rangeOne case8NBound_610_ok)
            (Packed53.rangeSplit 612
              (Packed53.rangeOne case8NBound_611_ok)
              (Packed53.rangeOne case8NBound_612_ok)))
          (Packed53.rangeSplit 614
            (Packed53.rangeOne case8NBound_613_ok)
            (Packed53.rangeSplit 615
              (Packed53.rangeOne case8NBound_614_ok)
              (Packed53.rangeOne case8NBound_615_ok)))))
      (Packed53.rangeSplit 622
        (Packed53.rangeSplit 619
          (Packed53.rangeSplit 617
            (Packed53.rangeOne case8NBound_616_ok)
            (Packed53.rangeSplit 618
              (Packed53.rangeOne case8NBound_617_ok)
              (Packed53.rangeOne case8NBound_618_ok)))
          (Packed53.rangeSplit 620
            (Packed53.rangeOne case8NBound_619_ok)
            (Packed53.rangeSplit 621
              (Packed53.rangeOne case8NBound_620_ok)
              (Packed53.rangeOne case8NBound_621_ok))))
        (Packed53.rangeSplit 625
          (Packed53.rangeSplit 623
            (Packed53.rangeOne case8NBound_622_ok)
            (Packed53.rangeSplit 624
              (Packed53.rangeOne case8NBound_623_ok)
              (Packed53.rangeOne case8NBound_624_ok)))
          (Packed53.rangeSplit 626
            (Packed53.rangeOne case8NBound_625_ok)
            (Packed53.rangeSplit 627
              (Packed53.rangeOne case8NBound_626_ok)
              (Packed53.rangeOne case8NBound_627_ok)))))))

theorem case8MRow_bind_c12 (i : ℕ) (h1 : 580 ≤ i) (h2 : i < 628) :
    case8MRows_12.getD (i - 580) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 604
    (Packed53.rangeSplit 592
      (Packed53.rangeSplit 586
        (Packed53.rangeSplit 583
          (Packed53.rangeSplit 581
            (Packed53.rangeOne case8MRow_580_bind)
            (Packed53.rangeSplit 582
              (Packed53.rangeOne case8MRow_581_bind)
              (Packed53.rangeOne case8MRow_582_bind)))
          (Packed53.rangeSplit 584
            (Packed53.rangeOne case8MRow_583_bind)
            (Packed53.rangeSplit 585
              (Packed53.rangeOne case8MRow_584_bind)
              (Packed53.rangeOne case8MRow_585_bind))))
        (Packed53.rangeSplit 589
          (Packed53.rangeSplit 587
            (Packed53.rangeOne case8MRow_586_bind)
            (Packed53.rangeSplit 588
              (Packed53.rangeOne case8MRow_587_bind)
              (Packed53.rangeOne case8MRow_588_bind)))
          (Packed53.rangeSplit 590
            (Packed53.rangeOne case8MRow_589_bind)
            (Packed53.rangeSplit 591
              (Packed53.rangeOne case8MRow_590_bind)
              (Packed53.rangeOne case8MRow_591_bind)))))
      (Packed53.rangeSplit 598
        (Packed53.rangeSplit 595
          (Packed53.rangeSplit 593
            (Packed53.rangeOne case8MRow_592_bind)
            (Packed53.rangeSplit 594
              (Packed53.rangeOne case8MRow_593_bind)
              (Packed53.rangeOne case8MRow_594_bind)))
          (Packed53.rangeSplit 596
            (Packed53.rangeOne case8MRow_595_bind)
            (Packed53.rangeSplit 597
              (Packed53.rangeOne case8MRow_596_bind)
              (Packed53.rangeOne case8MRow_597_bind))))
        (Packed53.rangeSplit 601
          (Packed53.rangeSplit 599
            (Packed53.rangeOne case8MRow_598_bind)
            (Packed53.rangeSplit 600
              (Packed53.rangeOne case8MRow_599_bind)
              (Packed53.rangeOne case8MRow_600_bind)))
          (Packed53.rangeSplit 602
            (Packed53.rangeOne case8MRow_601_bind)
            (Packed53.rangeSplit 603
              (Packed53.rangeOne case8MRow_602_bind)
              (Packed53.rangeOne case8MRow_603_bind))))))
    (Packed53.rangeSplit 616
      (Packed53.rangeSplit 610
        (Packed53.rangeSplit 607
          (Packed53.rangeSplit 605
            (Packed53.rangeOne case8MRow_604_bind)
            (Packed53.rangeSplit 606
              (Packed53.rangeOne case8MRow_605_bind)
              (Packed53.rangeOne case8MRow_606_bind)))
          (Packed53.rangeSplit 608
            (Packed53.rangeOne case8MRow_607_bind)
            (Packed53.rangeSplit 609
              (Packed53.rangeOne case8MRow_608_bind)
              (Packed53.rangeOne case8MRow_609_bind))))
        (Packed53.rangeSplit 613
          (Packed53.rangeSplit 611
            (Packed53.rangeOne case8MRow_610_bind)
            (Packed53.rangeSplit 612
              (Packed53.rangeOne case8MRow_611_bind)
              (Packed53.rangeOne case8MRow_612_bind)))
          (Packed53.rangeSplit 614
            (Packed53.rangeOne case8MRow_613_bind)
            (Packed53.rangeSplit 615
              (Packed53.rangeOne case8MRow_614_bind)
              (Packed53.rangeOne case8MRow_615_bind)))))
      (Packed53.rangeSplit 622
        (Packed53.rangeSplit 619
          (Packed53.rangeSplit 617
            (Packed53.rangeOne case8MRow_616_bind)
            (Packed53.rangeSplit 618
              (Packed53.rangeOne case8MRow_617_bind)
              (Packed53.rangeOne case8MRow_618_bind)))
          (Packed53.rangeSplit 620
            (Packed53.rangeOne case8MRow_619_bind)
            (Packed53.rangeSplit 621
              (Packed53.rangeOne case8MRow_620_bind)
              (Packed53.rangeOne case8MRow_621_bind))))
        (Packed53.rangeSplit 625
          (Packed53.rangeSplit 623
            (Packed53.rangeOne case8MRow_622_bind)
            (Packed53.rangeSplit 624
              (Packed53.rangeOne case8MRow_623_bind)
              (Packed53.rangeOne case8MRow_624_bind)))
          (Packed53.rangeSplit 626
            (Packed53.rangeOne case8MRow_625_bind)
            (Packed53.rangeSplit 627
              (Packed53.rangeOne case8MRow_626_bind)
              (Packed53.rangeOne case8MRow_627_bind)))))))

theorem case8Row_ok_c12 (i : ℕ) (h1 : 580 ≤ i) (h2 : i < 628) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MRows_12.getD (i - 580) []) case8NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 604
    (Packed53.rangeSplit 592
      (Packed53.rangeSplit 586
        (Packed53.rangeSplit 583
          (Packed53.rangeSplit 581
            (Packed53.rangeOne case8Row_580_ok)
            (Packed53.rangeSplit 582
              (Packed53.rangeOne case8Row_581_ok)
              (Packed53.rangeOne case8Row_582_ok)))
          (Packed53.rangeSplit 584
            (Packed53.rangeOne case8Row_583_ok)
            (Packed53.rangeSplit 585
              (Packed53.rangeOne case8Row_584_ok)
              (Packed53.rangeOne case8Row_585_ok))))
        (Packed53.rangeSplit 589
          (Packed53.rangeSplit 587
            (Packed53.rangeOne case8Row_586_ok)
            (Packed53.rangeSplit 588
              (Packed53.rangeOne case8Row_587_ok)
              (Packed53.rangeOne case8Row_588_ok)))
          (Packed53.rangeSplit 590
            (Packed53.rangeOne case8Row_589_ok)
            (Packed53.rangeSplit 591
              (Packed53.rangeOne case8Row_590_ok)
              (Packed53.rangeOne case8Row_591_ok)))))
      (Packed53.rangeSplit 598
        (Packed53.rangeSplit 595
          (Packed53.rangeSplit 593
            (Packed53.rangeOne case8Row_592_ok)
            (Packed53.rangeSplit 594
              (Packed53.rangeOne case8Row_593_ok)
              (Packed53.rangeOne case8Row_594_ok)))
          (Packed53.rangeSplit 596
            (Packed53.rangeOne case8Row_595_ok)
            (Packed53.rangeSplit 597
              (Packed53.rangeOne case8Row_596_ok)
              (Packed53.rangeOne case8Row_597_ok))))
        (Packed53.rangeSplit 601
          (Packed53.rangeSplit 599
            (Packed53.rangeOne case8Row_598_ok)
            (Packed53.rangeSplit 600
              (Packed53.rangeOne case8Row_599_ok)
              (Packed53.rangeOne case8Row_600_ok)))
          (Packed53.rangeSplit 602
            (Packed53.rangeOne case8Row_601_ok)
            (Packed53.rangeSplit 603
              (Packed53.rangeOne case8Row_602_ok)
              (Packed53.rangeOne case8Row_603_ok))))))
    (Packed53.rangeSplit 616
      (Packed53.rangeSplit 610
        (Packed53.rangeSplit 607
          (Packed53.rangeSplit 605
            (Packed53.rangeOne case8Row_604_ok)
            (Packed53.rangeSplit 606
              (Packed53.rangeOne case8Row_605_ok)
              (Packed53.rangeOne case8Row_606_ok)))
          (Packed53.rangeSplit 608
            (Packed53.rangeOne case8Row_607_ok)
            (Packed53.rangeSplit 609
              (Packed53.rangeOne case8Row_608_ok)
              (Packed53.rangeOne case8Row_609_ok))))
        (Packed53.rangeSplit 613
          (Packed53.rangeSplit 611
            (Packed53.rangeOne case8Row_610_ok)
            (Packed53.rangeSplit 612
              (Packed53.rangeOne case8Row_611_ok)
              (Packed53.rangeOne case8Row_612_ok)))
          (Packed53.rangeSplit 614
            (Packed53.rangeOne case8Row_613_ok)
            (Packed53.rangeSplit 615
              (Packed53.rangeOne case8Row_614_ok)
              (Packed53.rangeOne case8Row_615_ok)))))
      (Packed53.rangeSplit 622
        (Packed53.rangeSplit 619
          (Packed53.rangeSplit 617
            (Packed53.rangeOne case8Row_616_ok)
            (Packed53.rangeSplit 618
              (Packed53.rangeOne case8Row_617_ok)
              (Packed53.rangeOne case8Row_618_ok)))
          (Packed53.rangeSplit 620
            (Packed53.rangeOne case8Row_619_ok)
            (Packed53.rangeSplit 621
              (Packed53.rangeOne case8Row_620_ok)
              (Packed53.rangeOne case8Row_621_ok))))
        (Packed53.rangeSplit 625
          (Packed53.rangeSplit 623
            (Packed53.rangeOne case8Row_622_ok)
            (Packed53.rangeSplit 624
              (Packed53.rangeOne case8Row_623_ok)
              (Packed53.rangeOne case8Row_624_ok)))
          (Packed53.rangeSplit 626
            (Packed53.rangeOne case8Row_625_ok)
            (Packed53.rangeSplit 627
              (Packed53.rangeOne case8Row_626_ok)
              (Packed53.rangeOne case8Row_627_ok)))))))

end Conjectures.Erdos.P931
