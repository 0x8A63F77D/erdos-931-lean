module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_573 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_573_bind : case9MRow_573 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_573_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 573 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_573_ok : checkLimbsB 32 4294967296 1009 1919 573 0 (spComb 0 case9MRow_573 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_574 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 574 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_574_bind : case9MRow_574 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 574 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_574_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 574 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_574_ok : checkLimbsB 32 4294967296 1009 1919 574 0 (spComb 0 case9MRow_574 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_575 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 575 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_575_bind : case9MRow_575 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 575 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_575_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 575 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_575_ok : checkLimbsB 32 4294967296 1009 1919 575 0 (spComb 0 case9MRow_575 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_576 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 576 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_576_bind : case9MRow_576 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 576 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_576_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 576 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_576_ok : checkLimbsB 32 4294967296 1009 1919 576 0 (spComb 0 case9MRow_576 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_577 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 577 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_577_bind : case9MRow_577 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 577 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_577_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 577 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_577_ok : checkLimbsB 32 4294967296 1009 1919 577 0 (spComb 0 case9MRow_577 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_578 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 578 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_578_bind : case9MRow_578 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 578 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_578_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 578 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_578_ok : checkLimbsB 32 4294967296 1009 1919 578 0 (spComb 0 case9MRow_578 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_579 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 579 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_579_bind : case9MRow_579 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 579 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_579_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 579 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_579_ok : checkLimbsB 32 4294967296 1009 1919 579 0 (spComb 0 case9MRow_579 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_580 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 580 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_580_bind : case9MRow_580 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 580 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_580_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 580 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_580_ok : checkLimbsB 32 4294967296 1009 1919 580 0 (spComb 0 case9MRow_580 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_581 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 581 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_581_bind : case9MRow_581 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 581 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_581_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 581 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_581_ok : checkLimbsB 32 4294967296 1009 1919 581 0 (spComb 0 case9MRow_581 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_582 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 582 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_582_bind : case9MRow_582 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 582 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_582_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 582 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_582_ok : checkLimbsB 32 4294967296 1009 1919 582 0 (spComb 0 case9MRow_582 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_583 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 583 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_583_bind : case9MRow_583 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 583 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_583_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 583 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_583_ok : checkLimbsB 32 4294967296 1009 1919 583 0 (spComb 0 case9MRow_583 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_584 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 584 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_584_bind : case9MRow_584 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 584 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_584_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 584 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_584_ok : checkLimbsB 32 4294967296 1009 1919 584 0 (spComb 0 case9MRow_584 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_585 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 585 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_585_bind : case9MRow_585 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 585 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_585_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 585 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_585_ok : checkLimbsB 32 4294967296 1009 1919 585 0 (spComb 0 case9MRow_585 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_586 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 586 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_586_bind : case9MRow_586 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 586 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_586_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 586 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_586_ok : checkLimbsB 32 4294967296 1009 1919 586 0 (spComb 0 case9MRow_586 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_587 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 587 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_587_bind : case9MRow_587 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 587 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_587_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 587 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_587_ok : checkLimbsB 32 4294967296 1009 1919 587 0 (spComb 0 case9MRow_587 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_588 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 588 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_588_bind : case9MRow_588 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 588 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_588_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 588 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_588_ok : checkLimbsB 32 4294967296 1009 1919 588 0 (spComb 0 case9MRow_588 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_589 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 589 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_589_bind : case9MRow_589 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 589 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_589_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 589 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_589_ok : checkLimbsB 32 4294967296 1009 1919 589 0 (spComb 0 case9MRow_589 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_590 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 590 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_590_bind : case9MRow_590 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 590 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_590_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 590 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_590_ok : checkLimbsB 32 4294967296 1009 1919 590 0 (spComb 0 case9MRow_590 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_591 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 591 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_591_bind : case9MRow_591 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 591 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_591_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 591 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_591_ok : checkLimbsB 32 4294967296 1009 1919 591 0 (spComb 0 case9MRow_591 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_592 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 592 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_592_bind : case9MRow_592 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 592 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_592_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 592 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_592_ok : checkLimbsB 32 4294967296 1009 1919 592 0 (spComb 0 case9MRow_592 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_593 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 593 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_593_bind : case9MRow_593 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 593 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_593_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 593 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_593_ok : checkLimbsB 32 4294967296 1009 1919 593 0 (spComb 0 case9MRow_593 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_594 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_594_bind : case9MRow_594 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_594_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 594 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_594_ok : checkLimbsB 32 4294967296 1009 1919 594 0 (spComb 0 case9MRow_594 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_595 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_595_bind : case9MRow_595 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_595_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 595 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_595_ok : checkLimbsB 32 4294967296 1009 1919 595 0 (spComb 0 case9MRow_595 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_596 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_596_bind : case9MRow_596 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_596_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 596 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_596_ok : checkLimbsB 32 4294967296 1009 1919 596 0 (spComb 0 case9MRow_596 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_597 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_597_bind : case9MRow_597 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_597_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 597 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_597_ok : checkLimbsB 32 4294967296 1009 1919 597 0 (spComb 0 case9MRow_597 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_598 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_598_bind : case9MRow_598 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_598_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 598 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_598_ok : checkLimbsB 32 4294967296 1009 1919 598 0 (spComb 0 case9MRow_598 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_599 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_599_bind : case9MRow_599 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_599_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 599 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_599_ok : checkLimbsB 32 4294967296 1009 1919 599 0 (spComb 0 case9MRow_599 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_600 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_600_bind : case9MRow_600 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_600_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 600 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_600_ok : checkLimbsB 32 4294967296 1009 1919 600 0 (spComb 0 case9MRow_600 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_601 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 601 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_601_bind : case9MRow_601 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 601 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_601_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 601 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_601_ok : checkLimbsB 32 4294967296 1009 1919 601 0 (spComb 0 case9MRow_601 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_602 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 602 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_602_bind : case9MRow_602 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 602 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_602_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 602 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_602_ok : checkLimbsB 32 4294967296 1009 1919 602 0 (spComb 0 case9MRow_602 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_603 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 603 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_603_bind : case9MRow_603 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 603 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_603_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 603 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_603_ok : checkLimbsB 32 4294967296 1009 1919 603 0 (spComb 0 case9MRow_603 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_604 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 604 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_604_bind : case9MRow_604 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 604 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_604_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 604 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_604_ok : checkLimbsB 32 4294967296 1009 1919 604 0 (spComb 0 case9MRow_604 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_605 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 605 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_605_bind : case9MRow_605 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 605 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_605_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 605 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_605_ok : checkLimbsB 32 4294967296 1009 1919 605 0 (spComb 0 case9MRow_605 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_606 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 606 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_606_bind : case9MRow_606 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 606 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_606_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 606 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_606_ok : checkLimbsB 32 4294967296 1009 1919 606 0 (spComb 0 case9MRow_606 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_607 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 607 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_607_bind : case9MRow_607 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 607 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_607_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 607 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_607_ok : checkLimbsB 32 4294967296 1009 1919 607 0 (spComb 0 case9MRow_607 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_608 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 608 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_608_bind : case9MRow_608 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 608 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_608_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 608 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_608_ok : checkLimbsB 32 4294967296 1009 1919 608 0 (spComb 0 case9MRow_608 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_609 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 609 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_609_bind : case9MRow_609 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 609 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_609_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 609 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_609_ok : checkLimbsB 32 4294967296 1009 1919 609 0 (spComb 0 case9MRow_609 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_610 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 610 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_610_bind : case9MRow_610 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 610 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_610_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 610 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_610_ok : checkLimbsB 32 4294967296 1009 1919 610 0 (spComb 0 case9MRow_610 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_611 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 611 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_611_bind : case9MRow_611 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 611 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_611_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 611 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_611_ok : checkLimbsB 32 4294967296 1009 1919 611 0 (spComb 0 case9MRow_611 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_612 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 612 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_612_bind : case9MRow_612 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 612 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_612_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 612 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_612_ok : checkLimbsB 32 4294967296 1009 1919 612 0 (spComb 0 case9MRow_612 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_613 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 613 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_613_bind : case9MRow_613 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 613 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_613_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 613 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_613_ok : checkLimbsB 32 4294967296 1009 1919 613 0 (spComb 0 case9MRow_613 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_614 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 614 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_614_bind : case9MRow_614 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 614 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_614_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 614 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_614_ok : checkLimbsB 32 4294967296 1009 1919 614 0 (spComb 0 case9MRow_614 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_615 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 615 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_615_bind : case9MRow_615 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 615 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_615_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 615 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_615_ok : checkLimbsB 32 4294967296 1009 1919 615 0 (spComb 0 case9MRow_615 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_616 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 616 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_616_bind : case9MRow_616 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 616 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_616_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 616 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_616_ok : checkLimbsB 32 4294967296 1009 1919 616 0 (spComb 0 case9MRow_616 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_617 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 617 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_617_bind : case9MRow_617 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 617 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_617_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 617 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_617_ok : checkLimbsB 32 4294967296 1009 1919 617 0 (spComb 0 case9MRow_617 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
