module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_572 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_572_bind : case4MRow_572 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_572_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 572 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_572_ok : checkLimbsB 32 4294967296 1009 1664 572 0 (spComb 0 case4MRow_572 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_573 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_573_bind : case4MRow_573 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_573_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 573 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_573_ok : checkLimbsB 32 4294967296 1009 1664 573 0 (spComb 0 case4MRow_573 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_574 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 574 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_574_bind : case4MRow_574 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 574 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_574_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 574 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_574_ok : checkLimbsB 32 4294967296 1009 1664 574 0 (spComb 0 case4MRow_574 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_575 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 575 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_575_bind : case4MRow_575 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 575 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_575_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 575 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_575_ok : checkLimbsB 32 4294967296 1009 1664 575 0 (spComb 0 case4MRow_575 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_576 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 576 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_576_bind : case4MRow_576 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 576 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_576_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 576 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_576_ok : checkLimbsB 32 4294967296 1009 1664 576 0 (spComb 0 case4MRow_576 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_577 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 577 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_577_bind : case4MRow_577 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 577 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_577_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 577 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_577_ok : checkLimbsB 32 4294967296 1009 1664 577 0 (spComb 0 case4MRow_577 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_578 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 578 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_578_bind : case4MRow_578 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 578 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_578_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 578 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_578_ok : checkLimbsB 32 4294967296 1009 1664 578 0 (spComb 0 case4MRow_578 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_579 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 579 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_579_bind : case4MRow_579 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 579 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_579_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 579 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_579_ok : checkLimbsB 32 4294967296 1009 1664 579 0 (spComb 0 case4MRow_579 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_580 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 580 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_580_bind : case4MRow_580 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 580 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_580_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 580 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_580_ok : checkLimbsB 32 4294967296 1009 1664 580 0 (spComb 0 case4MRow_580 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_581 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 581 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_581_bind : case4MRow_581 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 581 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_581_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 581 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_581_ok : checkLimbsB 32 4294967296 1009 1664 581 0 (spComb 0 case4MRow_581 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_582 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 582 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_582_bind : case4MRow_582 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 582 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_582_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 582 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_582_ok : checkLimbsB 32 4294967296 1009 1664 582 0 (spComb 0 case4MRow_582 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_583 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 583 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_583_bind : case4MRow_583 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 583 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_583_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 583 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_583_ok : checkLimbsB 32 4294967296 1009 1664 583 0 (spComb 0 case4MRow_583 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_584 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 584 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_584_bind : case4MRow_584 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 584 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_584_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 584 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_584_ok : checkLimbsB 32 4294967296 1009 1664 584 0 (spComb 0 case4MRow_584 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_585 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 585 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_585_bind : case4MRow_585 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 585 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_585_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 585 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_585_ok : checkLimbsB 32 4294967296 1009 1664 585 0 (spComb 0 case4MRow_585 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_586 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 586 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_586_bind : case4MRow_586 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 586 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_586_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 586 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_586_ok : checkLimbsB 32 4294967296 1009 1664 586 0 (spComb 0 case4MRow_586 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_587 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 587 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_587_bind : case4MRow_587 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 587 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_587_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 587 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_587_ok : checkLimbsB 32 4294967296 1009 1664 587 0 (spComb 0 case4MRow_587 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_588 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 588 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_588_bind : case4MRow_588 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 588 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_588_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 588 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_588_ok : checkLimbsB 32 4294967296 1009 1664 588 0 (spComb 0 case4MRow_588 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_589 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 589 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_589_bind : case4MRow_589 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 589 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_589_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 589 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_589_ok : checkLimbsB 32 4294967296 1009 1664 589 0 (spComb 0 case4MRow_589 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_590 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 590 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_590_bind : case4MRow_590 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 590 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_590_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 590 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_590_ok : checkLimbsB 32 4294967296 1009 1664 590 0 (spComb 0 case4MRow_590 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_591 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 591 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_591_bind : case4MRow_591 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 591 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_591_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 591 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_591_ok : checkLimbsB 32 4294967296 1009 1664 591 0 (spComb 0 case4MRow_591 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_592 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 592 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_592_bind : case4MRow_592 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 592 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_592_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 592 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_592_ok : checkLimbsB 32 4294967296 1009 1664 592 0 (spComb 0 case4MRow_592 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_593 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 593 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_593_bind : case4MRow_593 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 593 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_593_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 593 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_593_ok : checkLimbsB 32 4294967296 1009 1664 593 0 (spComb 0 case4MRow_593 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_594 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_594_bind : case4MRow_594 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_594_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 594 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_594_ok : checkLimbsB 32 4294967296 1009 1664 594 0 (spComb 0 case4MRow_594 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_595 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_595_bind : case4MRow_595 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_595_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 595 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_595_ok : checkLimbsB 32 4294967296 1009 1664 595 0 (spComb 0 case4MRow_595 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_596 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_596_bind : case4MRow_596 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_596_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 596 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_596_ok : checkLimbsB 32 4294967296 1009 1664 596 0 (spComb 0 case4MRow_596 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_597 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_597_bind : case4MRow_597 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_597_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 597 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_597_ok : checkLimbsB 32 4294967296 1009 1664 597 0 (spComb 0 case4MRow_597 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_598 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_598_bind : case4MRow_598 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_598_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 598 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_598_ok : checkLimbsB 32 4294967296 1009 1664 598 0 (spComb 0 case4MRow_598 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_599 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_599_bind : case4MRow_599 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_599_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 599 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_599_ok : checkLimbsB 32 4294967296 1009 1664 599 0 (spComb 0 case4MRow_599 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_600 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_600_bind : case4MRow_600 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_600_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 600 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_600_ok : checkLimbsB 32 4294967296 1009 1664 600 0 (spComb 0 case4MRow_600 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_14 : List (List ℕ) := [
  case4MRow_572, case4MRow_573, case4MRow_574, case4MRow_575, case4MRow_576, case4MRow_577, case4MRow_578, case4MRow_579,
  case4MRow_580, case4MRow_581, case4MRow_582, case4MRow_583, case4MRow_584, case4MRow_585, case4MRow_586, case4MRow_587,
  case4MRow_588, case4MRow_589, case4MRow_590, case4MRow_591, case4MRow_592, case4MRow_593, case4MRow_594, case4MRow_595,
  case4MRow_596, case4MRow_597, case4MRow_598, case4MRow_599, case4MRow_600
]
theorem case4MRows_14_len : case4MRows_14.length = 29 := by simp only [case4MRows_14, List.length_cons, List.length_nil]

theorem case4NBound_c14 (i : ℕ) (h1 : 572 ≤ i) (h2 : i < 601) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 586
    (Packed53.rangeSplit 579
      (Packed53.rangeSplit 575
        (Packed53.rangeSplit 573
          (Packed53.rangeOne case4NBound_572_ok)
          (Packed53.rangeSplit 574
            (Packed53.rangeOne case4NBound_573_ok)
            (Packed53.rangeOne case4NBound_574_ok)))
        (Packed53.rangeSplit 577
          (Packed53.rangeSplit 576
            (Packed53.rangeOne case4NBound_575_ok)
            (Packed53.rangeOne case4NBound_576_ok))
          (Packed53.rangeSplit 578
            (Packed53.rangeOne case4NBound_577_ok)
            (Packed53.rangeOne case4NBound_578_ok))))
      (Packed53.rangeSplit 582
        (Packed53.rangeSplit 580
          (Packed53.rangeOne case4NBound_579_ok)
          (Packed53.rangeSplit 581
            (Packed53.rangeOne case4NBound_580_ok)
            (Packed53.rangeOne case4NBound_581_ok)))
        (Packed53.rangeSplit 584
          (Packed53.rangeSplit 583
            (Packed53.rangeOne case4NBound_582_ok)
            (Packed53.rangeOne case4NBound_583_ok))
          (Packed53.rangeSplit 585
            (Packed53.rangeOne case4NBound_584_ok)
            (Packed53.rangeOne case4NBound_585_ok)))))
    (Packed53.rangeSplit 593
      (Packed53.rangeSplit 589
        (Packed53.rangeSplit 587
          (Packed53.rangeOne case4NBound_586_ok)
          (Packed53.rangeSplit 588
            (Packed53.rangeOne case4NBound_587_ok)
            (Packed53.rangeOne case4NBound_588_ok)))
        (Packed53.rangeSplit 591
          (Packed53.rangeSplit 590
            (Packed53.rangeOne case4NBound_589_ok)
            (Packed53.rangeOne case4NBound_590_ok))
          (Packed53.rangeSplit 592
            (Packed53.rangeOne case4NBound_591_ok)
            (Packed53.rangeOne case4NBound_592_ok))))
      (Packed53.rangeSplit 597
        (Packed53.rangeSplit 595
          (Packed53.rangeSplit 594
            (Packed53.rangeOne case4NBound_593_ok)
            (Packed53.rangeOne case4NBound_594_ok))
          (Packed53.rangeSplit 596
            (Packed53.rangeOne case4NBound_595_ok)
            (Packed53.rangeOne case4NBound_596_ok)))
        (Packed53.rangeSplit 599
          (Packed53.rangeSplit 598
            (Packed53.rangeOne case4NBound_597_ok)
            (Packed53.rangeOne case4NBound_598_ok))
          (Packed53.rangeSplit 600
            (Packed53.rangeOne case4NBound_599_ok)
            (Packed53.rangeOne case4NBound_600_ok))))))

theorem case4MRow_bind_c14 (i : ℕ) (h1 : 572 ≤ i) (h2 : i < 601) :
    case4MRows_14.getD (i - 572) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 586
    (Packed53.rangeSplit 579
      (Packed53.rangeSplit 575
        (Packed53.rangeSplit 573
          (Packed53.rangeOne case4MRow_572_bind)
          (Packed53.rangeSplit 574
            (Packed53.rangeOne case4MRow_573_bind)
            (Packed53.rangeOne case4MRow_574_bind)))
        (Packed53.rangeSplit 577
          (Packed53.rangeSplit 576
            (Packed53.rangeOne case4MRow_575_bind)
            (Packed53.rangeOne case4MRow_576_bind))
          (Packed53.rangeSplit 578
            (Packed53.rangeOne case4MRow_577_bind)
            (Packed53.rangeOne case4MRow_578_bind))))
      (Packed53.rangeSplit 582
        (Packed53.rangeSplit 580
          (Packed53.rangeOne case4MRow_579_bind)
          (Packed53.rangeSplit 581
            (Packed53.rangeOne case4MRow_580_bind)
            (Packed53.rangeOne case4MRow_581_bind)))
        (Packed53.rangeSplit 584
          (Packed53.rangeSplit 583
            (Packed53.rangeOne case4MRow_582_bind)
            (Packed53.rangeOne case4MRow_583_bind))
          (Packed53.rangeSplit 585
            (Packed53.rangeOne case4MRow_584_bind)
            (Packed53.rangeOne case4MRow_585_bind)))))
    (Packed53.rangeSplit 593
      (Packed53.rangeSplit 589
        (Packed53.rangeSplit 587
          (Packed53.rangeOne case4MRow_586_bind)
          (Packed53.rangeSplit 588
            (Packed53.rangeOne case4MRow_587_bind)
            (Packed53.rangeOne case4MRow_588_bind)))
        (Packed53.rangeSplit 591
          (Packed53.rangeSplit 590
            (Packed53.rangeOne case4MRow_589_bind)
            (Packed53.rangeOne case4MRow_590_bind))
          (Packed53.rangeSplit 592
            (Packed53.rangeOne case4MRow_591_bind)
            (Packed53.rangeOne case4MRow_592_bind))))
      (Packed53.rangeSplit 597
        (Packed53.rangeSplit 595
          (Packed53.rangeSplit 594
            (Packed53.rangeOne case4MRow_593_bind)
            (Packed53.rangeOne case4MRow_594_bind))
          (Packed53.rangeSplit 596
            (Packed53.rangeOne case4MRow_595_bind)
            (Packed53.rangeOne case4MRow_596_bind)))
        (Packed53.rangeSplit 599
          (Packed53.rangeSplit 598
            (Packed53.rangeOne case4MRow_597_bind)
            (Packed53.rangeOne case4MRow_598_bind))
          (Packed53.rangeSplit 600
            (Packed53.rangeOne case4MRow_599_bind)
            (Packed53.rangeOne case4MRow_600_bind))))))

theorem case4Row_ok_c14 (i : ℕ) (h1 : 572 ≤ i) (h2 : i < 601) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_14.getD (i - 572) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 586
    (Packed53.rangeSplit 579
      (Packed53.rangeSplit 575
        (Packed53.rangeSplit 573
          (Packed53.rangeOne case4Row_572_ok)
          (Packed53.rangeSplit 574
            (Packed53.rangeOne case4Row_573_ok)
            (Packed53.rangeOne case4Row_574_ok)))
        (Packed53.rangeSplit 577
          (Packed53.rangeSplit 576
            (Packed53.rangeOne case4Row_575_ok)
            (Packed53.rangeOne case4Row_576_ok))
          (Packed53.rangeSplit 578
            (Packed53.rangeOne case4Row_577_ok)
            (Packed53.rangeOne case4Row_578_ok))))
      (Packed53.rangeSplit 582
        (Packed53.rangeSplit 580
          (Packed53.rangeOne case4Row_579_ok)
          (Packed53.rangeSplit 581
            (Packed53.rangeOne case4Row_580_ok)
            (Packed53.rangeOne case4Row_581_ok)))
        (Packed53.rangeSplit 584
          (Packed53.rangeSplit 583
            (Packed53.rangeOne case4Row_582_ok)
            (Packed53.rangeOne case4Row_583_ok))
          (Packed53.rangeSplit 585
            (Packed53.rangeOne case4Row_584_ok)
            (Packed53.rangeOne case4Row_585_ok)))))
    (Packed53.rangeSplit 593
      (Packed53.rangeSplit 589
        (Packed53.rangeSplit 587
          (Packed53.rangeOne case4Row_586_ok)
          (Packed53.rangeSplit 588
            (Packed53.rangeOne case4Row_587_ok)
            (Packed53.rangeOne case4Row_588_ok)))
        (Packed53.rangeSplit 591
          (Packed53.rangeSplit 590
            (Packed53.rangeOne case4Row_589_ok)
            (Packed53.rangeOne case4Row_590_ok))
          (Packed53.rangeSplit 592
            (Packed53.rangeOne case4Row_591_ok)
            (Packed53.rangeOne case4Row_592_ok))))
      (Packed53.rangeSplit 597
        (Packed53.rangeSplit 595
          (Packed53.rangeSplit 594
            (Packed53.rangeOne case4Row_593_ok)
            (Packed53.rangeOne case4Row_594_ok))
          (Packed53.rangeSplit 596
            (Packed53.rangeOne case4Row_595_ok)
            (Packed53.rangeOne case4Row_596_ok)))
        (Packed53.rangeSplit 599
          (Packed53.rangeSplit 598
            (Packed53.rangeOne case4Row_597_ok)
            (Packed53.rangeOne case4Row_598_ok))
          (Packed53.rangeSplit 600
            (Packed53.rangeOne case4Row_599_ok)
            (Packed53.rangeOne case4Row_600_ok))))))

end Conjectures.Erdos.P931
