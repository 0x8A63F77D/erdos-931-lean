module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case10.FiveThreeCase10NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case10MRow_540 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_540_bind : case10MRow_540 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_540_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 540 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_540_ok : checkLimbsB 32 4294967296 1009 1017 540 0 (spComb 0 case10MRow_540 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_541 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_541_bind : case10MRow_541 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_541_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 541 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_541_ok : checkLimbsB 32 4294967296 1009 1017 541 0 (spComb 0 case10MRow_541 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_542 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_542_bind : case10MRow_542 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_542_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 542 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_542_ok : checkLimbsB 32 4294967296 1009 1017 542 0 (spComb 0 case10MRow_542 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_543 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_543_bind : case10MRow_543 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_543_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 543 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_543_ok : checkLimbsB 32 4294967296 1009 1017 543 0 (spComb 0 case10MRow_543 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_544 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_544_bind : case10MRow_544 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_544_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 544 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_544_ok : checkLimbsB 32 4294967296 1009 1017 544 0 (spComb 0 case10MRow_544 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_545 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_545_bind : case10MRow_545 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_545_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 545 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_545_ok : checkLimbsB 32 4294967296 1009 1017 545 0 (spComb 0 case10MRow_545 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_546 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_546_bind : case10MRow_546 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_546_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 546 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_546_ok : checkLimbsB 32 4294967296 1009 1017 546 0 (spComb 0 case10MRow_546 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_547 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_547_bind : case10MRow_547 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_547_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 547 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_547_ok : checkLimbsB 32 4294967296 1009 1017 547 0 (spComb 0 case10MRow_547 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_548 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_548_bind : case10MRow_548 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_548_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 548 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_548_ok : checkLimbsB 32 4294967296 1009 1017 548 0 (spComb 0 case10MRow_548 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_549 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_549_bind : case10MRow_549 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_549_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 549 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_549_ok : checkLimbsB 32 4294967296 1009 1017 549 0 (spComb 0 case10MRow_549 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_550 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_550_bind : case10MRow_550 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_550_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 550 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_550_ok : checkLimbsB 32 4294967296 1009 1017 550 0 (spComb 0 case10MRow_550 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_551 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 551 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_551_bind : case10MRow_551 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 551 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_551_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 551 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_551_ok : checkLimbsB 32 4294967296 1009 1017 551 0 (spComb 0 case10MRow_551 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_552 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 552 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_552_bind : case10MRow_552 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 552 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_552_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 552 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_552_ok : checkLimbsB 32 4294967296 1009 1017 552 0 (spComb 0 case10MRow_552 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_553 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 553 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_553_bind : case10MRow_553 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 553 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_553_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 553 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_553_ok : checkLimbsB 32 4294967296 1009 1017 553 0 (spComb 0 case10MRow_553 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_554 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 554 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_554_bind : case10MRow_554 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 554 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_554_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 554 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_554_ok : checkLimbsB 32 4294967296 1009 1017 554 0 (spComb 0 case10MRow_554 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_555 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 555 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_555_bind : case10MRow_555 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 555 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_555_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 555 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_555_ok : checkLimbsB 32 4294967296 1009 1017 555 0 (spComb 0 case10MRow_555 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_556 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 556 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_556_bind : case10MRow_556 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 556 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_556_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 556 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_556_ok : checkLimbsB 32 4294967296 1009 1017 556 0 (spComb 0 case10MRow_556 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_557 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 557 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_557_bind : case10MRow_557 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 557 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_557_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 557 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_557_ok : checkLimbsB 32 4294967296 1009 1017 557 0 (spComb 0 case10MRow_557 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_558 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 558 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_558_bind : case10MRow_558 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 558 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_558_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 558 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_558_ok : checkLimbsB 32 4294967296 1009 1017 558 0 (spComb 0 case10MRow_558 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_559 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 559 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_559_bind : case10MRow_559 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 559 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_559_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 559 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_559_ok : checkLimbsB 32 4294967296 1009 1017 559 0 (spComb 0 case10MRow_559 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_560 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 560 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_560_bind : case10MRow_560 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 560 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_560_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 560 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_560_ok : checkLimbsB 32 4294967296 1009 1017 560 0 (spComb 0 case10MRow_560 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_561 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 561 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_561_bind : case10MRow_561 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 561 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_561_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 561 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_561_ok : checkLimbsB 32 4294967296 1009 1017 561 0 (spComb 0 case10MRow_561 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_562 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 562 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_562_bind : case10MRow_562 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 562 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_562_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 562 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_562_ok : checkLimbsB 32 4294967296 1009 1017 562 0 (spComb 0 case10MRow_562 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_563 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 563 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_563_bind : case10MRow_563 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 563 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_563_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 563 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_563_ok : checkLimbsB 32 4294967296 1009 1017 563 0 (spComb 0 case10MRow_563 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_564 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 564 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_564_bind : case10MRow_564 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 564 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_564_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 564 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_564_ok : checkLimbsB 32 4294967296 1009 1017 564 0 (spComb 0 case10MRow_564 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_565 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 565 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_565_bind : case10MRow_565 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 565 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_565_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 565 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_565_ok : checkLimbsB 32 4294967296 1009 1017 565 0 (spComb 0 case10MRow_565 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_566 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 566 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_566_bind : case10MRow_566 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 566 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_566_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 566 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_566_ok : checkLimbsB 32 4294967296 1009 1017 566 0 (spComb 0 case10MRow_566 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_567 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 567 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_567_bind : case10MRow_567 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 567 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_567_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 567 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_567_ok : checkLimbsB 32 4294967296 1009 1017 567 0 (spComb 0 case10MRow_567 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_568 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 568 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_568_bind : case10MRow_568 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 568 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_568_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 568 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_568_ok : checkLimbsB 32 4294967296 1009 1017 568 0 (spComb 0 case10MRow_568 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_569 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 569 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_569_bind : case10MRow_569 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 569 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_569_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 569 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_569_ok : checkLimbsB 32 4294967296 1009 1017 569 0 (spComb 0 case10MRow_569 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_570 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 570 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_570_bind : case10MRow_570 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 570 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_570_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 570 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_570_ok : checkLimbsB 32 4294967296 1009 1017 570 0 (spComb 0 case10MRow_570 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_571 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 571 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_571_bind : case10MRow_571 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 571 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_571_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 571 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_571_ok : checkLimbsB 32 4294967296 1009 1017 571 0 (spComb 0 case10MRow_571 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_572 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_572_bind : case10MRow_572 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_572_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 572 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_572_ok : checkLimbsB 32 4294967296 1009 1017 572 0 (spComb 0 case10MRow_572 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_573 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_573_bind : case10MRow_573 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_573_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 573 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_573_ok : checkLimbsB 32 4294967296 1009 1017 573 0 (spComb 0 case10MRow_573 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_574 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 574 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_574_bind : case10MRow_574 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 574 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_574_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 574 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_574_ok : checkLimbsB 32 4294967296 1009 1017 574 0 (spComb 0 case10MRow_574 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_575 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 575 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_575_bind : case10MRow_575 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 575 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_575_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 575 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_575_ok : checkLimbsB 32 4294967296 1009 1017 575 0 (spComb 0 case10MRow_575 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_576 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 576 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_576_bind : case10MRow_576 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 576 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_576_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 576 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_576_ok : checkLimbsB 32 4294967296 1009 1017 576 0 (spComb 0 case10MRow_576 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_577 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 577 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_577_bind : case10MRow_577 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 577 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_577_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 577 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_577_ok : checkLimbsB 32 4294967296 1009 1017 577 0 (spComb 0 case10MRow_577 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_578 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 578 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_578_bind : case10MRow_578 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 578 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_578_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 578 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_578_ok : checkLimbsB 32 4294967296 1009 1017 578 0 (spComb 0 case10MRow_578 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_579 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 579 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_579_bind : case10MRow_579 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 579 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_579_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 579 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_579_ok : checkLimbsB 32 4294967296 1009 1017 579 0 (spComb 0 case10MRow_579 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_580 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 580 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_580_bind : case10MRow_580 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 580 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_580_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 580 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_580_ok : checkLimbsB 32 4294967296 1009 1017 580 0 (spComb 0 case10MRow_580 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_581 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 581 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_581_bind : case10MRow_581 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 581 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_581_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 581 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_581_ok : checkLimbsB 32 4294967296 1009 1017 581 0 (spComb 0 case10MRow_581 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_582 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 582 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_582_bind : case10MRow_582 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 582 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_582_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 582 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_582_ok : checkLimbsB 32 4294967296 1009 1017 582 0 (spComb 0 case10MRow_582 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_583 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 583 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_583_bind : case10MRow_583 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 583 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_583_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 583 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_583_ok : checkLimbsB 32 4294967296 1009 1017 583 0 (spComb 0 case10MRow_583 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_584 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 584 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_584_bind : case10MRow_584 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 584 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_584_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 584 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_584_ok : checkLimbsB 32 4294967296 1009 1017 584 0 (spComb 0 case10MRow_584 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_585 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 585 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_585_bind : case10MRow_585 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 585 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_585_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 585 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_585_ok : checkLimbsB 32 4294967296 1009 1017 585 0 (spComb 0 case10MRow_585 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_586 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 586 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_586_bind : case10MRow_586 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 586 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_586_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 586 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_586_ok : checkLimbsB 32 4294967296 1009 1017 586 0 (spComb 0 case10MRow_586 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_587 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 587 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_587_bind : case10MRow_587 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 587 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_587_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 587 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_587_ok : checkLimbsB 32 4294967296 1009 1017 587 0 (spComb 0 case10MRow_587 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_588 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 588 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_588_bind : case10MRow_588 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 588 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_588_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 588 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_588_ok : checkLimbsB 32 4294967296 1009 1017 588 0 (spComb 0 case10MRow_588 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_589 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 589 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_589_bind : case10MRow_589 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 589 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_589_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 589 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_589_ok : checkLimbsB 32 4294967296 1009 1017 589 0 (spComb 0 case10MRow_589 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_590 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 590 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_590_bind : case10MRow_590 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 590 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_590_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 590 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_590_ok : checkLimbsB 32 4294967296 1009 1017 590 0 (spComb 0 case10MRow_590 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_591 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 591 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_591_bind : case10MRow_591 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 591 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_591_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 591 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_591_ok : checkLimbsB 32 4294967296 1009 1017 591 0 (spComb 0 case10MRow_591 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_592 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 592 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_592_bind : case10MRow_592 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 592 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_592_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 592 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_592_ok : checkLimbsB 32 4294967296 1009 1017 592 0 (spComb 0 case10MRow_592 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_593 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 593 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_593_bind : case10MRow_593 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 593 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_593_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 593 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_593_ok : checkLimbsB 32 4294967296 1009 1017 593 0 (spComb 0 case10MRow_593 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_594 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_594_bind : case10MRow_594 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_594_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 594 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_594_ok : checkLimbsB 32 4294967296 1009 1017 594 0 (spComb 0 case10MRow_594 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_595 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_595_bind : case10MRow_595 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_595_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 595 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_595_ok : checkLimbsB 32 4294967296 1009 1017 595 0 (spComb 0 case10MRow_595 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_596 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_596_bind : case10MRow_596 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_596_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 596 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_596_ok : checkLimbsB 32 4294967296 1009 1017 596 0 (spComb 0 case10MRow_596 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_597 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_597_bind : case10MRow_597 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_597_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 597 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_597_ok : checkLimbsB 32 4294967296 1009 1017 597 0 (spComb 0 case10MRow_597 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_598 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_598_bind : case10MRow_598 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_598_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 598 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_598_ok : checkLimbsB 32 4294967296 1009 1017 598 0 (spComb 0 case10MRow_598 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_599 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_599_bind : case10MRow_599 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_599_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 599 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_599_ok : checkLimbsB 32 4294967296 1009 1017 599 0 (spComb 0 case10MRow_599 case10NPacked) = true := case10Product (by decide +kernel)

end Conjectures.Erdos.P931
