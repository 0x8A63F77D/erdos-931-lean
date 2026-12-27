module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case8.FiveThreeCase8NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case8MRow_533 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_533_bind : case8MRow_533 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_533_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 533 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_533_ok : checkLimbsB 32 4294967296 1009 1286 533 0 (spComb 0 case8MRow_533 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_534 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_534_bind : case8MRow_534 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_534_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 534 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_534_ok : checkLimbsB 32 4294967296 1009 1286 534 0 (spComb 0 case8MRow_534 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_535 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_535_bind : case8MRow_535 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_535_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 535 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_535_ok : checkLimbsB 32 4294967296 1009 1286 535 0 (spComb 0 case8MRow_535 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_536 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_536_bind : case8MRow_536 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_536_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 536 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_536_ok : checkLimbsB 32 4294967296 1009 1286 536 0 (spComb 0 case8MRow_536 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_537 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_537_bind : case8MRow_537 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_537_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 537 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_537_ok : checkLimbsB 32 4294967296 1009 1286 537 0 (spComb 0 case8MRow_537 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_538 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_538_bind : case8MRow_538 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_538_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 538 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_538_ok : checkLimbsB 32 4294967296 1009 1286 538 0 (spComb 0 case8MRow_538 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_539 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_539_bind : case8MRow_539 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_539_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 539 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_539_ok : checkLimbsB 32 4294967296 1009 1286 539 0 (spComb 0 case8MRow_539 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_540 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_540_bind : case8MRow_540 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_540_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 540 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_540_ok : checkLimbsB 32 4294967296 1009 1286 540 0 (spComb 0 case8MRow_540 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_541 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_541_bind : case8MRow_541 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_541_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 541 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_541_ok : checkLimbsB 32 4294967296 1009 1286 541 0 (spComb 0 case8MRow_541 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_542 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_542_bind : case8MRow_542 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_542_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 542 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_542_ok : checkLimbsB 32 4294967296 1009 1286 542 0 (spComb 0 case8MRow_542 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_543 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_543_bind : case8MRow_543 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_543_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 543 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_543_ok : checkLimbsB 32 4294967296 1009 1286 543 0 (spComb 0 case8MRow_543 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_544 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_544_bind : case8MRow_544 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_544_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 544 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_544_ok : checkLimbsB 32 4294967296 1009 1286 544 0 (spComb 0 case8MRow_544 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_545 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_545_bind : case8MRow_545 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_545_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 545 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_545_ok : checkLimbsB 32 4294967296 1009 1286 545 0 (spComb 0 case8MRow_545 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_546 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_546_bind : case8MRow_546 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_546_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 546 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_546_ok : checkLimbsB 32 4294967296 1009 1286 546 0 (spComb 0 case8MRow_546 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_547 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_547_bind : case8MRow_547 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_547_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 547 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_547_ok : checkLimbsB 32 4294967296 1009 1286 547 0 (spComb 0 case8MRow_547 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_548 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_548_bind : case8MRow_548 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_548_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 548 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_548_ok : checkLimbsB 32 4294967296 1009 1286 548 0 (spComb 0 case8MRow_548 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_549 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_549_bind : case8MRow_549 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_549_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 549 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_549_ok : checkLimbsB 32 4294967296 1009 1286 549 0 (spComb 0 case8MRow_549 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_550 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_550_bind : case8MRow_550 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_550_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 550 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_550_ok : checkLimbsB 32 4294967296 1009 1286 550 0 (spComb 0 case8MRow_550 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_551 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 551 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_551_bind : case8MRow_551 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 551 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_551_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 551 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_551_ok : checkLimbsB 32 4294967296 1009 1286 551 0 (spComb 0 case8MRow_551 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_552 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 552 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_552_bind : case8MRow_552 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 552 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_552_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 552 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_552_ok : checkLimbsB 32 4294967296 1009 1286 552 0 (spComb 0 case8MRow_552 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_553 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 553 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_553_bind : case8MRow_553 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 553 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_553_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 553 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_553_ok : checkLimbsB 32 4294967296 1009 1286 553 0 (spComb 0 case8MRow_553 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_554 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 554 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_554_bind : case8MRow_554 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 554 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_554_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 554 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_554_ok : checkLimbsB 32 4294967296 1009 1286 554 0 (spComb 0 case8MRow_554 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_555 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 555 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_555_bind : case8MRow_555 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 555 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_555_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 555 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_555_ok : checkLimbsB 32 4294967296 1009 1286 555 0 (spComb 0 case8MRow_555 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_556 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 556 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_556_bind : case8MRow_556 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 556 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_556_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 556 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_556_ok : checkLimbsB 32 4294967296 1009 1286 556 0 (spComb 0 case8MRow_556 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_557 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 557 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_557_bind : case8MRow_557 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 557 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_557_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 557 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_557_ok : checkLimbsB 32 4294967296 1009 1286 557 0 (spComb 0 case8MRow_557 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_558 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 558 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_558_bind : case8MRow_558 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 558 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_558_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 558 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_558_ok : checkLimbsB 32 4294967296 1009 1286 558 0 (spComb 0 case8MRow_558 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_559 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 559 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_559_bind : case8MRow_559 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 559 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_559_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 559 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_559_ok : checkLimbsB 32 4294967296 1009 1286 559 0 (spComb 0 case8MRow_559 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_560 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 560 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_560_bind : case8MRow_560 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 560 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_560_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 560 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_560_ok : checkLimbsB 32 4294967296 1009 1286 560 0 (spComb 0 case8MRow_560 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_561 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 561 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_561_bind : case8MRow_561 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 561 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_561_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 561 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_561_ok : checkLimbsB 32 4294967296 1009 1286 561 0 (spComb 0 case8MRow_561 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_562 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 562 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_562_bind : case8MRow_562 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 562 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_562_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 562 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_562_ok : checkLimbsB 32 4294967296 1009 1286 562 0 (spComb 0 case8MRow_562 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_563 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 563 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_563_bind : case8MRow_563 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 563 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_563_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 563 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_563_ok : checkLimbsB 32 4294967296 1009 1286 563 0 (spComb 0 case8MRow_563 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_564 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 564 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_564_bind : case8MRow_564 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 564 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_564_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 564 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_564_ok : checkLimbsB 32 4294967296 1009 1286 564 0 (spComb 0 case8MRow_564 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_565 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 565 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_565_bind : case8MRow_565 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 565 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_565_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 565 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_565_ok : checkLimbsB 32 4294967296 1009 1286 565 0 (spComb 0 case8MRow_565 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_566 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 566 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_566_bind : case8MRow_566 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 566 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_566_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 566 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_566_ok : checkLimbsB 32 4294967296 1009 1286 566 0 (spComb 0 case8MRow_566 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_567 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 567 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_567_bind : case8MRow_567 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 567 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_567_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 567 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_567_ok : checkLimbsB 32 4294967296 1009 1286 567 0 (spComb 0 case8MRow_567 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_568 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 568 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_568_bind : case8MRow_568 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 568 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_568_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 568 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_568_ok : checkLimbsB 32 4294967296 1009 1286 568 0 (spComb 0 case8MRow_568 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_569 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 569 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_569_bind : case8MRow_569 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 569 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_569_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 569 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_569_ok : checkLimbsB 32 4294967296 1009 1286 569 0 (spComb 0 case8MRow_569 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_570 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 570 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_570_bind : case8MRow_570 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 570 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_570_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 570 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_570_ok : checkLimbsB 32 4294967296 1009 1286 570 0 (spComb 0 case8MRow_570 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_571 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 571 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_571_bind : case8MRow_571 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 571 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_571_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 571 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_571_ok : checkLimbsB 32 4294967296 1009 1286 571 0 (spComb 0 case8MRow_571 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_572 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_572_bind : case8MRow_572 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_572_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 572 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_572_ok : checkLimbsB 32 4294967296 1009 1286 572 0 (spComb 0 case8MRow_572 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_573 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_573_bind : case8MRow_573 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_573_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 573 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_573_ok : checkLimbsB 32 4294967296 1009 1286 573 0 (spComb 0 case8MRow_573 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_574 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 574 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_574_bind : case8MRow_574 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 574 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_574_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 574 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_574_ok : checkLimbsB 32 4294967296 1009 1286 574 0 (spComb 0 case8MRow_574 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_575 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 575 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_575_bind : case8MRow_575 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 575 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_575_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 575 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_575_ok : checkLimbsB 32 4294967296 1009 1286 575 0 (spComb 0 case8MRow_575 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_576 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 576 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_576_bind : case8MRow_576 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 576 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_576_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 576 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_576_ok : checkLimbsB 32 4294967296 1009 1286 576 0 (spComb 0 case8MRow_576 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_577 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 577 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_577_bind : case8MRow_577 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 577 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_577_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 577 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_577_ok : checkLimbsB 32 4294967296 1009 1286 577 0 (spComb 0 case8MRow_577 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_578 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 578 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_578_bind : case8MRow_578 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 578 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_578_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 578 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_578_ok : checkLimbsB 32 4294967296 1009 1286 578 0 (spComb 0 case8MRow_578 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_579 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 579 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_579_bind : case8MRow_579 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 579 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_579_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 579 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_579_ok : checkLimbsB 32 4294967296 1009 1286 579 0 (spComb 0 case8MRow_579 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRows_11 : List (List ℕ) := [
  case8MRow_533, case8MRow_534, case8MRow_535, case8MRow_536, case8MRow_537, case8MRow_538, case8MRow_539, case8MRow_540,
  case8MRow_541, case8MRow_542, case8MRow_543, case8MRow_544, case8MRow_545, case8MRow_546, case8MRow_547, case8MRow_548,
  case8MRow_549, case8MRow_550, case8MRow_551, case8MRow_552, case8MRow_553, case8MRow_554, case8MRow_555, case8MRow_556,
  case8MRow_557, case8MRow_558, case8MRow_559, case8MRow_560, case8MRow_561, case8MRow_562, case8MRow_563, case8MRow_564,
  case8MRow_565, case8MRow_566, case8MRow_567, case8MRow_568, case8MRow_569, case8MRow_570, case8MRow_571, case8MRow_572,
  case8MRow_573, case8MRow_574, case8MRow_575, case8MRow_576, case8MRow_577, case8MRow_578, case8MRow_579
]
theorem case8MRows_11_len : case8MRows_11.length = 47 := by simp only [case8MRows_11, List.length_cons, List.length_nil]

theorem case8NBound_c11 (i : ℕ) (h1 : 533 ≤ i) (h2 : i < 580) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 556
    (Packed53.rangeSplit 544
      (Packed53.rangeSplit 538
        (Packed53.rangeSplit 535
          (Packed53.rangeSplit 534
            (Packed53.rangeOne case8NBound_533_ok)
            (Packed53.rangeOne case8NBound_534_ok))
          (Packed53.rangeSplit 536
            (Packed53.rangeOne case8NBound_535_ok)
            (Packed53.rangeSplit 537
              (Packed53.rangeOne case8NBound_536_ok)
              (Packed53.rangeOne case8NBound_537_ok))))
        (Packed53.rangeSplit 541
          (Packed53.rangeSplit 539
            (Packed53.rangeOne case8NBound_538_ok)
            (Packed53.rangeSplit 540
              (Packed53.rangeOne case8NBound_539_ok)
              (Packed53.rangeOne case8NBound_540_ok)))
          (Packed53.rangeSplit 542
            (Packed53.rangeOne case8NBound_541_ok)
            (Packed53.rangeSplit 543
              (Packed53.rangeOne case8NBound_542_ok)
              (Packed53.rangeOne case8NBound_543_ok)))))
      (Packed53.rangeSplit 550
        (Packed53.rangeSplit 547
          (Packed53.rangeSplit 545
            (Packed53.rangeOne case8NBound_544_ok)
            (Packed53.rangeSplit 546
              (Packed53.rangeOne case8NBound_545_ok)
              (Packed53.rangeOne case8NBound_546_ok)))
          (Packed53.rangeSplit 548
            (Packed53.rangeOne case8NBound_547_ok)
            (Packed53.rangeSplit 549
              (Packed53.rangeOne case8NBound_548_ok)
              (Packed53.rangeOne case8NBound_549_ok))))
        (Packed53.rangeSplit 553
          (Packed53.rangeSplit 551
            (Packed53.rangeOne case8NBound_550_ok)
            (Packed53.rangeSplit 552
              (Packed53.rangeOne case8NBound_551_ok)
              (Packed53.rangeOne case8NBound_552_ok)))
          (Packed53.rangeSplit 554
            (Packed53.rangeOne case8NBound_553_ok)
            (Packed53.rangeSplit 555
              (Packed53.rangeOne case8NBound_554_ok)
              (Packed53.rangeOne case8NBound_555_ok))))))
    (Packed53.rangeSplit 568
      (Packed53.rangeSplit 562
        (Packed53.rangeSplit 559
          (Packed53.rangeSplit 557
            (Packed53.rangeOne case8NBound_556_ok)
            (Packed53.rangeSplit 558
              (Packed53.rangeOne case8NBound_557_ok)
              (Packed53.rangeOne case8NBound_558_ok)))
          (Packed53.rangeSplit 560
            (Packed53.rangeOne case8NBound_559_ok)
            (Packed53.rangeSplit 561
              (Packed53.rangeOne case8NBound_560_ok)
              (Packed53.rangeOne case8NBound_561_ok))))
        (Packed53.rangeSplit 565
          (Packed53.rangeSplit 563
            (Packed53.rangeOne case8NBound_562_ok)
            (Packed53.rangeSplit 564
              (Packed53.rangeOne case8NBound_563_ok)
              (Packed53.rangeOne case8NBound_564_ok)))
          (Packed53.rangeSplit 566
            (Packed53.rangeOne case8NBound_565_ok)
            (Packed53.rangeSplit 567
              (Packed53.rangeOne case8NBound_566_ok)
              (Packed53.rangeOne case8NBound_567_ok)))))
      (Packed53.rangeSplit 574
        (Packed53.rangeSplit 571
          (Packed53.rangeSplit 569
            (Packed53.rangeOne case8NBound_568_ok)
            (Packed53.rangeSplit 570
              (Packed53.rangeOne case8NBound_569_ok)
              (Packed53.rangeOne case8NBound_570_ok)))
          (Packed53.rangeSplit 572
            (Packed53.rangeOne case8NBound_571_ok)
            (Packed53.rangeSplit 573
              (Packed53.rangeOne case8NBound_572_ok)
              (Packed53.rangeOne case8NBound_573_ok))))
        (Packed53.rangeSplit 577
          (Packed53.rangeSplit 575
            (Packed53.rangeOne case8NBound_574_ok)
            (Packed53.rangeSplit 576
              (Packed53.rangeOne case8NBound_575_ok)
              (Packed53.rangeOne case8NBound_576_ok)))
          (Packed53.rangeSplit 578
            (Packed53.rangeOne case8NBound_577_ok)
            (Packed53.rangeSplit 579
              (Packed53.rangeOne case8NBound_578_ok)
              (Packed53.rangeOne case8NBound_579_ok)))))))

theorem case8MRow_bind_c11 (i : ℕ) (h1 : 533 ≤ i) (h2 : i < 580) :
    case8MRows_11.getD (i - 533) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 556
    (Packed53.rangeSplit 544
      (Packed53.rangeSplit 538
        (Packed53.rangeSplit 535
          (Packed53.rangeSplit 534
            (Packed53.rangeOne case8MRow_533_bind)
            (Packed53.rangeOne case8MRow_534_bind))
          (Packed53.rangeSplit 536
            (Packed53.rangeOne case8MRow_535_bind)
            (Packed53.rangeSplit 537
              (Packed53.rangeOne case8MRow_536_bind)
              (Packed53.rangeOne case8MRow_537_bind))))
        (Packed53.rangeSplit 541
          (Packed53.rangeSplit 539
            (Packed53.rangeOne case8MRow_538_bind)
            (Packed53.rangeSplit 540
              (Packed53.rangeOne case8MRow_539_bind)
              (Packed53.rangeOne case8MRow_540_bind)))
          (Packed53.rangeSplit 542
            (Packed53.rangeOne case8MRow_541_bind)
            (Packed53.rangeSplit 543
              (Packed53.rangeOne case8MRow_542_bind)
              (Packed53.rangeOne case8MRow_543_bind)))))
      (Packed53.rangeSplit 550
        (Packed53.rangeSplit 547
          (Packed53.rangeSplit 545
            (Packed53.rangeOne case8MRow_544_bind)
            (Packed53.rangeSplit 546
              (Packed53.rangeOne case8MRow_545_bind)
              (Packed53.rangeOne case8MRow_546_bind)))
          (Packed53.rangeSplit 548
            (Packed53.rangeOne case8MRow_547_bind)
            (Packed53.rangeSplit 549
              (Packed53.rangeOne case8MRow_548_bind)
              (Packed53.rangeOne case8MRow_549_bind))))
        (Packed53.rangeSplit 553
          (Packed53.rangeSplit 551
            (Packed53.rangeOne case8MRow_550_bind)
            (Packed53.rangeSplit 552
              (Packed53.rangeOne case8MRow_551_bind)
              (Packed53.rangeOne case8MRow_552_bind)))
          (Packed53.rangeSplit 554
            (Packed53.rangeOne case8MRow_553_bind)
            (Packed53.rangeSplit 555
              (Packed53.rangeOne case8MRow_554_bind)
              (Packed53.rangeOne case8MRow_555_bind))))))
    (Packed53.rangeSplit 568
      (Packed53.rangeSplit 562
        (Packed53.rangeSplit 559
          (Packed53.rangeSplit 557
            (Packed53.rangeOne case8MRow_556_bind)
            (Packed53.rangeSplit 558
              (Packed53.rangeOne case8MRow_557_bind)
              (Packed53.rangeOne case8MRow_558_bind)))
          (Packed53.rangeSplit 560
            (Packed53.rangeOne case8MRow_559_bind)
            (Packed53.rangeSplit 561
              (Packed53.rangeOne case8MRow_560_bind)
              (Packed53.rangeOne case8MRow_561_bind))))
        (Packed53.rangeSplit 565
          (Packed53.rangeSplit 563
            (Packed53.rangeOne case8MRow_562_bind)
            (Packed53.rangeSplit 564
              (Packed53.rangeOne case8MRow_563_bind)
              (Packed53.rangeOne case8MRow_564_bind)))
          (Packed53.rangeSplit 566
            (Packed53.rangeOne case8MRow_565_bind)
            (Packed53.rangeSplit 567
              (Packed53.rangeOne case8MRow_566_bind)
              (Packed53.rangeOne case8MRow_567_bind)))))
      (Packed53.rangeSplit 574
        (Packed53.rangeSplit 571
          (Packed53.rangeSplit 569
            (Packed53.rangeOne case8MRow_568_bind)
            (Packed53.rangeSplit 570
              (Packed53.rangeOne case8MRow_569_bind)
              (Packed53.rangeOne case8MRow_570_bind)))
          (Packed53.rangeSplit 572
            (Packed53.rangeOne case8MRow_571_bind)
            (Packed53.rangeSplit 573
              (Packed53.rangeOne case8MRow_572_bind)
              (Packed53.rangeOne case8MRow_573_bind))))
        (Packed53.rangeSplit 577
          (Packed53.rangeSplit 575
            (Packed53.rangeOne case8MRow_574_bind)
            (Packed53.rangeSplit 576
              (Packed53.rangeOne case8MRow_575_bind)
              (Packed53.rangeOne case8MRow_576_bind)))
          (Packed53.rangeSplit 578
            (Packed53.rangeOne case8MRow_577_bind)
            (Packed53.rangeSplit 579
              (Packed53.rangeOne case8MRow_578_bind)
              (Packed53.rangeOne case8MRow_579_bind)))))))

theorem case8Row_ok_c11 (i : ℕ) (h1 : 533 ≤ i) (h2 : i < 580) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MRows_11.getD (i - 533) []) case8NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 556
    (Packed53.rangeSplit 544
      (Packed53.rangeSplit 538
        (Packed53.rangeSplit 535
          (Packed53.rangeSplit 534
            (Packed53.rangeOne case8Row_533_ok)
            (Packed53.rangeOne case8Row_534_ok))
          (Packed53.rangeSplit 536
            (Packed53.rangeOne case8Row_535_ok)
            (Packed53.rangeSplit 537
              (Packed53.rangeOne case8Row_536_ok)
              (Packed53.rangeOne case8Row_537_ok))))
        (Packed53.rangeSplit 541
          (Packed53.rangeSplit 539
            (Packed53.rangeOne case8Row_538_ok)
            (Packed53.rangeSplit 540
              (Packed53.rangeOne case8Row_539_ok)
              (Packed53.rangeOne case8Row_540_ok)))
          (Packed53.rangeSplit 542
            (Packed53.rangeOne case8Row_541_ok)
            (Packed53.rangeSplit 543
              (Packed53.rangeOne case8Row_542_ok)
              (Packed53.rangeOne case8Row_543_ok)))))
      (Packed53.rangeSplit 550
        (Packed53.rangeSplit 547
          (Packed53.rangeSplit 545
            (Packed53.rangeOne case8Row_544_ok)
            (Packed53.rangeSplit 546
              (Packed53.rangeOne case8Row_545_ok)
              (Packed53.rangeOne case8Row_546_ok)))
          (Packed53.rangeSplit 548
            (Packed53.rangeOne case8Row_547_ok)
            (Packed53.rangeSplit 549
              (Packed53.rangeOne case8Row_548_ok)
              (Packed53.rangeOne case8Row_549_ok))))
        (Packed53.rangeSplit 553
          (Packed53.rangeSplit 551
            (Packed53.rangeOne case8Row_550_ok)
            (Packed53.rangeSplit 552
              (Packed53.rangeOne case8Row_551_ok)
              (Packed53.rangeOne case8Row_552_ok)))
          (Packed53.rangeSplit 554
            (Packed53.rangeOne case8Row_553_ok)
            (Packed53.rangeSplit 555
              (Packed53.rangeOne case8Row_554_ok)
              (Packed53.rangeOne case8Row_555_ok))))))
    (Packed53.rangeSplit 568
      (Packed53.rangeSplit 562
        (Packed53.rangeSplit 559
          (Packed53.rangeSplit 557
            (Packed53.rangeOne case8Row_556_ok)
            (Packed53.rangeSplit 558
              (Packed53.rangeOne case8Row_557_ok)
              (Packed53.rangeOne case8Row_558_ok)))
          (Packed53.rangeSplit 560
            (Packed53.rangeOne case8Row_559_ok)
            (Packed53.rangeSplit 561
              (Packed53.rangeOne case8Row_560_ok)
              (Packed53.rangeOne case8Row_561_ok))))
        (Packed53.rangeSplit 565
          (Packed53.rangeSplit 563
            (Packed53.rangeOne case8Row_562_ok)
            (Packed53.rangeSplit 564
              (Packed53.rangeOne case8Row_563_ok)
              (Packed53.rangeOne case8Row_564_ok)))
          (Packed53.rangeSplit 566
            (Packed53.rangeOne case8Row_565_ok)
            (Packed53.rangeSplit 567
              (Packed53.rangeOne case8Row_566_ok)
              (Packed53.rangeOne case8Row_567_ok)))))
      (Packed53.rangeSplit 574
        (Packed53.rangeSplit 571
          (Packed53.rangeSplit 569
            (Packed53.rangeOne case8Row_568_ok)
            (Packed53.rangeSplit 570
              (Packed53.rangeOne case8Row_569_ok)
              (Packed53.rangeOne case8Row_570_ok)))
          (Packed53.rangeSplit 572
            (Packed53.rangeOne case8Row_571_ok)
            (Packed53.rangeSplit 573
              (Packed53.rangeOne case8Row_572_ok)
              (Packed53.rangeOne case8Row_573_ok))))
        (Packed53.rangeSplit 577
          (Packed53.rangeSplit 575
            (Packed53.rangeOne case8Row_574_ok)
            (Packed53.rangeSplit 576
              (Packed53.rangeOne case8Row_575_ok)
              (Packed53.rangeOne case8Row_576_ok)))
          (Packed53.rangeSplit 578
            (Packed53.rangeOne case8Row_577_ok)
            (Packed53.rangeSplit 579
              (Packed53.rangeOne case8Row_578_ok)
              (Packed53.rangeOne case8Row_579_ok)))))))

end Conjectures.Erdos.P931
