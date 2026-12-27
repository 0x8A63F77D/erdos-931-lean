module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_528 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_528_bind : case9MRow_528 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_528_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 528 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_528_ok : checkLimbsB 32 4294967296 1009 1919 528 0 (spComb 0 case9MRow_528 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_529 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_529_bind : case9MRow_529 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_529_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 529 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_529_ok : checkLimbsB 32 4294967296 1009 1919 529 0 (spComb 0 case9MRow_529 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_530 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_530_bind : case9MRow_530 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_530_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 530 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_530_ok : checkLimbsB 32 4294967296 1009 1919 530 0 (spComb 0 case9MRow_530 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_531 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_531_bind : case9MRow_531 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_531_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 531 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_531_ok : checkLimbsB 32 4294967296 1009 1919 531 0 (spComb 0 case9MRow_531 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_532 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_532_bind : case9MRow_532 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_532_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 532 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_532_ok : checkLimbsB 32 4294967296 1009 1919 532 0 (spComb 0 case9MRow_532 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_533 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_533_bind : case9MRow_533 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_533_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 533 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_533_ok : checkLimbsB 32 4294967296 1009 1919 533 0 (spComb 0 case9MRow_533 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_534 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_534_bind : case9MRow_534 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_534_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 534 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_534_ok : checkLimbsB 32 4294967296 1009 1919 534 0 (spComb 0 case9MRow_534 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_535 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_535_bind : case9MRow_535 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_535_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 535 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_535_ok : checkLimbsB 32 4294967296 1009 1919 535 0 (spComb 0 case9MRow_535 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_536 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_536_bind : case9MRow_536 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_536_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 536 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_536_ok : checkLimbsB 32 4294967296 1009 1919 536 0 (spComb 0 case9MRow_536 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_537 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_537_bind : case9MRow_537 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_537_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 537 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_537_ok : checkLimbsB 32 4294967296 1009 1919 537 0 (spComb 0 case9MRow_537 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_538 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_538_bind : case9MRow_538 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_538_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 538 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_538_ok : checkLimbsB 32 4294967296 1009 1919 538 0 (spComb 0 case9MRow_538 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_539 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_539_bind : case9MRow_539 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_539_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 539 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_539_ok : checkLimbsB 32 4294967296 1009 1919 539 0 (spComb 0 case9MRow_539 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_540 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_540_bind : case9MRow_540 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_540_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 540 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_540_ok : checkLimbsB 32 4294967296 1009 1919 540 0 (spComb 0 case9MRow_540 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_541 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_541_bind : case9MRow_541 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_541_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 541 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_541_ok : checkLimbsB 32 4294967296 1009 1919 541 0 (spComb 0 case9MRow_541 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_542 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_542_bind : case9MRow_542 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_542_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 542 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_542_ok : checkLimbsB 32 4294967296 1009 1919 542 0 (spComb 0 case9MRow_542 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_543 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_543_bind : case9MRow_543 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_543_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 543 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_543_ok : checkLimbsB 32 4294967296 1009 1919 543 0 (spComb 0 case9MRow_543 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_544 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_544_bind : case9MRow_544 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_544_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 544 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_544_ok : checkLimbsB 32 4294967296 1009 1919 544 0 (spComb 0 case9MRow_544 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_545 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_545_bind : case9MRow_545 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_545_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 545 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_545_ok : checkLimbsB 32 4294967296 1009 1919 545 0 (spComb 0 case9MRow_545 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_546 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_546_bind : case9MRow_546 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_546_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 546 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_546_ok : checkLimbsB 32 4294967296 1009 1919 546 0 (spComb 0 case9MRow_546 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_547 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_547_bind : case9MRow_547 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_547_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 547 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_547_ok : checkLimbsB 32 4294967296 1009 1919 547 0 (spComb 0 case9MRow_547 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_548 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_548_bind : case9MRow_548 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_548_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 548 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_548_ok : checkLimbsB 32 4294967296 1009 1919 548 0 (spComb 0 case9MRow_548 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_549 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_549_bind : case9MRow_549 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_549_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 549 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_549_ok : checkLimbsB 32 4294967296 1009 1919 549 0 (spComb 0 case9MRow_549 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_550 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_550_bind : case9MRow_550 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_550_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 550 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_550_ok : checkLimbsB 32 4294967296 1009 1919 550 0 (spComb 0 case9MRow_550 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_551 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 551 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_551_bind : case9MRow_551 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 551 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_551_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 551 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_551_ok : checkLimbsB 32 4294967296 1009 1919 551 0 (spComb 0 case9MRow_551 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_552 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 552 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_552_bind : case9MRow_552 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 552 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_552_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 552 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_552_ok : checkLimbsB 32 4294967296 1009 1919 552 0 (spComb 0 case9MRow_552 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_553 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 553 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_553_bind : case9MRow_553 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 553 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_553_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 553 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_553_ok : checkLimbsB 32 4294967296 1009 1919 553 0 (spComb 0 case9MRow_553 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_554 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 554 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_554_bind : case9MRow_554 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 554 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_554_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 554 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_554_ok : checkLimbsB 32 4294967296 1009 1919 554 0 (spComb 0 case9MRow_554 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_555 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 555 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_555_bind : case9MRow_555 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 555 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_555_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 555 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_555_ok : checkLimbsB 32 4294967296 1009 1919 555 0 (spComb 0 case9MRow_555 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_556 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 556 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_556_bind : case9MRow_556 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 556 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_556_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 556 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_556_ok : checkLimbsB 32 4294967296 1009 1919 556 0 (spComb 0 case9MRow_556 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_557 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 557 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_557_bind : case9MRow_557 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 557 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_557_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 557 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_557_ok : checkLimbsB 32 4294967296 1009 1919 557 0 (spComb 0 case9MRow_557 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_558 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 558 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_558_bind : case9MRow_558 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 558 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_558_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 558 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_558_ok : checkLimbsB 32 4294967296 1009 1919 558 0 (spComb 0 case9MRow_558 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_559 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 559 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_559_bind : case9MRow_559 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 559 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_559_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 559 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_559_ok : checkLimbsB 32 4294967296 1009 1919 559 0 (spComb 0 case9MRow_559 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_560 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 560 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_560_bind : case9MRow_560 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 560 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_560_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 560 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_560_ok : checkLimbsB 32 4294967296 1009 1919 560 0 (spComb 0 case9MRow_560 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_561 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 561 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_561_bind : case9MRow_561 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 561 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_561_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 561 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_561_ok : checkLimbsB 32 4294967296 1009 1919 561 0 (spComb 0 case9MRow_561 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_562 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 562 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_562_bind : case9MRow_562 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 562 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_562_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 562 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_562_ok : checkLimbsB 32 4294967296 1009 1919 562 0 (spComb 0 case9MRow_562 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_563 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 563 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_563_bind : case9MRow_563 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 563 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_563_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 563 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_563_ok : checkLimbsB 32 4294967296 1009 1919 563 0 (spComb 0 case9MRow_563 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_564 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 564 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_564_bind : case9MRow_564 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 564 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_564_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 564 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_564_ok : checkLimbsB 32 4294967296 1009 1919 564 0 (spComb 0 case9MRow_564 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_565 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 565 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_565_bind : case9MRow_565 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 565 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_565_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 565 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_565_ok : checkLimbsB 32 4294967296 1009 1919 565 0 (spComb 0 case9MRow_565 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_566 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 566 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_566_bind : case9MRow_566 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 566 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_566_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 566 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_566_ok : checkLimbsB 32 4294967296 1009 1919 566 0 (spComb 0 case9MRow_566 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_567 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 567 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_567_bind : case9MRow_567 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 567 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_567_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 567 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_567_ok : checkLimbsB 32 4294967296 1009 1919 567 0 (spComb 0 case9MRow_567 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_568 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 568 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_568_bind : case9MRow_568 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 568 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_568_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 568 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_568_ok : checkLimbsB 32 4294967296 1009 1919 568 0 (spComb 0 case9MRow_568 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_569 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 569 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_569_bind : case9MRow_569 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 569 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_569_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 569 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_569_ok : checkLimbsB 32 4294967296 1009 1919 569 0 (spComb 0 case9MRow_569 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_570 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 570 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_570_bind : case9MRow_570 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 570 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_570_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 570 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_570_ok : checkLimbsB 32 4294967296 1009 1919 570 0 (spComb 0 case9MRow_570 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_571 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 571 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_571_bind : case9MRow_571 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 571 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_571_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 571 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_571_ok : checkLimbsB 32 4294967296 1009 1919 571 0 (spComb 0 case9MRow_571 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_572 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_572_bind : case9MRow_572 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_572_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 572 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_572_ok : checkLimbsB 32 4294967296 1009 1919 572 0 (spComb 0 case9MRow_572 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
