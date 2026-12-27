module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_519 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_519_bind : case5MRow_519 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_519_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 519 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_519_ok : checkLimbsB 32 4294967296 1009 1397 519 0 (spComb 0 case5MRow_519 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_520 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_520_bind : case5MRow_520 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_520_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 520 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_520_ok : checkLimbsB 32 4294967296 1009 1397 520 0 (spComb 0 case5MRow_520 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_521 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_521_bind : case5MRow_521 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_521_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 521 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_521_ok : checkLimbsB 32 4294967296 1009 1397 521 0 (spComb 0 case5MRow_521 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_522 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_522_bind : case5MRow_522 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_522_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 522 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_522_ok : checkLimbsB 32 4294967296 1009 1397 522 0 (spComb 0 case5MRow_522 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_523 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_523_bind : case5MRow_523 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_523_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 523 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_523_ok : checkLimbsB 32 4294967296 1009 1397 523 0 (spComb 0 case5MRow_523 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_524 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_524_bind : case5MRow_524 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_524_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 524 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_524_ok : checkLimbsB 32 4294967296 1009 1397 524 0 (spComb 0 case5MRow_524 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_525 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_525_bind : case5MRow_525 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_525_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 525 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_525_ok : checkLimbsB 32 4294967296 1009 1397 525 0 (spComb 0 case5MRow_525 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_526 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_526_bind : case5MRow_526 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_526_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 526 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_526_ok : checkLimbsB 32 4294967296 1009 1397 526 0 (spComb 0 case5MRow_526 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_527 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_527_bind : case5MRow_527 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_527_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 527 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_527_ok : checkLimbsB 32 4294967296 1009 1397 527 0 (spComb 0 case5MRow_527 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_528 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_528_bind : case5MRow_528 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_528_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 528 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_528_ok : checkLimbsB 32 4294967296 1009 1397 528 0 (spComb 0 case5MRow_528 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_529 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_529_bind : case5MRow_529 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_529_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 529 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_529_ok : checkLimbsB 32 4294967296 1009 1397 529 0 (spComb 0 case5MRow_529 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_530 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_530_bind : case5MRow_530 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_530_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 530 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_530_ok : checkLimbsB 32 4294967296 1009 1397 530 0 (spComb 0 case5MRow_530 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_531 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_531_bind : case5MRow_531 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_531_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 531 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_531_ok : checkLimbsB 32 4294967296 1009 1397 531 0 (spComb 0 case5MRow_531 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_532 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_532_bind : case5MRow_532 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_532_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 532 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_532_ok : checkLimbsB 32 4294967296 1009 1397 532 0 (spComb 0 case5MRow_532 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_533 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_533_bind : case5MRow_533 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_533_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 533 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_533_ok : checkLimbsB 32 4294967296 1009 1397 533 0 (spComb 0 case5MRow_533 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_534 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_534_bind : case5MRow_534 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_534_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 534 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_534_ok : checkLimbsB 32 4294967296 1009 1397 534 0 (spComb 0 case5MRow_534 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_535 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_535_bind : case5MRow_535 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_535_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 535 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_535_ok : checkLimbsB 32 4294967296 1009 1397 535 0 (spComb 0 case5MRow_535 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_536 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_536_bind : case5MRow_536 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_536_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 536 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_536_ok : checkLimbsB 32 4294967296 1009 1397 536 0 (spComb 0 case5MRow_536 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_537 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_537_bind : case5MRow_537 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_537_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 537 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_537_ok : checkLimbsB 32 4294967296 1009 1397 537 0 (spComb 0 case5MRow_537 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_538 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_538_bind : case5MRow_538 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_538_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 538 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_538_ok : checkLimbsB 32 4294967296 1009 1397 538 0 (spComb 0 case5MRow_538 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_539 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_539_bind : case5MRow_539 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_539_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 539 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_539_ok : checkLimbsB 32 4294967296 1009 1397 539 0 (spComb 0 case5MRow_539 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_540 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_540_bind : case5MRow_540 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_540_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 540 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_540_ok : checkLimbsB 32 4294967296 1009 1397 540 0 (spComb 0 case5MRow_540 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_541 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_541_bind : case5MRow_541 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_541_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 541 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_541_ok : checkLimbsB 32 4294967296 1009 1397 541 0 (spComb 0 case5MRow_541 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_542 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_542_bind : case5MRow_542 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_542_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 542 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_542_ok : checkLimbsB 32 4294967296 1009 1397 542 0 (spComb 0 case5MRow_542 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_543 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_543_bind : case5MRow_543 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_543_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 543 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_543_ok : checkLimbsB 32 4294967296 1009 1397 543 0 (spComb 0 case5MRow_543 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_544 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_544_bind : case5MRow_544 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_544_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 544 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_544_ok : checkLimbsB 32 4294967296 1009 1397 544 0 (spComb 0 case5MRow_544 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_545 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_545_bind : case5MRow_545 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_545_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 545 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_545_ok : checkLimbsB 32 4294967296 1009 1397 545 0 (spComb 0 case5MRow_545 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_546 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_546_bind : case5MRow_546 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_546_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 546 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_546_ok : checkLimbsB 32 4294967296 1009 1397 546 0 (spComb 0 case5MRow_546 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_547 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_547_bind : case5MRow_547 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_547_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 547 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_547_ok : checkLimbsB 32 4294967296 1009 1397 547 0 (spComb 0 case5MRow_547 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_548 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_548_bind : case5MRow_548 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_548_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 548 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_548_ok : checkLimbsB 32 4294967296 1009 1397 548 0 (spComb 0 case5MRow_548 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_549 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_549_bind : case5MRow_549 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_549_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 549 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_549_ok : checkLimbsB 32 4294967296 1009 1397 549 0 (spComb 0 case5MRow_549 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_550 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_550_bind : case5MRow_550 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_550_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 550 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_550_ok : checkLimbsB 32 4294967296 1009 1397 550 0 (spComb 0 case5MRow_550 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_11 : List (List ℕ) := [
  case5MRow_519, case5MRow_520, case5MRow_521, case5MRow_522, case5MRow_523, case5MRow_524, case5MRow_525, case5MRow_526,
  case5MRow_527, case5MRow_528, case5MRow_529, case5MRow_530, case5MRow_531, case5MRow_532, case5MRow_533, case5MRow_534,
  case5MRow_535, case5MRow_536, case5MRow_537, case5MRow_538, case5MRow_539, case5MRow_540, case5MRow_541, case5MRow_542,
  case5MRow_543, case5MRow_544, case5MRow_545, case5MRow_546, case5MRow_547, case5MRow_548, case5MRow_549, case5MRow_550
]
theorem case5MRows_11_len : case5MRows_11.length = 32 := by simp only [case5MRows_11, List.length_cons, List.length_nil]

theorem case5NBound_c11 (i : ℕ) (h1 : 519 ≤ i) (h2 : i < 551) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 535
    (Packed53.rangeSplit 527
      (Packed53.rangeSplit 523
        (Packed53.rangeSplit 521
          (Packed53.rangeSplit 520
            (Packed53.rangeOne case5NBound_519_ok)
            (Packed53.rangeOne case5NBound_520_ok))
          (Packed53.rangeSplit 522
            (Packed53.rangeOne case5NBound_521_ok)
            (Packed53.rangeOne case5NBound_522_ok)))
        (Packed53.rangeSplit 525
          (Packed53.rangeSplit 524
            (Packed53.rangeOne case5NBound_523_ok)
            (Packed53.rangeOne case5NBound_524_ok))
          (Packed53.rangeSplit 526
            (Packed53.rangeOne case5NBound_525_ok)
            (Packed53.rangeOne case5NBound_526_ok))))
      (Packed53.rangeSplit 531
        (Packed53.rangeSplit 529
          (Packed53.rangeSplit 528
            (Packed53.rangeOne case5NBound_527_ok)
            (Packed53.rangeOne case5NBound_528_ok))
          (Packed53.rangeSplit 530
            (Packed53.rangeOne case5NBound_529_ok)
            (Packed53.rangeOne case5NBound_530_ok)))
        (Packed53.rangeSplit 533
          (Packed53.rangeSplit 532
            (Packed53.rangeOne case5NBound_531_ok)
            (Packed53.rangeOne case5NBound_532_ok))
          (Packed53.rangeSplit 534
            (Packed53.rangeOne case5NBound_533_ok)
            (Packed53.rangeOne case5NBound_534_ok)))))
    (Packed53.rangeSplit 543
      (Packed53.rangeSplit 539
        (Packed53.rangeSplit 537
          (Packed53.rangeSplit 536
            (Packed53.rangeOne case5NBound_535_ok)
            (Packed53.rangeOne case5NBound_536_ok))
          (Packed53.rangeSplit 538
            (Packed53.rangeOne case5NBound_537_ok)
            (Packed53.rangeOne case5NBound_538_ok)))
        (Packed53.rangeSplit 541
          (Packed53.rangeSplit 540
            (Packed53.rangeOne case5NBound_539_ok)
            (Packed53.rangeOne case5NBound_540_ok))
          (Packed53.rangeSplit 542
            (Packed53.rangeOne case5NBound_541_ok)
            (Packed53.rangeOne case5NBound_542_ok))))
      (Packed53.rangeSplit 547
        (Packed53.rangeSplit 545
          (Packed53.rangeSplit 544
            (Packed53.rangeOne case5NBound_543_ok)
            (Packed53.rangeOne case5NBound_544_ok))
          (Packed53.rangeSplit 546
            (Packed53.rangeOne case5NBound_545_ok)
            (Packed53.rangeOne case5NBound_546_ok)))
        (Packed53.rangeSplit 549
          (Packed53.rangeSplit 548
            (Packed53.rangeOne case5NBound_547_ok)
            (Packed53.rangeOne case5NBound_548_ok))
          (Packed53.rangeSplit 550
            (Packed53.rangeOne case5NBound_549_ok)
            (Packed53.rangeOne case5NBound_550_ok))))))

theorem case5MRow_bind_c11 (i : ℕ) (h1 : 519 ≤ i) (h2 : i < 551) :
    case5MRows_11.getD (i - 519) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 535
    (Packed53.rangeSplit 527
      (Packed53.rangeSplit 523
        (Packed53.rangeSplit 521
          (Packed53.rangeSplit 520
            (Packed53.rangeOne case5MRow_519_bind)
            (Packed53.rangeOne case5MRow_520_bind))
          (Packed53.rangeSplit 522
            (Packed53.rangeOne case5MRow_521_bind)
            (Packed53.rangeOne case5MRow_522_bind)))
        (Packed53.rangeSplit 525
          (Packed53.rangeSplit 524
            (Packed53.rangeOne case5MRow_523_bind)
            (Packed53.rangeOne case5MRow_524_bind))
          (Packed53.rangeSplit 526
            (Packed53.rangeOne case5MRow_525_bind)
            (Packed53.rangeOne case5MRow_526_bind))))
      (Packed53.rangeSplit 531
        (Packed53.rangeSplit 529
          (Packed53.rangeSplit 528
            (Packed53.rangeOne case5MRow_527_bind)
            (Packed53.rangeOne case5MRow_528_bind))
          (Packed53.rangeSplit 530
            (Packed53.rangeOne case5MRow_529_bind)
            (Packed53.rangeOne case5MRow_530_bind)))
        (Packed53.rangeSplit 533
          (Packed53.rangeSplit 532
            (Packed53.rangeOne case5MRow_531_bind)
            (Packed53.rangeOne case5MRow_532_bind))
          (Packed53.rangeSplit 534
            (Packed53.rangeOne case5MRow_533_bind)
            (Packed53.rangeOne case5MRow_534_bind)))))
    (Packed53.rangeSplit 543
      (Packed53.rangeSplit 539
        (Packed53.rangeSplit 537
          (Packed53.rangeSplit 536
            (Packed53.rangeOne case5MRow_535_bind)
            (Packed53.rangeOne case5MRow_536_bind))
          (Packed53.rangeSplit 538
            (Packed53.rangeOne case5MRow_537_bind)
            (Packed53.rangeOne case5MRow_538_bind)))
        (Packed53.rangeSplit 541
          (Packed53.rangeSplit 540
            (Packed53.rangeOne case5MRow_539_bind)
            (Packed53.rangeOne case5MRow_540_bind))
          (Packed53.rangeSplit 542
            (Packed53.rangeOne case5MRow_541_bind)
            (Packed53.rangeOne case5MRow_542_bind))))
      (Packed53.rangeSplit 547
        (Packed53.rangeSplit 545
          (Packed53.rangeSplit 544
            (Packed53.rangeOne case5MRow_543_bind)
            (Packed53.rangeOne case5MRow_544_bind))
          (Packed53.rangeSplit 546
            (Packed53.rangeOne case5MRow_545_bind)
            (Packed53.rangeOne case5MRow_546_bind)))
        (Packed53.rangeSplit 549
          (Packed53.rangeSplit 548
            (Packed53.rangeOne case5MRow_547_bind)
            (Packed53.rangeOne case5MRow_548_bind))
          (Packed53.rangeSplit 550
            (Packed53.rangeOne case5MRow_549_bind)
            (Packed53.rangeOne case5MRow_550_bind))))))

theorem case5Row_ok_c11 (i : ℕ) (h1 : 519 ≤ i) (h2 : i < 551) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_11.getD (i - 519) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 535
    (Packed53.rangeSplit 527
      (Packed53.rangeSplit 523
        (Packed53.rangeSplit 521
          (Packed53.rangeSplit 520
            (Packed53.rangeOne case5Row_519_ok)
            (Packed53.rangeOne case5Row_520_ok))
          (Packed53.rangeSplit 522
            (Packed53.rangeOne case5Row_521_ok)
            (Packed53.rangeOne case5Row_522_ok)))
        (Packed53.rangeSplit 525
          (Packed53.rangeSplit 524
            (Packed53.rangeOne case5Row_523_ok)
            (Packed53.rangeOne case5Row_524_ok))
          (Packed53.rangeSplit 526
            (Packed53.rangeOne case5Row_525_ok)
            (Packed53.rangeOne case5Row_526_ok))))
      (Packed53.rangeSplit 531
        (Packed53.rangeSplit 529
          (Packed53.rangeSplit 528
            (Packed53.rangeOne case5Row_527_ok)
            (Packed53.rangeOne case5Row_528_ok))
          (Packed53.rangeSplit 530
            (Packed53.rangeOne case5Row_529_ok)
            (Packed53.rangeOne case5Row_530_ok)))
        (Packed53.rangeSplit 533
          (Packed53.rangeSplit 532
            (Packed53.rangeOne case5Row_531_ok)
            (Packed53.rangeOne case5Row_532_ok))
          (Packed53.rangeSplit 534
            (Packed53.rangeOne case5Row_533_ok)
            (Packed53.rangeOne case5Row_534_ok)))))
    (Packed53.rangeSplit 543
      (Packed53.rangeSplit 539
        (Packed53.rangeSplit 537
          (Packed53.rangeSplit 536
            (Packed53.rangeOne case5Row_535_ok)
            (Packed53.rangeOne case5Row_536_ok))
          (Packed53.rangeSplit 538
            (Packed53.rangeOne case5Row_537_ok)
            (Packed53.rangeOne case5Row_538_ok)))
        (Packed53.rangeSplit 541
          (Packed53.rangeSplit 540
            (Packed53.rangeOne case5Row_539_ok)
            (Packed53.rangeOne case5Row_540_ok))
          (Packed53.rangeSplit 542
            (Packed53.rangeOne case5Row_541_ok)
            (Packed53.rangeOne case5Row_542_ok))))
      (Packed53.rangeSplit 547
        (Packed53.rangeSplit 545
          (Packed53.rangeSplit 544
            (Packed53.rangeOne case5Row_543_ok)
            (Packed53.rangeOne case5Row_544_ok))
          (Packed53.rangeSplit 546
            (Packed53.rangeOne case5Row_545_ok)
            (Packed53.rangeOne case5Row_546_ok)))
        (Packed53.rangeSplit 549
          (Packed53.rangeSplit 548
            (Packed53.rangeOne case5Row_547_ok)
            (Packed53.rangeOne case5Row_548_ok))
          (Packed53.rangeSplit 550
            (Packed53.rangeOne case5Row_549_ok)
            (Packed53.rangeOne case5Row_550_ok))))))

end Conjectures.Erdos.P931
