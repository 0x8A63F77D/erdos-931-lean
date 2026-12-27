module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case2.FiveThreeCase2NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case2MRow_520 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_520_bind : case2MRow_520 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_520_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 520 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_520_ok : checkLimbsB 32 4294967296 1009 1050 520 0 (spComb 0 case2MRow_520 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_521 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_521_bind : case2MRow_521 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_521_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 521 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_521_ok : checkLimbsB 32 4294967296 1009 1050 521 0 (spComb 0 case2MRow_521 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_522 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_522_bind : case2MRow_522 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_522_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 522 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_522_ok : checkLimbsB 32 4294967296 1009 1050 522 0 (spComb 0 case2MRow_522 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_523 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_523_bind : case2MRow_523 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_523_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 523 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_523_ok : checkLimbsB 32 4294967296 1009 1050 523 0 (spComb 0 case2MRow_523 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_524 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_524_bind : case2MRow_524 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_524_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 524 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_524_ok : checkLimbsB 32 4294967296 1009 1050 524 0 (spComb 0 case2MRow_524 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_525 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_525_bind : case2MRow_525 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_525_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 525 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_525_ok : checkLimbsB 32 4294967296 1009 1050 525 0 (spComb 0 case2MRow_525 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_526 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_526_bind : case2MRow_526 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_526_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 526 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_526_ok : checkLimbsB 32 4294967296 1009 1050 526 0 (spComb 0 case2MRow_526 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_527 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_527_bind : case2MRow_527 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_527_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 527 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_527_ok : checkLimbsB 32 4294967296 1009 1050 527 0 (spComb 0 case2MRow_527 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_528 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_528_bind : case2MRow_528 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_528_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 528 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_528_ok : checkLimbsB 32 4294967296 1009 1050 528 0 (spComb 0 case2MRow_528 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_529 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_529_bind : case2MRow_529 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_529_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 529 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_529_ok : checkLimbsB 32 4294967296 1009 1050 529 0 (spComb 0 case2MRow_529 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_530 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_530_bind : case2MRow_530 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_530_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 530 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_530_ok : checkLimbsB 32 4294967296 1009 1050 530 0 (spComb 0 case2MRow_530 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_531 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_531_bind : case2MRow_531 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_531_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 531 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_531_ok : checkLimbsB 32 4294967296 1009 1050 531 0 (spComb 0 case2MRow_531 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_532 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_532_bind : case2MRow_532 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_532_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 532 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_532_ok : checkLimbsB 32 4294967296 1009 1050 532 0 (spComb 0 case2MRow_532 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_533 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_533_bind : case2MRow_533 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_533_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 533 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_533_ok : checkLimbsB 32 4294967296 1009 1050 533 0 (spComb 0 case2MRow_533 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_534 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_534_bind : case2MRow_534 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_534_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 534 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_534_ok : checkLimbsB 32 4294967296 1009 1050 534 0 (spComb 0 case2MRow_534 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_535 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_535_bind : case2MRow_535 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_535_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 535 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_535_ok : checkLimbsB 32 4294967296 1009 1050 535 0 (spComb 0 case2MRow_535 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_536 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_536_bind : case2MRow_536 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_536_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 536 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_536_ok : checkLimbsB 32 4294967296 1009 1050 536 0 (spComb 0 case2MRow_536 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_537 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_537_bind : case2MRow_537 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_537_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 537 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_537_ok : checkLimbsB 32 4294967296 1009 1050 537 0 (spComb 0 case2MRow_537 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_538 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_538_bind : case2MRow_538 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_538_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 538 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_538_ok : checkLimbsB 32 4294967296 1009 1050 538 0 (spComb 0 case2MRow_538 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_539 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_539_bind : case2MRow_539 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_539_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 539 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_539_ok : checkLimbsB 32 4294967296 1009 1050 539 0 (spComb 0 case2MRow_539 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_540 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_540_bind : case2MRow_540 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_540_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 540 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_540_ok : checkLimbsB 32 4294967296 1009 1050 540 0 (spComb 0 case2MRow_540 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_541 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_541_bind : case2MRow_541 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_541_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 541 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_541_ok : checkLimbsB 32 4294967296 1009 1050 541 0 (spComb 0 case2MRow_541 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_542 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_542_bind : case2MRow_542 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_542_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 542 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_542_ok : checkLimbsB 32 4294967296 1009 1050 542 0 (spComb 0 case2MRow_542 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_543 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_543_bind : case2MRow_543 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_543_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 543 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_543_ok : checkLimbsB 32 4294967296 1009 1050 543 0 (spComb 0 case2MRow_543 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_544 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_544_bind : case2MRow_544 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_544_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 544 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_544_ok : checkLimbsB 32 4294967296 1009 1050 544 0 (spComb 0 case2MRow_544 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_545 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_545_bind : case2MRow_545 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_545_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 545 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_545_ok : checkLimbsB 32 4294967296 1009 1050 545 0 (spComb 0 case2MRow_545 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_546 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_546_bind : case2MRow_546 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_546_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 546 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_546_ok : checkLimbsB 32 4294967296 1009 1050 546 0 (spComb 0 case2MRow_546 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_547 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_547_bind : case2MRow_547 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_547_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 547 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_547_ok : checkLimbsB 32 4294967296 1009 1050 547 0 (spComb 0 case2MRow_547 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_548 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_548_bind : case2MRow_548 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_548_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 548 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_548_ok : checkLimbsB 32 4294967296 1009 1050 548 0 (spComb 0 case2MRow_548 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_549 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_549_bind : case2MRow_549 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_549_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 549 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_549_ok : checkLimbsB 32 4294967296 1009 1050 549 0 (spComb 0 case2MRow_549 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_550 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_550_bind : case2MRow_550 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_550_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 550 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_550_ok : checkLimbsB 32 4294967296 1009 1050 550 0 (spComb 0 case2MRow_550 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_551 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 551 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_551_bind : case2MRow_551 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 551 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_551_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 551 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_551_ok : checkLimbsB 32 4294967296 1009 1050 551 0 (spComb 0 case2MRow_551 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_552 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 552 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_552_bind : case2MRow_552 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 552 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_552_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 552 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_552_ok : checkLimbsB 32 4294967296 1009 1050 552 0 (spComb 0 case2MRow_552 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_553 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 553 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_553_bind : case2MRow_553 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 553 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_553_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 553 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_553_ok : checkLimbsB 32 4294967296 1009 1050 553 0 (spComb 0 case2MRow_553 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_554 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 554 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_554_bind : case2MRow_554 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 554 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_554_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 554 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_554_ok : checkLimbsB 32 4294967296 1009 1050 554 0 (spComb 0 case2MRow_554 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_555 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 555 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_555_bind : case2MRow_555 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 555 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_555_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 555 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_555_ok : checkLimbsB 32 4294967296 1009 1050 555 0 (spComb 0 case2MRow_555 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_556 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 556 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_556_bind : case2MRow_556 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 556 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_556_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 556 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_556_ok : checkLimbsB 32 4294967296 1009 1050 556 0 (spComb 0 case2MRow_556 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_557 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 557 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_557_bind : case2MRow_557 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 557 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_557_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 557 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_557_ok : checkLimbsB 32 4294967296 1009 1050 557 0 (spComb 0 case2MRow_557 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_558 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 558 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_558_bind : case2MRow_558 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 558 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_558_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 558 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_558_ok : checkLimbsB 32 4294967296 1009 1050 558 0 (spComb 0 case2MRow_558 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_559 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 559 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_559_bind : case2MRow_559 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 559 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_559_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 559 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_559_ok : checkLimbsB 32 4294967296 1009 1050 559 0 (spComb 0 case2MRow_559 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_560 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 560 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_560_bind : case2MRow_560 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 560 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_560_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 560 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_560_ok : checkLimbsB 32 4294967296 1009 1050 560 0 (spComb 0 case2MRow_560 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_561 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 561 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_561_bind : case2MRow_561 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 561 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_561_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 561 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_561_ok : checkLimbsB 32 4294967296 1009 1050 561 0 (spComb 0 case2MRow_561 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_562 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 562 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_562_bind : case2MRow_562 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 562 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_562_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 562 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_562_ok : checkLimbsB 32 4294967296 1009 1050 562 0 (spComb 0 case2MRow_562 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_563 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 563 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_563_bind : case2MRow_563 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 563 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_563_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 563 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_563_ok : checkLimbsB 32 4294967296 1009 1050 563 0 (spComb 0 case2MRow_563 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_564 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 564 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_564_bind : case2MRow_564 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 564 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_564_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 564 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_564_ok : checkLimbsB 32 4294967296 1009 1050 564 0 (spComb 0 case2MRow_564 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_565 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 565 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_565_bind : case2MRow_565 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 565 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_565_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 565 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_565_ok : checkLimbsB 32 4294967296 1009 1050 565 0 (spComb 0 case2MRow_565 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_566 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 566 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_566_bind : case2MRow_566 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 566 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_566_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 566 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_566_ok : checkLimbsB 32 4294967296 1009 1050 566 0 (spComb 0 case2MRow_566 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_567 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 567 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_567_bind : case2MRow_567 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 567 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_567_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 567 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_567_ok : checkLimbsB 32 4294967296 1009 1050 567 0 (spComb 0 case2MRow_567 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_568 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 568 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_568_bind : case2MRow_568 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 568 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_568_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 568 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_568_ok : checkLimbsB 32 4294967296 1009 1050 568 0 (spComb 0 case2MRow_568 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_569 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 569 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_569_bind : case2MRow_569 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 569 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_569_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 569 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_569_ok : checkLimbsB 32 4294967296 1009 1050 569 0 (spComb 0 case2MRow_569 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_570 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 570 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_570_bind : case2MRow_570 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 570 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_570_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 570 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_570_ok : checkLimbsB 32 4294967296 1009 1050 570 0 (spComb 0 case2MRow_570 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_571 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 571 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_571_bind : case2MRow_571 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 571 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_571_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 571 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_571_ok : checkLimbsB 32 4294967296 1009 1050 571 0 (spComb 0 case2MRow_571 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_572 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_572_bind : case2MRow_572 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_572_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 572 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_572_ok : checkLimbsB 32 4294967296 1009 1050 572 0 (spComb 0 case2MRow_572 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_573 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_573_bind : case2MRow_573 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_573_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 573 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_573_ok : checkLimbsB 32 4294967296 1009 1050 573 0 (spComb 0 case2MRow_573 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_574 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 574 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_574_bind : case2MRow_574 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 574 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_574_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 574 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_574_ok : checkLimbsB 32 4294967296 1009 1050 574 0 (spComb 0 case2MRow_574 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_575 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 575 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_575_bind : case2MRow_575 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 575 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_575_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 575 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_575_ok : checkLimbsB 32 4294967296 1009 1050 575 0 (spComb 0 case2MRow_575 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_576 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 576 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_576_bind : case2MRow_576 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 576 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_576_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 576 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_576_ok : checkLimbsB 32 4294967296 1009 1050 576 0 (spComb 0 case2MRow_576 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_577 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 577 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_577_bind : case2MRow_577 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 577 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_577_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 577 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_577_ok : checkLimbsB 32 4294967296 1009 1050 577 0 (spComb 0 case2MRow_577 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_578 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 578 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_578_bind : case2MRow_578 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 578 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_578_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 578 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_578_ok : checkLimbsB 32 4294967296 1009 1050 578 0 (spComb 0 case2MRow_578 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_579 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 579 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_579_bind : case2MRow_579 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 579 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_579_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 579 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_579_ok : checkLimbsB 32 4294967296 1009 1050 579 0 (spComb 0 case2MRow_579 case2NPacked) = true := case2Product (by decide +kernel)

end Conjectures.Erdos.P931
