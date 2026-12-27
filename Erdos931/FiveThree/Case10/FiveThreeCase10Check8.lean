module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case10.FiveThreeCase10NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case10MRow_480 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_480_bind : case10MRow_480 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_480_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 480 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_480_ok : checkLimbsB 32 4294967296 1009 1017 480 0 (spComb 0 case10MRow_480 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_481 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_481_bind : case10MRow_481 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_481_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 481 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_481_ok : checkLimbsB 32 4294967296 1009 1017 481 0 (spComb 0 case10MRow_481 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_482 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_482_bind : case10MRow_482 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_482_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 482 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_482_ok : checkLimbsB 32 4294967296 1009 1017 482 0 (spComb 0 case10MRow_482 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_483 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_483_bind : case10MRow_483 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_483_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 483 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_483_ok : checkLimbsB 32 4294967296 1009 1017 483 0 (spComb 0 case10MRow_483 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_484 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_484_bind : case10MRow_484 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_484_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 484 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_484_ok : checkLimbsB 32 4294967296 1009 1017 484 0 (spComb 0 case10MRow_484 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_485 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_485_bind : case10MRow_485 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_485_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 485 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_485_ok : checkLimbsB 32 4294967296 1009 1017 485 0 (spComb 0 case10MRow_485 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_486 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_486_bind : case10MRow_486 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_486_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 486 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_486_ok : checkLimbsB 32 4294967296 1009 1017 486 0 (spComb 0 case10MRow_486 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_487 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_487_bind : case10MRow_487 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_487_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 487 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_487_ok : checkLimbsB 32 4294967296 1009 1017 487 0 (spComb 0 case10MRow_487 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_488 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_488_bind : case10MRow_488 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_488_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 488 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_488_ok : checkLimbsB 32 4294967296 1009 1017 488 0 (spComb 0 case10MRow_488 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_489 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_489_bind : case10MRow_489 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_489_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 489 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_489_ok : checkLimbsB 32 4294967296 1009 1017 489 0 (spComb 0 case10MRow_489 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_490 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_490_bind : case10MRow_490 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_490_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 490 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_490_ok : checkLimbsB 32 4294967296 1009 1017 490 0 (spComb 0 case10MRow_490 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_491 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_491_bind : case10MRow_491 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_491_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 491 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_491_ok : checkLimbsB 32 4294967296 1009 1017 491 0 (spComb 0 case10MRow_491 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_492 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_492_bind : case10MRow_492 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_492_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 492 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_492_ok : checkLimbsB 32 4294967296 1009 1017 492 0 (spComb 0 case10MRow_492 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_493 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_493_bind : case10MRow_493 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_493_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 493 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_493_ok : checkLimbsB 32 4294967296 1009 1017 493 0 (spComb 0 case10MRow_493 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_494 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_494_bind : case10MRow_494 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_494_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 494 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_494_ok : checkLimbsB 32 4294967296 1009 1017 494 0 (spComb 0 case10MRow_494 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_495 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_495_bind : case10MRow_495 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_495_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 495 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_495_ok : checkLimbsB 32 4294967296 1009 1017 495 0 (spComb 0 case10MRow_495 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_496 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_496_bind : case10MRow_496 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_496_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 496 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_496_ok : checkLimbsB 32 4294967296 1009 1017 496 0 (spComb 0 case10MRow_496 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_497 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_497_bind : case10MRow_497 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_497_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 497 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_497_ok : checkLimbsB 32 4294967296 1009 1017 497 0 (spComb 0 case10MRow_497 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_498 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_498_bind : case10MRow_498 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_498_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 498 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_498_ok : checkLimbsB 32 4294967296 1009 1017 498 0 (spComb 0 case10MRow_498 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_499 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_499_bind : case10MRow_499 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_499_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 499 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_499_ok : checkLimbsB 32 4294967296 1009 1017 499 0 (spComb 0 case10MRow_499 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_500 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_500_bind : case10MRow_500 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_500_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 500 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_500_ok : checkLimbsB 32 4294967296 1009 1017 500 0 (spComb 0 case10MRow_500 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_501 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_501_bind : case10MRow_501 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_501_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 501 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_501_ok : checkLimbsB 32 4294967296 1009 1017 501 0 (spComb 0 case10MRow_501 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_502 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_502_bind : case10MRow_502 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_502_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 502 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_502_ok : checkLimbsB 32 4294967296 1009 1017 502 0 (spComb 0 case10MRow_502 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_503 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_503_bind : case10MRow_503 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_503_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 503 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_503_ok : checkLimbsB 32 4294967296 1009 1017 503 0 (spComb 0 case10MRow_503 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_504 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_504_bind : case10MRow_504 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_504_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 504 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_504_ok : checkLimbsB 32 4294967296 1009 1017 504 0 (spComb 0 case10MRow_504 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_505 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_505_bind : case10MRow_505 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_505_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 505 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_505_ok : checkLimbsB 32 4294967296 1009 1017 505 0 (spComb 0 case10MRow_505 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_506 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_506_bind : case10MRow_506 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_506_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 506 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_506_ok : checkLimbsB 32 4294967296 1009 1017 506 0 (spComb 0 case10MRow_506 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_507 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_507_bind : case10MRow_507 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_507_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 507 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_507_ok : checkLimbsB 32 4294967296 1009 1017 507 0 (spComb 0 case10MRow_507 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_508 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_508_bind : case10MRow_508 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_508_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 508 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_508_ok : checkLimbsB 32 4294967296 1009 1017 508 0 (spComb 0 case10MRow_508 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_509 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_509_bind : case10MRow_509 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_509_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 509 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_509_ok : checkLimbsB 32 4294967296 1009 1017 509 0 (spComb 0 case10MRow_509 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_510 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_510_bind : case10MRow_510 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_510_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 510 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_510_ok : checkLimbsB 32 4294967296 1009 1017 510 0 (spComb 0 case10MRow_510 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_511 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_511_bind : case10MRow_511 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_511_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 511 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_511_ok : checkLimbsB 32 4294967296 1009 1017 511 0 (spComb 0 case10MRow_511 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_512 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_512_bind : case10MRow_512 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_512_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 512 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_512_ok : checkLimbsB 32 4294967296 1009 1017 512 0 (spComb 0 case10MRow_512 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_513 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_513_bind : case10MRow_513 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_513_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 513 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_513_ok : checkLimbsB 32 4294967296 1009 1017 513 0 (spComb 0 case10MRow_513 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_514 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_514_bind : case10MRow_514 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_514_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 514 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_514_ok : checkLimbsB 32 4294967296 1009 1017 514 0 (spComb 0 case10MRow_514 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_515 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_515_bind : case10MRow_515 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_515_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 515 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_515_ok : checkLimbsB 32 4294967296 1009 1017 515 0 (spComb 0 case10MRow_515 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_516 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_516_bind : case10MRow_516 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_516_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 516 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_516_ok : checkLimbsB 32 4294967296 1009 1017 516 0 (spComb 0 case10MRow_516 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_517 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_517_bind : case10MRow_517 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_517_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 517 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_517_ok : checkLimbsB 32 4294967296 1009 1017 517 0 (spComb 0 case10MRow_517 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_518 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_518_bind : case10MRow_518 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_518_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 518 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_518_ok : checkLimbsB 32 4294967296 1009 1017 518 0 (spComb 0 case10MRow_518 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_519 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_519_bind : case10MRow_519 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_519_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 519 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_519_ok : checkLimbsB 32 4294967296 1009 1017 519 0 (spComb 0 case10MRow_519 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_520 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_520_bind : case10MRow_520 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_520_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 520 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_520_ok : checkLimbsB 32 4294967296 1009 1017 520 0 (spComb 0 case10MRow_520 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_521 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_521_bind : case10MRow_521 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_521_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 521 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_521_ok : checkLimbsB 32 4294967296 1009 1017 521 0 (spComb 0 case10MRow_521 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_522 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_522_bind : case10MRow_522 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_522_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 522 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_522_ok : checkLimbsB 32 4294967296 1009 1017 522 0 (spComb 0 case10MRow_522 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_523 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_523_bind : case10MRow_523 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_523_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 523 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_523_ok : checkLimbsB 32 4294967296 1009 1017 523 0 (spComb 0 case10MRow_523 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_524 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_524_bind : case10MRow_524 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_524_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 524 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_524_ok : checkLimbsB 32 4294967296 1009 1017 524 0 (spComb 0 case10MRow_524 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_525 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_525_bind : case10MRow_525 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_525_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 525 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_525_ok : checkLimbsB 32 4294967296 1009 1017 525 0 (spComb 0 case10MRow_525 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_526 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_526_bind : case10MRow_526 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_526_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 526 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_526_ok : checkLimbsB 32 4294967296 1009 1017 526 0 (spComb 0 case10MRow_526 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_527 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_527_bind : case10MRow_527 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_527_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 527 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_527_ok : checkLimbsB 32 4294967296 1009 1017 527 0 (spComb 0 case10MRow_527 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_528 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_528_bind : case10MRow_528 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_528_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 528 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_528_ok : checkLimbsB 32 4294967296 1009 1017 528 0 (spComb 0 case10MRow_528 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_529 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_529_bind : case10MRow_529 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_529_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 529 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_529_ok : checkLimbsB 32 4294967296 1009 1017 529 0 (spComb 0 case10MRow_529 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_530 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_530_bind : case10MRow_530 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_530_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 530 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_530_ok : checkLimbsB 32 4294967296 1009 1017 530 0 (spComb 0 case10MRow_530 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_531 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_531_bind : case10MRow_531 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_531_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 531 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_531_ok : checkLimbsB 32 4294967296 1009 1017 531 0 (spComb 0 case10MRow_531 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_532 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_532_bind : case10MRow_532 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_532_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 532 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_532_ok : checkLimbsB 32 4294967296 1009 1017 532 0 (spComb 0 case10MRow_532 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_533 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_533_bind : case10MRow_533 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_533_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 533 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_533_ok : checkLimbsB 32 4294967296 1009 1017 533 0 (spComb 0 case10MRow_533 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_534 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_534_bind : case10MRow_534 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_534_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 534 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_534_ok : checkLimbsB 32 4294967296 1009 1017 534 0 (spComb 0 case10MRow_534 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_535 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_535_bind : case10MRow_535 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_535_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 535 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_535_ok : checkLimbsB 32 4294967296 1009 1017 535 0 (spComb 0 case10MRow_535 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_536 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_536_bind : case10MRow_536 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_536_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 536 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_536_ok : checkLimbsB 32 4294967296 1009 1017 536 0 (spComb 0 case10MRow_536 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_537 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_537_bind : case10MRow_537 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_537_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 537 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_537_ok : checkLimbsB 32 4294967296 1009 1017 537 0 (spComb 0 case10MRow_537 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_538 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_538_bind : case10MRow_538 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_538_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 538 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_538_ok : checkLimbsB 32 4294967296 1009 1017 538 0 (spComb 0 case10MRow_538 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_539 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_539_bind : case10MRow_539 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_539_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 539 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_539_ok : checkLimbsB 32 4294967296 1009 1017 539 0 (spComb 0 case10MRow_539 case10NPacked) = true := case10Product (by decide +kernel)

end Conjectures.Erdos.P931
