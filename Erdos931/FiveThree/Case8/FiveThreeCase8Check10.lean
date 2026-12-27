module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case8.FiveThreeCase8NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case8MRow_483 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_483_bind : case8MRow_483 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_483_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 483 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_483_ok : checkLimbsB 32 4294967296 1009 1286 483 0 (spComb 0 case8MRow_483 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_484 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_484_bind : case8MRow_484 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_484_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 484 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_484_ok : checkLimbsB 32 4294967296 1009 1286 484 0 (spComb 0 case8MRow_484 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_485 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_485_bind : case8MRow_485 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_485_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 485 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_485_ok : checkLimbsB 32 4294967296 1009 1286 485 0 (spComb 0 case8MRow_485 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_486 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_486_bind : case8MRow_486 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_486_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 486 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_486_ok : checkLimbsB 32 4294967296 1009 1286 486 0 (spComb 0 case8MRow_486 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_487 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_487_bind : case8MRow_487 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_487_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 487 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_487_ok : checkLimbsB 32 4294967296 1009 1286 487 0 (spComb 0 case8MRow_487 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_488 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_488_bind : case8MRow_488 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_488_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 488 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_488_ok : checkLimbsB 32 4294967296 1009 1286 488 0 (spComb 0 case8MRow_488 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_489 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_489_bind : case8MRow_489 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_489_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 489 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_489_ok : checkLimbsB 32 4294967296 1009 1286 489 0 (spComb 0 case8MRow_489 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_490 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_490_bind : case8MRow_490 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_490_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 490 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_490_ok : checkLimbsB 32 4294967296 1009 1286 490 0 (spComb 0 case8MRow_490 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_491 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_491_bind : case8MRow_491 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_491_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 491 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_491_ok : checkLimbsB 32 4294967296 1009 1286 491 0 (spComb 0 case8MRow_491 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_492 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_492_bind : case8MRow_492 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_492_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 492 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_492_ok : checkLimbsB 32 4294967296 1009 1286 492 0 (spComb 0 case8MRow_492 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_493 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_493_bind : case8MRow_493 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_493_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 493 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_493_ok : checkLimbsB 32 4294967296 1009 1286 493 0 (spComb 0 case8MRow_493 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_494 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_494_bind : case8MRow_494 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_494_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 494 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_494_ok : checkLimbsB 32 4294967296 1009 1286 494 0 (spComb 0 case8MRow_494 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_495 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_495_bind : case8MRow_495 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_495_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 495 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_495_ok : checkLimbsB 32 4294967296 1009 1286 495 0 (spComb 0 case8MRow_495 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_496 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_496_bind : case8MRow_496 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_496_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 496 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_496_ok : checkLimbsB 32 4294967296 1009 1286 496 0 (spComb 0 case8MRow_496 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_497 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_497_bind : case8MRow_497 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_497_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 497 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_497_ok : checkLimbsB 32 4294967296 1009 1286 497 0 (spComb 0 case8MRow_497 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_498 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_498_bind : case8MRow_498 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_498_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 498 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_498_ok : checkLimbsB 32 4294967296 1009 1286 498 0 (spComb 0 case8MRow_498 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_499 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_499_bind : case8MRow_499 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_499_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 499 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_499_ok : checkLimbsB 32 4294967296 1009 1286 499 0 (spComb 0 case8MRow_499 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_500 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_500_bind : case8MRow_500 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_500_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 500 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_500_ok : checkLimbsB 32 4294967296 1009 1286 500 0 (spComb 0 case8MRow_500 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_501 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_501_bind : case8MRow_501 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_501_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 501 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_501_ok : checkLimbsB 32 4294967296 1009 1286 501 0 (spComb 0 case8MRow_501 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_502 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_502_bind : case8MRow_502 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_502_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 502 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_502_ok : checkLimbsB 32 4294967296 1009 1286 502 0 (spComb 0 case8MRow_502 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_503 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_503_bind : case8MRow_503 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_503_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 503 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_503_ok : checkLimbsB 32 4294967296 1009 1286 503 0 (spComb 0 case8MRow_503 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_504 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_504_bind : case8MRow_504 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_504_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 504 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_504_ok : checkLimbsB 32 4294967296 1009 1286 504 0 (spComb 0 case8MRow_504 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_505 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_505_bind : case8MRow_505 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_505_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 505 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_505_ok : checkLimbsB 32 4294967296 1009 1286 505 0 (spComb 0 case8MRow_505 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_506 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_506_bind : case8MRow_506 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_506_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 506 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_506_ok : checkLimbsB 32 4294967296 1009 1286 506 0 (spComb 0 case8MRow_506 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_507 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_507_bind : case8MRow_507 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_507_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 507 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_507_ok : checkLimbsB 32 4294967296 1009 1286 507 0 (spComb 0 case8MRow_507 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_508 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_508_bind : case8MRow_508 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_508_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 508 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_508_ok : checkLimbsB 32 4294967296 1009 1286 508 0 (spComb 0 case8MRow_508 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_509 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_509_bind : case8MRow_509 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_509_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 509 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_509_ok : checkLimbsB 32 4294967296 1009 1286 509 0 (spComb 0 case8MRow_509 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_510 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_510_bind : case8MRow_510 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_510_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 510 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_510_ok : checkLimbsB 32 4294967296 1009 1286 510 0 (spComb 0 case8MRow_510 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_511 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_511_bind : case8MRow_511 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_511_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 511 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_511_ok : checkLimbsB 32 4294967296 1009 1286 511 0 (spComb 0 case8MRow_511 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_512 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_512_bind : case8MRow_512 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_512_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 512 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_512_ok : checkLimbsB 32 4294967296 1009 1286 512 0 (spComb 0 case8MRow_512 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_513 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_513_bind : case8MRow_513 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_513_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 513 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_513_ok : checkLimbsB 32 4294967296 1009 1286 513 0 (spComb 0 case8MRow_513 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_514 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_514_bind : case8MRow_514 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_514_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 514 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_514_ok : checkLimbsB 32 4294967296 1009 1286 514 0 (spComb 0 case8MRow_514 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_515 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_515_bind : case8MRow_515 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_515_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 515 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_515_ok : checkLimbsB 32 4294967296 1009 1286 515 0 (spComb 0 case8MRow_515 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_516 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_516_bind : case8MRow_516 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_516_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 516 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_516_ok : checkLimbsB 32 4294967296 1009 1286 516 0 (spComb 0 case8MRow_516 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_517 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_517_bind : case8MRow_517 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_517_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 517 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_517_ok : checkLimbsB 32 4294967296 1009 1286 517 0 (spComb 0 case8MRow_517 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_518 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_518_bind : case8MRow_518 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_518_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 518 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_518_ok : checkLimbsB 32 4294967296 1009 1286 518 0 (spComb 0 case8MRow_518 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_519 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_519_bind : case8MRow_519 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_519_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 519 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_519_ok : checkLimbsB 32 4294967296 1009 1286 519 0 (spComb 0 case8MRow_519 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_520 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_520_bind : case8MRow_520 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_520_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 520 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_520_ok : checkLimbsB 32 4294967296 1009 1286 520 0 (spComb 0 case8MRow_520 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_521 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_521_bind : case8MRow_521 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_521_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 521 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_521_ok : checkLimbsB 32 4294967296 1009 1286 521 0 (spComb 0 case8MRow_521 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_522 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_522_bind : case8MRow_522 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_522_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 522 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_522_ok : checkLimbsB 32 4294967296 1009 1286 522 0 (spComb 0 case8MRow_522 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_523 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_523_bind : case8MRow_523 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_523_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 523 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_523_ok : checkLimbsB 32 4294967296 1009 1286 523 0 (spComb 0 case8MRow_523 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_524 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_524_bind : case8MRow_524 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_524_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 524 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_524_ok : checkLimbsB 32 4294967296 1009 1286 524 0 (spComb 0 case8MRow_524 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_525 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_525_bind : case8MRow_525 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_525_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 525 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_525_ok : checkLimbsB 32 4294967296 1009 1286 525 0 (spComb 0 case8MRow_525 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_526 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_526_bind : case8MRow_526 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_526_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 526 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_526_ok : checkLimbsB 32 4294967296 1009 1286 526 0 (spComb 0 case8MRow_526 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_527 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_527_bind : case8MRow_527 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_527_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 527 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_527_ok : checkLimbsB 32 4294967296 1009 1286 527 0 (spComb 0 case8MRow_527 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_528 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_528_bind : case8MRow_528 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_528_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 528 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_528_ok : checkLimbsB 32 4294967296 1009 1286 528 0 (spComb 0 case8MRow_528 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_529 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_529_bind : case8MRow_529 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_529_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 529 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_529_ok : checkLimbsB 32 4294967296 1009 1286 529 0 (spComb 0 case8MRow_529 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_530 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_530_bind : case8MRow_530 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_530_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 530 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_530_ok : checkLimbsB 32 4294967296 1009 1286 530 0 (spComb 0 case8MRow_530 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_531 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_531_bind : case8MRow_531 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_531_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 531 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_531_ok : checkLimbsB 32 4294967296 1009 1286 531 0 (spComb 0 case8MRow_531 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_532 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_532_bind : case8MRow_532 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_532_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 532 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_532_ok : checkLimbsB 32 4294967296 1009 1286 532 0 (spComb 0 case8MRow_532 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRows_10 : List (List ℕ) := [
  case8MRow_483, case8MRow_484, case8MRow_485, case8MRow_486, case8MRow_487, case8MRow_488, case8MRow_489, case8MRow_490,
  case8MRow_491, case8MRow_492, case8MRow_493, case8MRow_494, case8MRow_495, case8MRow_496, case8MRow_497, case8MRow_498,
  case8MRow_499, case8MRow_500, case8MRow_501, case8MRow_502, case8MRow_503, case8MRow_504, case8MRow_505, case8MRow_506,
  case8MRow_507, case8MRow_508, case8MRow_509, case8MRow_510, case8MRow_511, case8MRow_512, case8MRow_513, case8MRow_514,
  case8MRow_515, case8MRow_516, case8MRow_517, case8MRow_518, case8MRow_519, case8MRow_520, case8MRow_521, case8MRow_522,
  case8MRow_523, case8MRow_524, case8MRow_525, case8MRow_526, case8MRow_527, case8MRow_528, case8MRow_529, case8MRow_530,
  case8MRow_531, case8MRow_532
]
theorem case8MRows_10_len : case8MRows_10.length = 50 := by simp only [case8MRows_10, List.length_cons, List.length_nil]

theorem case8NBound_c10 (i : ℕ) (h1 : 483 ≤ i) (h2 : i < 533) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 508
    (Packed53.rangeSplit 495
      (Packed53.rangeSplit 489
        (Packed53.rangeSplit 486
          (Packed53.rangeSplit 484
            (Packed53.rangeOne case8NBound_483_ok)
            (Packed53.rangeSplit 485
              (Packed53.rangeOne case8NBound_484_ok)
              (Packed53.rangeOne case8NBound_485_ok)))
          (Packed53.rangeSplit 487
            (Packed53.rangeOne case8NBound_486_ok)
            (Packed53.rangeSplit 488
              (Packed53.rangeOne case8NBound_487_ok)
              (Packed53.rangeOne case8NBound_488_ok))))
        (Packed53.rangeSplit 492
          (Packed53.rangeSplit 490
            (Packed53.rangeOne case8NBound_489_ok)
            (Packed53.rangeSplit 491
              (Packed53.rangeOne case8NBound_490_ok)
              (Packed53.rangeOne case8NBound_491_ok)))
          (Packed53.rangeSplit 493
            (Packed53.rangeOne case8NBound_492_ok)
            (Packed53.rangeSplit 494
              (Packed53.rangeOne case8NBound_493_ok)
              (Packed53.rangeOne case8NBound_494_ok)))))
      (Packed53.rangeSplit 501
        (Packed53.rangeSplit 498
          (Packed53.rangeSplit 496
            (Packed53.rangeOne case8NBound_495_ok)
            (Packed53.rangeSplit 497
              (Packed53.rangeOne case8NBound_496_ok)
              (Packed53.rangeOne case8NBound_497_ok)))
          (Packed53.rangeSplit 499
            (Packed53.rangeOne case8NBound_498_ok)
            (Packed53.rangeSplit 500
              (Packed53.rangeOne case8NBound_499_ok)
              (Packed53.rangeOne case8NBound_500_ok))))
        (Packed53.rangeSplit 504
          (Packed53.rangeSplit 502
            (Packed53.rangeOne case8NBound_501_ok)
            (Packed53.rangeSplit 503
              (Packed53.rangeOne case8NBound_502_ok)
              (Packed53.rangeOne case8NBound_503_ok)))
          (Packed53.rangeSplit 506
            (Packed53.rangeSplit 505
              (Packed53.rangeOne case8NBound_504_ok)
              (Packed53.rangeOne case8NBound_505_ok))
            (Packed53.rangeSplit 507
              (Packed53.rangeOne case8NBound_506_ok)
              (Packed53.rangeOne case8NBound_507_ok))))))
    (Packed53.rangeSplit 520
      (Packed53.rangeSplit 514
        (Packed53.rangeSplit 511
          (Packed53.rangeSplit 509
            (Packed53.rangeOne case8NBound_508_ok)
            (Packed53.rangeSplit 510
              (Packed53.rangeOne case8NBound_509_ok)
              (Packed53.rangeOne case8NBound_510_ok)))
          (Packed53.rangeSplit 512
            (Packed53.rangeOne case8NBound_511_ok)
            (Packed53.rangeSplit 513
              (Packed53.rangeOne case8NBound_512_ok)
              (Packed53.rangeOne case8NBound_513_ok))))
        (Packed53.rangeSplit 517
          (Packed53.rangeSplit 515
            (Packed53.rangeOne case8NBound_514_ok)
            (Packed53.rangeSplit 516
              (Packed53.rangeOne case8NBound_515_ok)
              (Packed53.rangeOne case8NBound_516_ok)))
          (Packed53.rangeSplit 518
            (Packed53.rangeOne case8NBound_517_ok)
            (Packed53.rangeSplit 519
              (Packed53.rangeOne case8NBound_518_ok)
              (Packed53.rangeOne case8NBound_519_ok)))))
      (Packed53.rangeSplit 526
        (Packed53.rangeSplit 523
          (Packed53.rangeSplit 521
            (Packed53.rangeOne case8NBound_520_ok)
            (Packed53.rangeSplit 522
              (Packed53.rangeOne case8NBound_521_ok)
              (Packed53.rangeOne case8NBound_522_ok)))
          (Packed53.rangeSplit 524
            (Packed53.rangeOne case8NBound_523_ok)
            (Packed53.rangeSplit 525
              (Packed53.rangeOne case8NBound_524_ok)
              (Packed53.rangeOne case8NBound_525_ok))))
        (Packed53.rangeSplit 529
          (Packed53.rangeSplit 527
            (Packed53.rangeOne case8NBound_526_ok)
            (Packed53.rangeSplit 528
              (Packed53.rangeOne case8NBound_527_ok)
              (Packed53.rangeOne case8NBound_528_ok)))
          (Packed53.rangeSplit 531
            (Packed53.rangeSplit 530
              (Packed53.rangeOne case8NBound_529_ok)
              (Packed53.rangeOne case8NBound_530_ok))
            (Packed53.rangeSplit 532
              (Packed53.rangeOne case8NBound_531_ok)
              (Packed53.rangeOne case8NBound_532_ok)))))))

theorem case8MRow_bind_c10 (i : ℕ) (h1 : 483 ≤ i) (h2 : i < 533) :
    case8MRows_10.getD (i - 483) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 508
    (Packed53.rangeSplit 495
      (Packed53.rangeSplit 489
        (Packed53.rangeSplit 486
          (Packed53.rangeSplit 484
            (Packed53.rangeOne case8MRow_483_bind)
            (Packed53.rangeSplit 485
              (Packed53.rangeOne case8MRow_484_bind)
              (Packed53.rangeOne case8MRow_485_bind)))
          (Packed53.rangeSplit 487
            (Packed53.rangeOne case8MRow_486_bind)
            (Packed53.rangeSplit 488
              (Packed53.rangeOne case8MRow_487_bind)
              (Packed53.rangeOne case8MRow_488_bind))))
        (Packed53.rangeSplit 492
          (Packed53.rangeSplit 490
            (Packed53.rangeOne case8MRow_489_bind)
            (Packed53.rangeSplit 491
              (Packed53.rangeOne case8MRow_490_bind)
              (Packed53.rangeOne case8MRow_491_bind)))
          (Packed53.rangeSplit 493
            (Packed53.rangeOne case8MRow_492_bind)
            (Packed53.rangeSplit 494
              (Packed53.rangeOne case8MRow_493_bind)
              (Packed53.rangeOne case8MRow_494_bind)))))
      (Packed53.rangeSplit 501
        (Packed53.rangeSplit 498
          (Packed53.rangeSplit 496
            (Packed53.rangeOne case8MRow_495_bind)
            (Packed53.rangeSplit 497
              (Packed53.rangeOne case8MRow_496_bind)
              (Packed53.rangeOne case8MRow_497_bind)))
          (Packed53.rangeSplit 499
            (Packed53.rangeOne case8MRow_498_bind)
            (Packed53.rangeSplit 500
              (Packed53.rangeOne case8MRow_499_bind)
              (Packed53.rangeOne case8MRow_500_bind))))
        (Packed53.rangeSplit 504
          (Packed53.rangeSplit 502
            (Packed53.rangeOne case8MRow_501_bind)
            (Packed53.rangeSplit 503
              (Packed53.rangeOne case8MRow_502_bind)
              (Packed53.rangeOne case8MRow_503_bind)))
          (Packed53.rangeSplit 506
            (Packed53.rangeSplit 505
              (Packed53.rangeOne case8MRow_504_bind)
              (Packed53.rangeOne case8MRow_505_bind))
            (Packed53.rangeSplit 507
              (Packed53.rangeOne case8MRow_506_bind)
              (Packed53.rangeOne case8MRow_507_bind))))))
    (Packed53.rangeSplit 520
      (Packed53.rangeSplit 514
        (Packed53.rangeSplit 511
          (Packed53.rangeSplit 509
            (Packed53.rangeOne case8MRow_508_bind)
            (Packed53.rangeSplit 510
              (Packed53.rangeOne case8MRow_509_bind)
              (Packed53.rangeOne case8MRow_510_bind)))
          (Packed53.rangeSplit 512
            (Packed53.rangeOne case8MRow_511_bind)
            (Packed53.rangeSplit 513
              (Packed53.rangeOne case8MRow_512_bind)
              (Packed53.rangeOne case8MRow_513_bind))))
        (Packed53.rangeSplit 517
          (Packed53.rangeSplit 515
            (Packed53.rangeOne case8MRow_514_bind)
            (Packed53.rangeSplit 516
              (Packed53.rangeOne case8MRow_515_bind)
              (Packed53.rangeOne case8MRow_516_bind)))
          (Packed53.rangeSplit 518
            (Packed53.rangeOne case8MRow_517_bind)
            (Packed53.rangeSplit 519
              (Packed53.rangeOne case8MRow_518_bind)
              (Packed53.rangeOne case8MRow_519_bind)))))
      (Packed53.rangeSplit 526
        (Packed53.rangeSplit 523
          (Packed53.rangeSplit 521
            (Packed53.rangeOne case8MRow_520_bind)
            (Packed53.rangeSplit 522
              (Packed53.rangeOne case8MRow_521_bind)
              (Packed53.rangeOne case8MRow_522_bind)))
          (Packed53.rangeSplit 524
            (Packed53.rangeOne case8MRow_523_bind)
            (Packed53.rangeSplit 525
              (Packed53.rangeOne case8MRow_524_bind)
              (Packed53.rangeOne case8MRow_525_bind))))
        (Packed53.rangeSplit 529
          (Packed53.rangeSplit 527
            (Packed53.rangeOne case8MRow_526_bind)
            (Packed53.rangeSplit 528
              (Packed53.rangeOne case8MRow_527_bind)
              (Packed53.rangeOne case8MRow_528_bind)))
          (Packed53.rangeSplit 531
            (Packed53.rangeSplit 530
              (Packed53.rangeOne case8MRow_529_bind)
              (Packed53.rangeOne case8MRow_530_bind))
            (Packed53.rangeSplit 532
              (Packed53.rangeOne case8MRow_531_bind)
              (Packed53.rangeOne case8MRow_532_bind)))))))

theorem case8Row_ok_c10 (i : ℕ) (h1 : 483 ≤ i) (h2 : i < 533) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MRows_10.getD (i - 483) []) case8NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 508
    (Packed53.rangeSplit 495
      (Packed53.rangeSplit 489
        (Packed53.rangeSplit 486
          (Packed53.rangeSplit 484
            (Packed53.rangeOne case8Row_483_ok)
            (Packed53.rangeSplit 485
              (Packed53.rangeOne case8Row_484_ok)
              (Packed53.rangeOne case8Row_485_ok)))
          (Packed53.rangeSplit 487
            (Packed53.rangeOne case8Row_486_ok)
            (Packed53.rangeSplit 488
              (Packed53.rangeOne case8Row_487_ok)
              (Packed53.rangeOne case8Row_488_ok))))
        (Packed53.rangeSplit 492
          (Packed53.rangeSplit 490
            (Packed53.rangeOne case8Row_489_ok)
            (Packed53.rangeSplit 491
              (Packed53.rangeOne case8Row_490_ok)
              (Packed53.rangeOne case8Row_491_ok)))
          (Packed53.rangeSplit 493
            (Packed53.rangeOne case8Row_492_ok)
            (Packed53.rangeSplit 494
              (Packed53.rangeOne case8Row_493_ok)
              (Packed53.rangeOne case8Row_494_ok)))))
      (Packed53.rangeSplit 501
        (Packed53.rangeSplit 498
          (Packed53.rangeSplit 496
            (Packed53.rangeOne case8Row_495_ok)
            (Packed53.rangeSplit 497
              (Packed53.rangeOne case8Row_496_ok)
              (Packed53.rangeOne case8Row_497_ok)))
          (Packed53.rangeSplit 499
            (Packed53.rangeOne case8Row_498_ok)
            (Packed53.rangeSplit 500
              (Packed53.rangeOne case8Row_499_ok)
              (Packed53.rangeOne case8Row_500_ok))))
        (Packed53.rangeSplit 504
          (Packed53.rangeSplit 502
            (Packed53.rangeOne case8Row_501_ok)
            (Packed53.rangeSplit 503
              (Packed53.rangeOne case8Row_502_ok)
              (Packed53.rangeOne case8Row_503_ok)))
          (Packed53.rangeSplit 506
            (Packed53.rangeSplit 505
              (Packed53.rangeOne case8Row_504_ok)
              (Packed53.rangeOne case8Row_505_ok))
            (Packed53.rangeSplit 507
              (Packed53.rangeOne case8Row_506_ok)
              (Packed53.rangeOne case8Row_507_ok))))))
    (Packed53.rangeSplit 520
      (Packed53.rangeSplit 514
        (Packed53.rangeSplit 511
          (Packed53.rangeSplit 509
            (Packed53.rangeOne case8Row_508_ok)
            (Packed53.rangeSplit 510
              (Packed53.rangeOne case8Row_509_ok)
              (Packed53.rangeOne case8Row_510_ok)))
          (Packed53.rangeSplit 512
            (Packed53.rangeOne case8Row_511_ok)
            (Packed53.rangeSplit 513
              (Packed53.rangeOne case8Row_512_ok)
              (Packed53.rangeOne case8Row_513_ok))))
        (Packed53.rangeSplit 517
          (Packed53.rangeSplit 515
            (Packed53.rangeOne case8Row_514_ok)
            (Packed53.rangeSplit 516
              (Packed53.rangeOne case8Row_515_ok)
              (Packed53.rangeOne case8Row_516_ok)))
          (Packed53.rangeSplit 518
            (Packed53.rangeOne case8Row_517_ok)
            (Packed53.rangeSplit 519
              (Packed53.rangeOne case8Row_518_ok)
              (Packed53.rangeOne case8Row_519_ok)))))
      (Packed53.rangeSplit 526
        (Packed53.rangeSplit 523
          (Packed53.rangeSplit 521
            (Packed53.rangeOne case8Row_520_ok)
            (Packed53.rangeSplit 522
              (Packed53.rangeOne case8Row_521_ok)
              (Packed53.rangeOne case8Row_522_ok)))
          (Packed53.rangeSplit 524
            (Packed53.rangeOne case8Row_523_ok)
            (Packed53.rangeSplit 525
              (Packed53.rangeOne case8Row_524_ok)
              (Packed53.rangeOne case8Row_525_ok))))
        (Packed53.rangeSplit 529
          (Packed53.rangeSplit 527
            (Packed53.rangeOne case8Row_526_ok)
            (Packed53.rangeSplit 528
              (Packed53.rangeOne case8Row_527_ok)
              (Packed53.rangeOne case8Row_528_ok)))
          (Packed53.rangeSplit 531
            (Packed53.rangeSplit 530
              (Packed53.rangeOne case8Row_529_ok)
              (Packed53.rangeOne case8Row_530_ok))
            (Packed53.rangeSplit 532
              (Packed53.rangeOne case8Row_531_ok)
              (Packed53.rangeOne case8Row_532_ok)))))))

end Conjectures.Erdos.P931
