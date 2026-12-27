module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_489 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_489_bind : case9MRow_489 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_489_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 489 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_489_ok : checkLimbsB 32 4294967296 1009 1919 489 0 (spComb 0 case9MRow_489 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_490 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_490_bind : case9MRow_490 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_490_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 490 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_490_ok : checkLimbsB 32 4294967296 1009 1919 490 0 (spComb 0 case9MRow_490 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_491 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_491_bind : case9MRow_491 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_491_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 491 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_491_ok : checkLimbsB 32 4294967296 1009 1919 491 0 (spComb 0 case9MRow_491 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_492 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_492_bind : case9MRow_492 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_492_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 492 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_492_ok : checkLimbsB 32 4294967296 1009 1919 492 0 (spComb 0 case9MRow_492 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_493 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_493_bind : case9MRow_493 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_493_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 493 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_493_ok : checkLimbsB 32 4294967296 1009 1919 493 0 (spComb 0 case9MRow_493 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_494 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_494_bind : case9MRow_494 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_494_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 494 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_494_ok : checkLimbsB 32 4294967296 1009 1919 494 0 (spComb 0 case9MRow_494 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_495 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_495_bind : case9MRow_495 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_495_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 495 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_495_ok : checkLimbsB 32 4294967296 1009 1919 495 0 (spComb 0 case9MRow_495 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_496 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_496_bind : case9MRow_496 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_496_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 496 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_496_ok : checkLimbsB 32 4294967296 1009 1919 496 0 (spComb 0 case9MRow_496 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_497 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_497_bind : case9MRow_497 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_497_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 497 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_497_ok : checkLimbsB 32 4294967296 1009 1919 497 0 (spComb 0 case9MRow_497 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_498 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_498_bind : case9MRow_498 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_498_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 498 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_498_ok : checkLimbsB 32 4294967296 1009 1919 498 0 (spComb 0 case9MRow_498 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_499 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_499_bind : case9MRow_499 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_499_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 499 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_499_ok : checkLimbsB 32 4294967296 1009 1919 499 0 (spComb 0 case9MRow_499 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_500 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_500_bind : case9MRow_500 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_500_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 500 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_500_ok : checkLimbsB 32 4294967296 1009 1919 500 0 (spComb 0 case9MRow_500 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_501 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_501_bind : case9MRow_501 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_501_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 501 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_501_ok : checkLimbsB 32 4294967296 1009 1919 501 0 (spComb 0 case9MRow_501 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_502 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_502_bind : case9MRow_502 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_502_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 502 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_502_ok : checkLimbsB 32 4294967296 1009 1919 502 0 (spComb 0 case9MRow_502 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_503 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_503_bind : case9MRow_503 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_503_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 503 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_503_ok : checkLimbsB 32 4294967296 1009 1919 503 0 (spComb 0 case9MRow_503 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_504 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_504_bind : case9MRow_504 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_504_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 504 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_504_ok : checkLimbsB 32 4294967296 1009 1919 504 0 (spComb 0 case9MRow_504 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_505 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_505_bind : case9MRow_505 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_505_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 505 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_505_ok : checkLimbsB 32 4294967296 1009 1919 505 0 (spComb 0 case9MRow_505 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_506 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_506_bind : case9MRow_506 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_506_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 506 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_506_ok : checkLimbsB 32 4294967296 1009 1919 506 0 (spComb 0 case9MRow_506 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_507 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_507_bind : case9MRow_507 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_507_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 507 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_507_ok : checkLimbsB 32 4294967296 1009 1919 507 0 (spComb 0 case9MRow_507 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_508 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_508_bind : case9MRow_508 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_508_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 508 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_508_ok : checkLimbsB 32 4294967296 1009 1919 508 0 (spComb 0 case9MRow_508 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_509 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_509_bind : case9MRow_509 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_509_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 509 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_509_ok : checkLimbsB 32 4294967296 1009 1919 509 0 (spComb 0 case9MRow_509 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
