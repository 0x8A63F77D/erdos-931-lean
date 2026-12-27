module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_471 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_471_bind : case7MRow_471 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_471_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 471 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_471_ok : checkLimbsB 32 4294967296 1009 1601 471 0 (spComb 0 case7MRow_471 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_472 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_472_bind : case7MRow_472 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_472_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 472 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_472_ok : checkLimbsB 32 4294967296 1009 1601 472 0 (spComb 0 case7MRow_472 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_473 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_473_bind : case7MRow_473 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_473_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 473 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_473_ok : checkLimbsB 32 4294967296 1009 1601 473 0 (spComb 0 case7MRow_473 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_474 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_474_bind : case7MRow_474 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_474_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 474 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_474_ok : checkLimbsB 32 4294967296 1009 1601 474 0 (spComb 0 case7MRow_474 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_475 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_475_bind : case7MRow_475 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_475_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 475 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_475_ok : checkLimbsB 32 4294967296 1009 1601 475 0 (spComb 0 case7MRow_475 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_476 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_476_bind : case7MRow_476 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_476_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 476 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_476_ok : checkLimbsB 32 4294967296 1009 1601 476 0 (spComb 0 case7MRow_476 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_477 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_477_bind : case7MRow_477 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_477_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 477 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_477_ok : checkLimbsB 32 4294967296 1009 1601 477 0 (spComb 0 case7MRow_477 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_478 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_478_bind : case7MRow_478 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_478_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 478 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_478_ok : checkLimbsB 32 4294967296 1009 1601 478 0 (spComb 0 case7MRow_478 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_479 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_479_bind : case7MRow_479 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_479_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 479 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_479_ok : checkLimbsB 32 4294967296 1009 1601 479 0 (spComb 0 case7MRow_479 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_480 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_480_bind : case7MRow_480 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_480_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 480 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_480_ok : checkLimbsB 32 4294967296 1009 1601 480 0 (spComb 0 case7MRow_480 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_481 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_481_bind : case7MRow_481 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_481_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 481 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_481_ok : checkLimbsB 32 4294967296 1009 1601 481 0 (spComb 0 case7MRow_481 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_482 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_482_bind : case7MRow_482 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_482_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 482 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_482_ok : checkLimbsB 32 4294967296 1009 1601 482 0 (spComb 0 case7MRow_482 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_483 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_483_bind : case7MRow_483 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_483_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 483 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_483_ok : checkLimbsB 32 4294967296 1009 1601 483 0 (spComb 0 case7MRow_483 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_484 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_484_bind : case7MRow_484 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_484_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 484 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_484_ok : checkLimbsB 32 4294967296 1009 1601 484 0 (spComb 0 case7MRow_484 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_485 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_485_bind : case7MRow_485 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_485_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 485 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_485_ok : checkLimbsB 32 4294967296 1009 1601 485 0 (spComb 0 case7MRow_485 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_486 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_486_bind : case7MRow_486 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_486_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 486 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_486_ok : checkLimbsB 32 4294967296 1009 1601 486 0 (spComb 0 case7MRow_486 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_487 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_487_bind : case7MRow_487 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_487_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 487 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_487_ok : checkLimbsB 32 4294967296 1009 1601 487 0 (spComb 0 case7MRow_487 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_488 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_488_bind : case7MRow_488 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_488_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 488 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_488_ok : checkLimbsB 32 4294967296 1009 1601 488 0 (spComb 0 case7MRow_488 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_489 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_489_bind : case7MRow_489 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_489_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 489 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_489_ok : checkLimbsB 32 4294967296 1009 1601 489 0 (spComb 0 case7MRow_489 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_490 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_490_bind : case7MRow_490 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_490_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 490 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_490_ok : checkLimbsB 32 4294967296 1009 1601 490 0 (spComb 0 case7MRow_490 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_491 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_491_bind : case7MRow_491 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_491_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 491 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_491_ok : checkLimbsB 32 4294967296 1009 1601 491 0 (spComb 0 case7MRow_491 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_492 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_492_bind : case7MRow_492 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_492_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 492 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_492_ok : checkLimbsB 32 4294967296 1009 1601 492 0 (spComb 0 case7MRow_492 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_493 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_493_bind : case7MRow_493 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_493_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 493 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_493_ok : checkLimbsB 32 4294967296 1009 1601 493 0 (spComb 0 case7MRow_493 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_494 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_494_bind : case7MRow_494 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_494_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 494 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_494_ok : checkLimbsB 32 4294967296 1009 1601 494 0 (spComb 0 case7MRow_494 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_495 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_495_bind : case7MRow_495 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_495_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 495 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_495_ok : checkLimbsB 32 4294967296 1009 1601 495 0 (spComb 0 case7MRow_495 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_496 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_496_bind : case7MRow_496 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_496_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 496 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_496_ok : checkLimbsB 32 4294967296 1009 1601 496 0 (spComb 0 case7MRow_496 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_497 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_497_bind : case7MRow_497 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_497_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 497 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_497_ok : checkLimbsB 32 4294967296 1009 1601 497 0 (spComb 0 case7MRow_497 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_498 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_498_bind : case7MRow_498 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_498_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 498 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_498_ok : checkLimbsB 32 4294967296 1009 1601 498 0 (spComb 0 case7MRow_498 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_499 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_499_bind : case7MRow_499 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_499_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 499 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_499_ok : checkLimbsB 32 4294967296 1009 1601 499 0 (spComb 0 case7MRow_499 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_500 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_500_bind : case7MRow_500 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_500_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 500 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_500_ok : checkLimbsB 32 4294967296 1009 1601 500 0 (spComb 0 case7MRow_500 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_501 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_501_bind : case7MRow_501 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_501_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 501 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_501_ok : checkLimbsB 32 4294967296 1009 1601 501 0 (spComb 0 case7MRow_501 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_502 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_502_bind : case7MRow_502 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_502_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 502 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_502_ok : checkLimbsB 32 4294967296 1009 1601 502 0 (spComb 0 case7MRow_502 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_503 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_503_bind : case7MRow_503 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_503_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 503 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_503_ok : checkLimbsB 32 4294967296 1009 1601 503 0 (spComb 0 case7MRow_503 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_504 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_504_bind : case7MRow_504 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_504_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 504 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_504_ok : checkLimbsB 32 4294967296 1009 1601 504 0 (spComb 0 case7MRow_504 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_11 : List (List ℕ) := [
  case7MRow_471, case7MRow_472, case7MRow_473, case7MRow_474, case7MRow_475, case7MRow_476, case7MRow_477, case7MRow_478,
  case7MRow_479, case7MRow_480, case7MRow_481, case7MRow_482, case7MRow_483, case7MRow_484, case7MRow_485, case7MRow_486,
  case7MRow_487, case7MRow_488, case7MRow_489, case7MRow_490, case7MRow_491, case7MRow_492, case7MRow_493, case7MRow_494,
  case7MRow_495, case7MRow_496, case7MRow_497, case7MRow_498, case7MRow_499, case7MRow_500, case7MRow_501, case7MRow_502,
  case7MRow_503, case7MRow_504
]
theorem case7MRows_11_len : case7MRows_11.length = 34 := by simp only [case7MRows_11, List.length_cons, List.length_nil]

theorem case7NBound_c11 (i : ℕ) (h1 : 471 ≤ i) (h2 : i < 505) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 488
    (Packed53.rangeSplit 479
      (Packed53.rangeSplit 475
        (Packed53.rangeSplit 473
          (Packed53.rangeSplit 472
            (Packed53.rangeOne case7NBound_471_ok)
            (Packed53.rangeOne case7NBound_472_ok))
          (Packed53.rangeSplit 474
            (Packed53.rangeOne case7NBound_473_ok)
            (Packed53.rangeOne case7NBound_474_ok)))
        (Packed53.rangeSplit 477
          (Packed53.rangeSplit 476
            (Packed53.rangeOne case7NBound_475_ok)
            (Packed53.rangeOne case7NBound_476_ok))
          (Packed53.rangeSplit 478
            (Packed53.rangeOne case7NBound_477_ok)
            (Packed53.rangeOne case7NBound_478_ok))))
      (Packed53.rangeSplit 483
        (Packed53.rangeSplit 481
          (Packed53.rangeSplit 480
            (Packed53.rangeOne case7NBound_479_ok)
            (Packed53.rangeOne case7NBound_480_ok))
          (Packed53.rangeSplit 482
            (Packed53.rangeOne case7NBound_481_ok)
            (Packed53.rangeOne case7NBound_482_ok)))
        (Packed53.rangeSplit 485
          (Packed53.rangeSplit 484
            (Packed53.rangeOne case7NBound_483_ok)
            (Packed53.rangeOne case7NBound_484_ok))
          (Packed53.rangeSplit 486
            (Packed53.rangeOne case7NBound_485_ok)
            (Packed53.rangeSplit 487
              (Packed53.rangeOne case7NBound_486_ok)
              (Packed53.rangeOne case7NBound_487_ok))))))
    (Packed53.rangeSplit 496
      (Packed53.rangeSplit 492
        (Packed53.rangeSplit 490
          (Packed53.rangeSplit 489
            (Packed53.rangeOne case7NBound_488_ok)
            (Packed53.rangeOne case7NBound_489_ok))
          (Packed53.rangeSplit 491
            (Packed53.rangeOne case7NBound_490_ok)
            (Packed53.rangeOne case7NBound_491_ok)))
        (Packed53.rangeSplit 494
          (Packed53.rangeSplit 493
            (Packed53.rangeOne case7NBound_492_ok)
            (Packed53.rangeOne case7NBound_493_ok))
          (Packed53.rangeSplit 495
            (Packed53.rangeOne case7NBound_494_ok)
            (Packed53.rangeOne case7NBound_495_ok))))
      (Packed53.rangeSplit 500
        (Packed53.rangeSplit 498
          (Packed53.rangeSplit 497
            (Packed53.rangeOne case7NBound_496_ok)
            (Packed53.rangeOne case7NBound_497_ok))
          (Packed53.rangeSplit 499
            (Packed53.rangeOne case7NBound_498_ok)
            (Packed53.rangeOne case7NBound_499_ok)))
        (Packed53.rangeSplit 502
          (Packed53.rangeSplit 501
            (Packed53.rangeOne case7NBound_500_ok)
            (Packed53.rangeOne case7NBound_501_ok))
          (Packed53.rangeSplit 503
            (Packed53.rangeOne case7NBound_502_ok)
            (Packed53.rangeSplit 504
              (Packed53.rangeOne case7NBound_503_ok)
              (Packed53.rangeOne case7NBound_504_ok)))))))

theorem case7MRow_bind_c11 (i : ℕ) (h1 : 471 ≤ i) (h2 : i < 505) :
    case7MRows_11.getD (i - 471) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 488
    (Packed53.rangeSplit 479
      (Packed53.rangeSplit 475
        (Packed53.rangeSplit 473
          (Packed53.rangeSplit 472
            (Packed53.rangeOne case7MRow_471_bind)
            (Packed53.rangeOne case7MRow_472_bind))
          (Packed53.rangeSplit 474
            (Packed53.rangeOne case7MRow_473_bind)
            (Packed53.rangeOne case7MRow_474_bind)))
        (Packed53.rangeSplit 477
          (Packed53.rangeSplit 476
            (Packed53.rangeOne case7MRow_475_bind)
            (Packed53.rangeOne case7MRow_476_bind))
          (Packed53.rangeSplit 478
            (Packed53.rangeOne case7MRow_477_bind)
            (Packed53.rangeOne case7MRow_478_bind))))
      (Packed53.rangeSplit 483
        (Packed53.rangeSplit 481
          (Packed53.rangeSplit 480
            (Packed53.rangeOne case7MRow_479_bind)
            (Packed53.rangeOne case7MRow_480_bind))
          (Packed53.rangeSplit 482
            (Packed53.rangeOne case7MRow_481_bind)
            (Packed53.rangeOne case7MRow_482_bind)))
        (Packed53.rangeSplit 485
          (Packed53.rangeSplit 484
            (Packed53.rangeOne case7MRow_483_bind)
            (Packed53.rangeOne case7MRow_484_bind))
          (Packed53.rangeSplit 486
            (Packed53.rangeOne case7MRow_485_bind)
            (Packed53.rangeSplit 487
              (Packed53.rangeOne case7MRow_486_bind)
              (Packed53.rangeOne case7MRow_487_bind))))))
    (Packed53.rangeSplit 496
      (Packed53.rangeSplit 492
        (Packed53.rangeSplit 490
          (Packed53.rangeSplit 489
            (Packed53.rangeOne case7MRow_488_bind)
            (Packed53.rangeOne case7MRow_489_bind))
          (Packed53.rangeSplit 491
            (Packed53.rangeOne case7MRow_490_bind)
            (Packed53.rangeOne case7MRow_491_bind)))
        (Packed53.rangeSplit 494
          (Packed53.rangeSplit 493
            (Packed53.rangeOne case7MRow_492_bind)
            (Packed53.rangeOne case7MRow_493_bind))
          (Packed53.rangeSplit 495
            (Packed53.rangeOne case7MRow_494_bind)
            (Packed53.rangeOne case7MRow_495_bind))))
      (Packed53.rangeSplit 500
        (Packed53.rangeSplit 498
          (Packed53.rangeSplit 497
            (Packed53.rangeOne case7MRow_496_bind)
            (Packed53.rangeOne case7MRow_497_bind))
          (Packed53.rangeSplit 499
            (Packed53.rangeOne case7MRow_498_bind)
            (Packed53.rangeOne case7MRow_499_bind)))
        (Packed53.rangeSplit 502
          (Packed53.rangeSplit 501
            (Packed53.rangeOne case7MRow_500_bind)
            (Packed53.rangeOne case7MRow_501_bind))
          (Packed53.rangeSplit 503
            (Packed53.rangeOne case7MRow_502_bind)
            (Packed53.rangeSplit 504
              (Packed53.rangeOne case7MRow_503_bind)
              (Packed53.rangeOne case7MRow_504_bind)))))))

theorem case7Row_ok_c11 (i : ℕ) (h1 : 471 ≤ i) (h2 : i < 505) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_11.getD (i - 471) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 488
    (Packed53.rangeSplit 479
      (Packed53.rangeSplit 475
        (Packed53.rangeSplit 473
          (Packed53.rangeSplit 472
            (Packed53.rangeOne case7Row_471_ok)
            (Packed53.rangeOne case7Row_472_ok))
          (Packed53.rangeSplit 474
            (Packed53.rangeOne case7Row_473_ok)
            (Packed53.rangeOne case7Row_474_ok)))
        (Packed53.rangeSplit 477
          (Packed53.rangeSplit 476
            (Packed53.rangeOne case7Row_475_ok)
            (Packed53.rangeOne case7Row_476_ok))
          (Packed53.rangeSplit 478
            (Packed53.rangeOne case7Row_477_ok)
            (Packed53.rangeOne case7Row_478_ok))))
      (Packed53.rangeSplit 483
        (Packed53.rangeSplit 481
          (Packed53.rangeSplit 480
            (Packed53.rangeOne case7Row_479_ok)
            (Packed53.rangeOne case7Row_480_ok))
          (Packed53.rangeSplit 482
            (Packed53.rangeOne case7Row_481_ok)
            (Packed53.rangeOne case7Row_482_ok)))
        (Packed53.rangeSplit 485
          (Packed53.rangeSplit 484
            (Packed53.rangeOne case7Row_483_ok)
            (Packed53.rangeOne case7Row_484_ok))
          (Packed53.rangeSplit 486
            (Packed53.rangeOne case7Row_485_ok)
            (Packed53.rangeSplit 487
              (Packed53.rangeOne case7Row_486_ok)
              (Packed53.rangeOne case7Row_487_ok))))))
    (Packed53.rangeSplit 496
      (Packed53.rangeSplit 492
        (Packed53.rangeSplit 490
          (Packed53.rangeSplit 489
            (Packed53.rangeOne case7Row_488_ok)
            (Packed53.rangeOne case7Row_489_ok))
          (Packed53.rangeSplit 491
            (Packed53.rangeOne case7Row_490_ok)
            (Packed53.rangeOne case7Row_491_ok)))
        (Packed53.rangeSplit 494
          (Packed53.rangeSplit 493
            (Packed53.rangeOne case7Row_492_ok)
            (Packed53.rangeOne case7Row_493_ok))
          (Packed53.rangeSplit 495
            (Packed53.rangeOne case7Row_494_ok)
            (Packed53.rangeOne case7Row_495_ok))))
      (Packed53.rangeSplit 500
        (Packed53.rangeSplit 498
          (Packed53.rangeSplit 497
            (Packed53.rangeOne case7Row_496_ok)
            (Packed53.rangeOne case7Row_497_ok))
          (Packed53.rangeSplit 499
            (Packed53.rangeOne case7Row_498_ok)
            (Packed53.rangeOne case7Row_499_ok)))
        (Packed53.rangeSplit 502
          (Packed53.rangeSplit 501
            (Packed53.rangeOne case7Row_500_ok)
            (Packed53.rangeOne case7Row_501_ok))
          (Packed53.rangeSplit 503
            (Packed53.rangeOne case7Row_502_ok)
            (Packed53.rangeSplit 504
              (Packed53.rangeOne case7Row_503_ok)
              (Packed53.rangeOne case7Row_504_ok)))))))

end Conjectures.Erdos.P931
