module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_472 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_472_bind : case6MRow_472 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_472_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 472 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_472_ok : checkLimbsB 32 4294967296 1009 1601 472 0 (spComb 0 case6MRow_472 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_473 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_473_bind : case6MRow_473 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_473_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 473 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_473_ok : checkLimbsB 32 4294967296 1009 1601 473 0 (spComb 0 case6MRow_473 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_474 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_474_bind : case6MRow_474 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_474_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 474 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_474_ok : checkLimbsB 32 4294967296 1009 1601 474 0 (spComb 0 case6MRow_474 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_475 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_475_bind : case6MRow_475 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_475_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 475 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_475_ok : checkLimbsB 32 4294967296 1009 1601 475 0 (spComb 0 case6MRow_475 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_476 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_476_bind : case6MRow_476 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_476_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 476 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_476_ok : checkLimbsB 32 4294967296 1009 1601 476 0 (spComb 0 case6MRow_476 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_477 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_477_bind : case6MRow_477 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_477_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 477 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_477_ok : checkLimbsB 32 4294967296 1009 1601 477 0 (spComb 0 case6MRow_477 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_478 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_478_bind : case6MRow_478 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_478_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 478 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_478_ok : checkLimbsB 32 4294967296 1009 1601 478 0 (spComb 0 case6MRow_478 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_479 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_479_bind : case6MRow_479 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_479_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 479 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_479_ok : checkLimbsB 32 4294967296 1009 1601 479 0 (spComb 0 case6MRow_479 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_480 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_480_bind : case6MRow_480 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_480_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 480 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_480_ok : checkLimbsB 32 4294967296 1009 1601 480 0 (spComb 0 case6MRow_480 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_481 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_481_bind : case6MRow_481 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_481_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 481 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_481_ok : checkLimbsB 32 4294967296 1009 1601 481 0 (spComb 0 case6MRow_481 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_482 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_482_bind : case6MRow_482 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_482_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 482 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_482_ok : checkLimbsB 32 4294967296 1009 1601 482 0 (spComb 0 case6MRow_482 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_483 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_483_bind : case6MRow_483 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_483_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 483 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_483_ok : checkLimbsB 32 4294967296 1009 1601 483 0 (spComb 0 case6MRow_483 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_484 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_484_bind : case6MRow_484 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_484_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 484 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_484_ok : checkLimbsB 32 4294967296 1009 1601 484 0 (spComb 0 case6MRow_484 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_485 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_485_bind : case6MRow_485 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_485_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 485 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_485_ok : checkLimbsB 32 4294967296 1009 1601 485 0 (spComb 0 case6MRow_485 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_486 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_486_bind : case6MRow_486 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_486_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 486 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_486_ok : checkLimbsB 32 4294967296 1009 1601 486 0 (spComb 0 case6MRow_486 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_487 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_487_bind : case6MRow_487 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_487_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 487 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_487_ok : checkLimbsB 32 4294967296 1009 1601 487 0 (spComb 0 case6MRow_487 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_488 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_488_bind : case6MRow_488 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_488_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 488 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_488_ok : checkLimbsB 32 4294967296 1009 1601 488 0 (spComb 0 case6MRow_488 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_489 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_489_bind : case6MRow_489 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_489_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 489 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_489_ok : checkLimbsB 32 4294967296 1009 1601 489 0 (spComb 0 case6MRow_489 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_490 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_490_bind : case6MRow_490 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_490_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 490 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_490_ok : checkLimbsB 32 4294967296 1009 1601 490 0 (spComb 0 case6MRow_490 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_491 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_491_bind : case6MRow_491 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_491_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 491 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_491_ok : checkLimbsB 32 4294967296 1009 1601 491 0 (spComb 0 case6MRow_491 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_492 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_492_bind : case6MRow_492 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_492_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 492 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_492_ok : checkLimbsB 32 4294967296 1009 1601 492 0 (spComb 0 case6MRow_492 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_493 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_493_bind : case6MRow_493 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_493_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 493 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_493_ok : checkLimbsB 32 4294967296 1009 1601 493 0 (spComb 0 case6MRow_493 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_494 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_494_bind : case6MRow_494 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_494_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 494 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_494_ok : checkLimbsB 32 4294967296 1009 1601 494 0 (spComb 0 case6MRow_494 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_495 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_495_bind : case6MRow_495 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_495_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 495 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_495_ok : checkLimbsB 32 4294967296 1009 1601 495 0 (spComb 0 case6MRow_495 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_496 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_496_bind : case6MRow_496 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_496_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 496 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_496_ok : checkLimbsB 32 4294967296 1009 1601 496 0 (spComb 0 case6MRow_496 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_497 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_497_bind : case6MRow_497 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_497_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 497 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_497_ok : checkLimbsB 32 4294967296 1009 1601 497 0 (spComb 0 case6MRow_497 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_498 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_498_bind : case6MRow_498 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_498_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 498 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_498_ok : checkLimbsB 32 4294967296 1009 1601 498 0 (spComb 0 case6MRow_498 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_499 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_499_bind : case6MRow_499 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_499_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 499 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_499_ok : checkLimbsB 32 4294967296 1009 1601 499 0 (spComb 0 case6MRow_499 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_500 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_500_bind : case6MRow_500 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_500_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 500 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_500_ok : checkLimbsB 32 4294967296 1009 1601 500 0 (spComb 0 case6MRow_500 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_501 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_501_bind : case6MRow_501 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_501_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 501 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_501_ok : checkLimbsB 32 4294967296 1009 1601 501 0 (spComb 0 case6MRow_501 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_502 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_502_bind : case6MRow_502 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_502_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 502 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_502_ok : checkLimbsB 32 4294967296 1009 1601 502 0 (spComb 0 case6MRow_502 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_503 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_503_bind : case6MRow_503 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_503_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 503 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_503_ok : checkLimbsB 32 4294967296 1009 1601 503 0 (spComb 0 case6MRow_503 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_504 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_504_bind : case6MRow_504 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_504_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 504 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_504_ok : checkLimbsB 32 4294967296 1009 1601 504 0 (spComb 0 case6MRow_504 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_505 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_505_bind : case6MRow_505 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_505_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 505 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_505_ok : checkLimbsB 32 4294967296 1009 1601 505 0 (spComb 0 case6MRow_505 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_11 : List (List ℕ) := [
  case6MRow_472, case6MRow_473, case6MRow_474, case6MRow_475, case6MRow_476, case6MRow_477, case6MRow_478, case6MRow_479,
  case6MRow_480, case6MRow_481, case6MRow_482, case6MRow_483, case6MRow_484, case6MRow_485, case6MRow_486, case6MRow_487,
  case6MRow_488, case6MRow_489, case6MRow_490, case6MRow_491, case6MRow_492, case6MRow_493, case6MRow_494, case6MRow_495,
  case6MRow_496, case6MRow_497, case6MRow_498, case6MRow_499, case6MRow_500, case6MRow_501, case6MRow_502, case6MRow_503,
  case6MRow_504, case6MRow_505
]
theorem case6MRows_11_len : case6MRows_11.length = 34 := by simp only [case6MRows_11, List.length_cons, List.length_nil]

theorem case6NBound_c11 (i : ℕ) (h1 : 472 ≤ i) (h2 : i < 506) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 489
    (Packed53.rangeSplit 480
      (Packed53.rangeSplit 476
        (Packed53.rangeSplit 474
          (Packed53.rangeSplit 473
            (Packed53.rangeOne case6NBound_472_ok)
            (Packed53.rangeOne case6NBound_473_ok))
          (Packed53.rangeSplit 475
            (Packed53.rangeOne case6NBound_474_ok)
            (Packed53.rangeOne case6NBound_475_ok)))
        (Packed53.rangeSplit 478
          (Packed53.rangeSplit 477
            (Packed53.rangeOne case6NBound_476_ok)
            (Packed53.rangeOne case6NBound_477_ok))
          (Packed53.rangeSplit 479
            (Packed53.rangeOne case6NBound_478_ok)
            (Packed53.rangeOne case6NBound_479_ok))))
      (Packed53.rangeSplit 484
        (Packed53.rangeSplit 482
          (Packed53.rangeSplit 481
            (Packed53.rangeOne case6NBound_480_ok)
            (Packed53.rangeOne case6NBound_481_ok))
          (Packed53.rangeSplit 483
            (Packed53.rangeOne case6NBound_482_ok)
            (Packed53.rangeOne case6NBound_483_ok)))
        (Packed53.rangeSplit 486
          (Packed53.rangeSplit 485
            (Packed53.rangeOne case6NBound_484_ok)
            (Packed53.rangeOne case6NBound_485_ok))
          (Packed53.rangeSplit 487
            (Packed53.rangeOne case6NBound_486_ok)
            (Packed53.rangeSplit 488
              (Packed53.rangeOne case6NBound_487_ok)
              (Packed53.rangeOne case6NBound_488_ok))))))
    (Packed53.rangeSplit 497
      (Packed53.rangeSplit 493
        (Packed53.rangeSplit 491
          (Packed53.rangeSplit 490
            (Packed53.rangeOne case6NBound_489_ok)
            (Packed53.rangeOne case6NBound_490_ok))
          (Packed53.rangeSplit 492
            (Packed53.rangeOne case6NBound_491_ok)
            (Packed53.rangeOne case6NBound_492_ok)))
        (Packed53.rangeSplit 495
          (Packed53.rangeSplit 494
            (Packed53.rangeOne case6NBound_493_ok)
            (Packed53.rangeOne case6NBound_494_ok))
          (Packed53.rangeSplit 496
            (Packed53.rangeOne case6NBound_495_ok)
            (Packed53.rangeOne case6NBound_496_ok))))
      (Packed53.rangeSplit 501
        (Packed53.rangeSplit 499
          (Packed53.rangeSplit 498
            (Packed53.rangeOne case6NBound_497_ok)
            (Packed53.rangeOne case6NBound_498_ok))
          (Packed53.rangeSplit 500
            (Packed53.rangeOne case6NBound_499_ok)
            (Packed53.rangeOne case6NBound_500_ok)))
        (Packed53.rangeSplit 503
          (Packed53.rangeSplit 502
            (Packed53.rangeOne case6NBound_501_ok)
            (Packed53.rangeOne case6NBound_502_ok))
          (Packed53.rangeSplit 504
            (Packed53.rangeOne case6NBound_503_ok)
            (Packed53.rangeSplit 505
              (Packed53.rangeOne case6NBound_504_ok)
              (Packed53.rangeOne case6NBound_505_ok)))))))

theorem case6MRow_bind_c11 (i : ℕ) (h1 : 472 ≤ i) (h2 : i < 506) :
    case6MRows_11.getD (i - 472) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 489
    (Packed53.rangeSplit 480
      (Packed53.rangeSplit 476
        (Packed53.rangeSplit 474
          (Packed53.rangeSplit 473
            (Packed53.rangeOne case6MRow_472_bind)
            (Packed53.rangeOne case6MRow_473_bind))
          (Packed53.rangeSplit 475
            (Packed53.rangeOne case6MRow_474_bind)
            (Packed53.rangeOne case6MRow_475_bind)))
        (Packed53.rangeSplit 478
          (Packed53.rangeSplit 477
            (Packed53.rangeOne case6MRow_476_bind)
            (Packed53.rangeOne case6MRow_477_bind))
          (Packed53.rangeSplit 479
            (Packed53.rangeOne case6MRow_478_bind)
            (Packed53.rangeOne case6MRow_479_bind))))
      (Packed53.rangeSplit 484
        (Packed53.rangeSplit 482
          (Packed53.rangeSplit 481
            (Packed53.rangeOne case6MRow_480_bind)
            (Packed53.rangeOne case6MRow_481_bind))
          (Packed53.rangeSplit 483
            (Packed53.rangeOne case6MRow_482_bind)
            (Packed53.rangeOne case6MRow_483_bind)))
        (Packed53.rangeSplit 486
          (Packed53.rangeSplit 485
            (Packed53.rangeOne case6MRow_484_bind)
            (Packed53.rangeOne case6MRow_485_bind))
          (Packed53.rangeSplit 487
            (Packed53.rangeOne case6MRow_486_bind)
            (Packed53.rangeSplit 488
              (Packed53.rangeOne case6MRow_487_bind)
              (Packed53.rangeOne case6MRow_488_bind))))))
    (Packed53.rangeSplit 497
      (Packed53.rangeSplit 493
        (Packed53.rangeSplit 491
          (Packed53.rangeSplit 490
            (Packed53.rangeOne case6MRow_489_bind)
            (Packed53.rangeOne case6MRow_490_bind))
          (Packed53.rangeSplit 492
            (Packed53.rangeOne case6MRow_491_bind)
            (Packed53.rangeOne case6MRow_492_bind)))
        (Packed53.rangeSplit 495
          (Packed53.rangeSplit 494
            (Packed53.rangeOne case6MRow_493_bind)
            (Packed53.rangeOne case6MRow_494_bind))
          (Packed53.rangeSplit 496
            (Packed53.rangeOne case6MRow_495_bind)
            (Packed53.rangeOne case6MRow_496_bind))))
      (Packed53.rangeSplit 501
        (Packed53.rangeSplit 499
          (Packed53.rangeSplit 498
            (Packed53.rangeOne case6MRow_497_bind)
            (Packed53.rangeOne case6MRow_498_bind))
          (Packed53.rangeSplit 500
            (Packed53.rangeOne case6MRow_499_bind)
            (Packed53.rangeOne case6MRow_500_bind)))
        (Packed53.rangeSplit 503
          (Packed53.rangeSplit 502
            (Packed53.rangeOne case6MRow_501_bind)
            (Packed53.rangeOne case6MRow_502_bind))
          (Packed53.rangeSplit 504
            (Packed53.rangeOne case6MRow_503_bind)
            (Packed53.rangeSplit 505
              (Packed53.rangeOne case6MRow_504_bind)
              (Packed53.rangeOne case6MRow_505_bind)))))))

theorem case6Row_ok_c11 (i : ℕ) (h1 : 472 ≤ i) (h2 : i < 506) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_11.getD (i - 472) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 489
    (Packed53.rangeSplit 480
      (Packed53.rangeSplit 476
        (Packed53.rangeSplit 474
          (Packed53.rangeSplit 473
            (Packed53.rangeOne case6Row_472_ok)
            (Packed53.rangeOne case6Row_473_ok))
          (Packed53.rangeSplit 475
            (Packed53.rangeOne case6Row_474_ok)
            (Packed53.rangeOne case6Row_475_ok)))
        (Packed53.rangeSplit 478
          (Packed53.rangeSplit 477
            (Packed53.rangeOne case6Row_476_ok)
            (Packed53.rangeOne case6Row_477_ok))
          (Packed53.rangeSplit 479
            (Packed53.rangeOne case6Row_478_ok)
            (Packed53.rangeOne case6Row_479_ok))))
      (Packed53.rangeSplit 484
        (Packed53.rangeSplit 482
          (Packed53.rangeSplit 481
            (Packed53.rangeOne case6Row_480_ok)
            (Packed53.rangeOne case6Row_481_ok))
          (Packed53.rangeSplit 483
            (Packed53.rangeOne case6Row_482_ok)
            (Packed53.rangeOne case6Row_483_ok)))
        (Packed53.rangeSplit 486
          (Packed53.rangeSplit 485
            (Packed53.rangeOne case6Row_484_ok)
            (Packed53.rangeOne case6Row_485_ok))
          (Packed53.rangeSplit 487
            (Packed53.rangeOne case6Row_486_ok)
            (Packed53.rangeSplit 488
              (Packed53.rangeOne case6Row_487_ok)
              (Packed53.rangeOne case6Row_488_ok))))))
    (Packed53.rangeSplit 497
      (Packed53.rangeSplit 493
        (Packed53.rangeSplit 491
          (Packed53.rangeSplit 490
            (Packed53.rangeOne case6Row_489_ok)
            (Packed53.rangeOne case6Row_490_ok))
          (Packed53.rangeSplit 492
            (Packed53.rangeOne case6Row_491_ok)
            (Packed53.rangeOne case6Row_492_ok)))
        (Packed53.rangeSplit 495
          (Packed53.rangeSplit 494
            (Packed53.rangeOne case6Row_493_ok)
            (Packed53.rangeOne case6Row_494_ok))
          (Packed53.rangeSplit 496
            (Packed53.rangeOne case6Row_495_ok)
            (Packed53.rangeOne case6Row_496_ok))))
      (Packed53.rangeSplit 501
        (Packed53.rangeSplit 499
          (Packed53.rangeSplit 498
            (Packed53.rangeOne case6Row_497_ok)
            (Packed53.rangeOne case6Row_498_ok))
          (Packed53.rangeSplit 500
            (Packed53.rangeOne case6Row_499_ok)
            (Packed53.rangeOne case6Row_500_ok)))
        (Packed53.rangeSplit 503
          (Packed53.rangeSplit 502
            (Packed53.rangeOne case6Row_501_ok)
            (Packed53.rangeOne case6Row_502_ok))
          (Packed53.rangeSplit 504
            (Packed53.rangeOne case6Row_503_ok)
            (Packed53.rangeSplit 505
              (Packed53.rangeOne case6Row_504_ok)
              (Packed53.rangeOne case6Row_505_ok)))))))

end Conjectures.Erdos.P931
