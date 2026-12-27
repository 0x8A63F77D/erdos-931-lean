module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_469 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_469_bind : case5MRow_469 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_469_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 469 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_469_ok : checkLimbsB 32 4294967296 1009 1397 469 0 (spComb 0 case5MRow_469 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_470 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_470_bind : case5MRow_470 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_470_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 470 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_470_ok : checkLimbsB 32 4294967296 1009 1397 470 0 (spComb 0 case5MRow_470 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_471 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_471_bind : case5MRow_471 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_471_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 471 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_471_ok : checkLimbsB 32 4294967296 1009 1397 471 0 (spComb 0 case5MRow_471 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_472 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_472_bind : case5MRow_472 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_472_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 472 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_472_ok : checkLimbsB 32 4294967296 1009 1397 472 0 (spComb 0 case5MRow_472 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_473 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_473_bind : case5MRow_473 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_473_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 473 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_473_ok : checkLimbsB 32 4294967296 1009 1397 473 0 (spComb 0 case5MRow_473 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_474 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_474_bind : case5MRow_474 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_474_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 474 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_474_ok : checkLimbsB 32 4294967296 1009 1397 474 0 (spComb 0 case5MRow_474 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_475 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_475_bind : case5MRow_475 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_475_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 475 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_475_ok : checkLimbsB 32 4294967296 1009 1397 475 0 (spComb 0 case5MRow_475 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_476 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_476_bind : case5MRow_476 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_476_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 476 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_476_ok : checkLimbsB 32 4294967296 1009 1397 476 0 (spComb 0 case5MRow_476 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_477 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_477_bind : case5MRow_477 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_477_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 477 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_477_ok : checkLimbsB 32 4294967296 1009 1397 477 0 (spComb 0 case5MRow_477 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_478 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_478_bind : case5MRow_478 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_478_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 478 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_478_ok : checkLimbsB 32 4294967296 1009 1397 478 0 (spComb 0 case5MRow_478 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_479 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_479_bind : case5MRow_479 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_479_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 479 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_479_ok : checkLimbsB 32 4294967296 1009 1397 479 0 (spComb 0 case5MRow_479 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_480 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_480_bind : case5MRow_480 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_480_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 480 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_480_ok : checkLimbsB 32 4294967296 1009 1397 480 0 (spComb 0 case5MRow_480 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_481 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_481_bind : case5MRow_481 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_481_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 481 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_481_ok : checkLimbsB 32 4294967296 1009 1397 481 0 (spComb 0 case5MRow_481 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_482 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_482_bind : case5MRow_482 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_482_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 482 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_482_ok : checkLimbsB 32 4294967296 1009 1397 482 0 (spComb 0 case5MRow_482 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_483 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_483_bind : case5MRow_483 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_483_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 483 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_483_ok : checkLimbsB 32 4294967296 1009 1397 483 0 (spComb 0 case5MRow_483 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_484 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_484_bind : case5MRow_484 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_484_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 484 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_484_ok : checkLimbsB 32 4294967296 1009 1397 484 0 (spComb 0 case5MRow_484 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_485 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_485_bind : case5MRow_485 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_485_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 485 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_485_ok : checkLimbsB 32 4294967296 1009 1397 485 0 (spComb 0 case5MRow_485 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_486 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_486_bind : case5MRow_486 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_486_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 486 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_486_ok : checkLimbsB 32 4294967296 1009 1397 486 0 (spComb 0 case5MRow_486 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_487 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_487_bind : case5MRow_487 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_487_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 487 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_487_ok : checkLimbsB 32 4294967296 1009 1397 487 0 (spComb 0 case5MRow_487 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_488 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_488_bind : case5MRow_488 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_488_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 488 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_488_ok : checkLimbsB 32 4294967296 1009 1397 488 0 (spComb 0 case5MRow_488 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_489 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_489_bind : case5MRow_489 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_489_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 489 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_489_ok : checkLimbsB 32 4294967296 1009 1397 489 0 (spComb 0 case5MRow_489 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_490 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_490_bind : case5MRow_490 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_490_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 490 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_490_ok : checkLimbsB 32 4294967296 1009 1397 490 0 (spComb 0 case5MRow_490 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_491 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_491_bind : case5MRow_491 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_491_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 491 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_491_ok : checkLimbsB 32 4294967296 1009 1397 491 0 (spComb 0 case5MRow_491 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_492 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_492_bind : case5MRow_492 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_492_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 492 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_492_ok : checkLimbsB 32 4294967296 1009 1397 492 0 (spComb 0 case5MRow_492 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_493 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_493_bind : case5MRow_493 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_493_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 493 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_493_ok : checkLimbsB 32 4294967296 1009 1397 493 0 (spComb 0 case5MRow_493 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_494 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_494_bind : case5MRow_494 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_494_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 494 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_494_ok : checkLimbsB 32 4294967296 1009 1397 494 0 (spComb 0 case5MRow_494 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_495 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_495_bind : case5MRow_495 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_495_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 495 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_495_ok : checkLimbsB 32 4294967296 1009 1397 495 0 (spComb 0 case5MRow_495 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_496 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_496_bind : case5MRow_496 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_496_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 496 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_496_ok : checkLimbsB 32 4294967296 1009 1397 496 0 (spComb 0 case5MRow_496 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_497 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_497_bind : case5MRow_497 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_497_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 497 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_497_ok : checkLimbsB 32 4294967296 1009 1397 497 0 (spComb 0 case5MRow_497 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_498 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_498_bind : case5MRow_498 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_498_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 498 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_498_ok : checkLimbsB 32 4294967296 1009 1397 498 0 (spComb 0 case5MRow_498 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_499 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_499_bind : case5MRow_499 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_499_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 499 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_499_ok : checkLimbsB 32 4294967296 1009 1397 499 0 (spComb 0 case5MRow_499 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_500 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_500_bind : case5MRow_500 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_500_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 500 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_500_ok : checkLimbsB 32 4294967296 1009 1397 500 0 (spComb 0 case5MRow_500 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_501 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_501_bind : case5MRow_501 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_501_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 501 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_501_ok : checkLimbsB 32 4294967296 1009 1397 501 0 (spComb 0 case5MRow_501 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_502 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_502_bind : case5MRow_502 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_502_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 502 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_502_ok : checkLimbsB 32 4294967296 1009 1397 502 0 (spComb 0 case5MRow_502 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_503 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_503_bind : case5MRow_503 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_503_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 503 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_503_ok : checkLimbsB 32 4294967296 1009 1397 503 0 (spComb 0 case5MRow_503 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_504 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_504_bind : case5MRow_504 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_504_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 504 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_504_ok : checkLimbsB 32 4294967296 1009 1397 504 0 (spComb 0 case5MRow_504 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_505 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_505_bind : case5MRow_505 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_505_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 505 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_505_ok : checkLimbsB 32 4294967296 1009 1397 505 0 (spComb 0 case5MRow_505 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_506 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_506_bind : case5MRow_506 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_506_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 506 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_506_ok : checkLimbsB 32 4294967296 1009 1397 506 0 (spComb 0 case5MRow_506 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_507 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_507_bind : case5MRow_507 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_507_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 507 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_507_ok : checkLimbsB 32 4294967296 1009 1397 507 0 (spComb 0 case5MRow_507 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_508 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_508_bind : case5MRow_508 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_508_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 508 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_508_ok : checkLimbsB 32 4294967296 1009 1397 508 0 (spComb 0 case5MRow_508 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_509 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_509_bind : case5MRow_509 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_509_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 509 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_509_ok : checkLimbsB 32 4294967296 1009 1397 509 0 (spComb 0 case5MRow_509 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_510 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_510_bind : case5MRow_510 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_510_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 510 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_510_ok : checkLimbsB 32 4294967296 1009 1397 510 0 (spComb 0 case5MRow_510 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_511 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_511_bind : case5MRow_511 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_511_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 511 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_511_ok : checkLimbsB 32 4294967296 1009 1397 511 0 (spComb 0 case5MRow_511 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_512 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_512_bind : case5MRow_512 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_512_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 512 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_512_ok : checkLimbsB 32 4294967296 1009 1397 512 0 (spComb 0 case5MRow_512 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_513 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_513_bind : case5MRow_513 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_513_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 513 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_513_ok : checkLimbsB 32 4294967296 1009 1397 513 0 (spComb 0 case5MRow_513 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_514 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_514_bind : case5MRow_514 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_514_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 514 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_514_ok : checkLimbsB 32 4294967296 1009 1397 514 0 (spComb 0 case5MRow_514 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_515 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_515_bind : case5MRow_515 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_515_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 515 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_515_ok : checkLimbsB 32 4294967296 1009 1397 515 0 (spComb 0 case5MRow_515 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_516 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_516_bind : case5MRow_516 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_516_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 516 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_516_ok : checkLimbsB 32 4294967296 1009 1397 516 0 (spComb 0 case5MRow_516 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_517 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_517_bind : case5MRow_517 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_517_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 517 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_517_ok : checkLimbsB 32 4294967296 1009 1397 517 0 (spComb 0 case5MRow_517 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_518 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_518_bind : case5MRow_518 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_518_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 518 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_518_ok : checkLimbsB 32 4294967296 1009 1397 518 0 (spComb 0 case5MRow_518 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_10 : List (List ℕ) := [
  case5MRow_469, case5MRow_470, case5MRow_471, case5MRow_472, case5MRow_473, case5MRow_474, case5MRow_475, case5MRow_476,
  case5MRow_477, case5MRow_478, case5MRow_479, case5MRow_480, case5MRow_481, case5MRow_482, case5MRow_483, case5MRow_484,
  case5MRow_485, case5MRow_486, case5MRow_487, case5MRow_488, case5MRow_489, case5MRow_490, case5MRow_491, case5MRow_492,
  case5MRow_493, case5MRow_494, case5MRow_495, case5MRow_496, case5MRow_497, case5MRow_498, case5MRow_499, case5MRow_500,
  case5MRow_501, case5MRow_502, case5MRow_503, case5MRow_504, case5MRow_505, case5MRow_506, case5MRow_507, case5MRow_508,
  case5MRow_509, case5MRow_510, case5MRow_511, case5MRow_512, case5MRow_513, case5MRow_514, case5MRow_515, case5MRow_516,
  case5MRow_517, case5MRow_518
]
theorem case5MRows_10_len : case5MRows_10.length = 50 := by simp only [case5MRows_10, List.length_cons, List.length_nil]

theorem case5NBound_c10 (i : ℕ) (h1 : 469 ≤ i) (h2 : i < 519) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 494
    (Packed53.rangeSplit 481
      (Packed53.rangeSplit 475
        (Packed53.rangeSplit 472
          (Packed53.rangeSplit 470
            (Packed53.rangeOne case5NBound_469_ok)
            (Packed53.rangeSplit 471
              (Packed53.rangeOne case5NBound_470_ok)
              (Packed53.rangeOne case5NBound_471_ok)))
          (Packed53.rangeSplit 473
            (Packed53.rangeOne case5NBound_472_ok)
            (Packed53.rangeSplit 474
              (Packed53.rangeOne case5NBound_473_ok)
              (Packed53.rangeOne case5NBound_474_ok))))
        (Packed53.rangeSplit 478
          (Packed53.rangeSplit 476
            (Packed53.rangeOne case5NBound_475_ok)
            (Packed53.rangeSplit 477
              (Packed53.rangeOne case5NBound_476_ok)
              (Packed53.rangeOne case5NBound_477_ok)))
          (Packed53.rangeSplit 479
            (Packed53.rangeOne case5NBound_478_ok)
            (Packed53.rangeSplit 480
              (Packed53.rangeOne case5NBound_479_ok)
              (Packed53.rangeOne case5NBound_480_ok)))))
      (Packed53.rangeSplit 487
        (Packed53.rangeSplit 484
          (Packed53.rangeSplit 482
            (Packed53.rangeOne case5NBound_481_ok)
            (Packed53.rangeSplit 483
              (Packed53.rangeOne case5NBound_482_ok)
              (Packed53.rangeOne case5NBound_483_ok)))
          (Packed53.rangeSplit 485
            (Packed53.rangeOne case5NBound_484_ok)
            (Packed53.rangeSplit 486
              (Packed53.rangeOne case5NBound_485_ok)
              (Packed53.rangeOne case5NBound_486_ok))))
        (Packed53.rangeSplit 490
          (Packed53.rangeSplit 488
            (Packed53.rangeOne case5NBound_487_ok)
            (Packed53.rangeSplit 489
              (Packed53.rangeOne case5NBound_488_ok)
              (Packed53.rangeOne case5NBound_489_ok)))
          (Packed53.rangeSplit 492
            (Packed53.rangeSplit 491
              (Packed53.rangeOne case5NBound_490_ok)
              (Packed53.rangeOne case5NBound_491_ok))
            (Packed53.rangeSplit 493
              (Packed53.rangeOne case5NBound_492_ok)
              (Packed53.rangeOne case5NBound_493_ok))))))
    (Packed53.rangeSplit 506
      (Packed53.rangeSplit 500
        (Packed53.rangeSplit 497
          (Packed53.rangeSplit 495
            (Packed53.rangeOne case5NBound_494_ok)
            (Packed53.rangeSplit 496
              (Packed53.rangeOne case5NBound_495_ok)
              (Packed53.rangeOne case5NBound_496_ok)))
          (Packed53.rangeSplit 498
            (Packed53.rangeOne case5NBound_497_ok)
            (Packed53.rangeSplit 499
              (Packed53.rangeOne case5NBound_498_ok)
              (Packed53.rangeOne case5NBound_499_ok))))
        (Packed53.rangeSplit 503
          (Packed53.rangeSplit 501
            (Packed53.rangeOne case5NBound_500_ok)
            (Packed53.rangeSplit 502
              (Packed53.rangeOne case5NBound_501_ok)
              (Packed53.rangeOne case5NBound_502_ok)))
          (Packed53.rangeSplit 504
            (Packed53.rangeOne case5NBound_503_ok)
            (Packed53.rangeSplit 505
              (Packed53.rangeOne case5NBound_504_ok)
              (Packed53.rangeOne case5NBound_505_ok)))))
      (Packed53.rangeSplit 512
        (Packed53.rangeSplit 509
          (Packed53.rangeSplit 507
            (Packed53.rangeOne case5NBound_506_ok)
            (Packed53.rangeSplit 508
              (Packed53.rangeOne case5NBound_507_ok)
              (Packed53.rangeOne case5NBound_508_ok)))
          (Packed53.rangeSplit 510
            (Packed53.rangeOne case5NBound_509_ok)
            (Packed53.rangeSplit 511
              (Packed53.rangeOne case5NBound_510_ok)
              (Packed53.rangeOne case5NBound_511_ok))))
        (Packed53.rangeSplit 515
          (Packed53.rangeSplit 513
            (Packed53.rangeOne case5NBound_512_ok)
            (Packed53.rangeSplit 514
              (Packed53.rangeOne case5NBound_513_ok)
              (Packed53.rangeOne case5NBound_514_ok)))
          (Packed53.rangeSplit 517
            (Packed53.rangeSplit 516
              (Packed53.rangeOne case5NBound_515_ok)
              (Packed53.rangeOne case5NBound_516_ok))
            (Packed53.rangeSplit 518
              (Packed53.rangeOne case5NBound_517_ok)
              (Packed53.rangeOne case5NBound_518_ok)))))))

theorem case5MRow_bind_c10 (i : ℕ) (h1 : 469 ≤ i) (h2 : i < 519) :
    case5MRows_10.getD (i - 469) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 494
    (Packed53.rangeSplit 481
      (Packed53.rangeSplit 475
        (Packed53.rangeSplit 472
          (Packed53.rangeSplit 470
            (Packed53.rangeOne case5MRow_469_bind)
            (Packed53.rangeSplit 471
              (Packed53.rangeOne case5MRow_470_bind)
              (Packed53.rangeOne case5MRow_471_bind)))
          (Packed53.rangeSplit 473
            (Packed53.rangeOne case5MRow_472_bind)
            (Packed53.rangeSplit 474
              (Packed53.rangeOne case5MRow_473_bind)
              (Packed53.rangeOne case5MRow_474_bind))))
        (Packed53.rangeSplit 478
          (Packed53.rangeSplit 476
            (Packed53.rangeOne case5MRow_475_bind)
            (Packed53.rangeSplit 477
              (Packed53.rangeOne case5MRow_476_bind)
              (Packed53.rangeOne case5MRow_477_bind)))
          (Packed53.rangeSplit 479
            (Packed53.rangeOne case5MRow_478_bind)
            (Packed53.rangeSplit 480
              (Packed53.rangeOne case5MRow_479_bind)
              (Packed53.rangeOne case5MRow_480_bind)))))
      (Packed53.rangeSplit 487
        (Packed53.rangeSplit 484
          (Packed53.rangeSplit 482
            (Packed53.rangeOne case5MRow_481_bind)
            (Packed53.rangeSplit 483
              (Packed53.rangeOne case5MRow_482_bind)
              (Packed53.rangeOne case5MRow_483_bind)))
          (Packed53.rangeSplit 485
            (Packed53.rangeOne case5MRow_484_bind)
            (Packed53.rangeSplit 486
              (Packed53.rangeOne case5MRow_485_bind)
              (Packed53.rangeOne case5MRow_486_bind))))
        (Packed53.rangeSplit 490
          (Packed53.rangeSplit 488
            (Packed53.rangeOne case5MRow_487_bind)
            (Packed53.rangeSplit 489
              (Packed53.rangeOne case5MRow_488_bind)
              (Packed53.rangeOne case5MRow_489_bind)))
          (Packed53.rangeSplit 492
            (Packed53.rangeSplit 491
              (Packed53.rangeOne case5MRow_490_bind)
              (Packed53.rangeOne case5MRow_491_bind))
            (Packed53.rangeSplit 493
              (Packed53.rangeOne case5MRow_492_bind)
              (Packed53.rangeOne case5MRow_493_bind))))))
    (Packed53.rangeSplit 506
      (Packed53.rangeSplit 500
        (Packed53.rangeSplit 497
          (Packed53.rangeSplit 495
            (Packed53.rangeOne case5MRow_494_bind)
            (Packed53.rangeSplit 496
              (Packed53.rangeOne case5MRow_495_bind)
              (Packed53.rangeOne case5MRow_496_bind)))
          (Packed53.rangeSplit 498
            (Packed53.rangeOne case5MRow_497_bind)
            (Packed53.rangeSplit 499
              (Packed53.rangeOne case5MRow_498_bind)
              (Packed53.rangeOne case5MRow_499_bind))))
        (Packed53.rangeSplit 503
          (Packed53.rangeSplit 501
            (Packed53.rangeOne case5MRow_500_bind)
            (Packed53.rangeSplit 502
              (Packed53.rangeOne case5MRow_501_bind)
              (Packed53.rangeOne case5MRow_502_bind)))
          (Packed53.rangeSplit 504
            (Packed53.rangeOne case5MRow_503_bind)
            (Packed53.rangeSplit 505
              (Packed53.rangeOne case5MRow_504_bind)
              (Packed53.rangeOne case5MRow_505_bind)))))
      (Packed53.rangeSplit 512
        (Packed53.rangeSplit 509
          (Packed53.rangeSplit 507
            (Packed53.rangeOne case5MRow_506_bind)
            (Packed53.rangeSplit 508
              (Packed53.rangeOne case5MRow_507_bind)
              (Packed53.rangeOne case5MRow_508_bind)))
          (Packed53.rangeSplit 510
            (Packed53.rangeOne case5MRow_509_bind)
            (Packed53.rangeSplit 511
              (Packed53.rangeOne case5MRow_510_bind)
              (Packed53.rangeOne case5MRow_511_bind))))
        (Packed53.rangeSplit 515
          (Packed53.rangeSplit 513
            (Packed53.rangeOne case5MRow_512_bind)
            (Packed53.rangeSplit 514
              (Packed53.rangeOne case5MRow_513_bind)
              (Packed53.rangeOne case5MRow_514_bind)))
          (Packed53.rangeSplit 517
            (Packed53.rangeSplit 516
              (Packed53.rangeOne case5MRow_515_bind)
              (Packed53.rangeOne case5MRow_516_bind))
            (Packed53.rangeSplit 518
              (Packed53.rangeOne case5MRow_517_bind)
              (Packed53.rangeOne case5MRow_518_bind)))))))

theorem case5Row_ok_c10 (i : ℕ) (h1 : 469 ≤ i) (h2 : i < 519) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_10.getD (i - 469) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 494
    (Packed53.rangeSplit 481
      (Packed53.rangeSplit 475
        (Packed53.rangeSplit 472
          (Packed53.rangeSplit 470
            (Packed53.rangeOne case5Row_469_ok)
            (Packed53.rangeSplit 471
              (Packed53.rangeOne case5Row_470_ok)
              (Packed53.rangeOne case5Row_471_ok)))
          (Packed53.rangeSplit 473
            (Packed53.rangeOne case5Row_472_ok)
            (Packed53.rangeSplit 474
              (Packed53.rangeOne case5Row_473_ok)
              (Packed53.rangeOne case5Row_474_ok))))
        (Packed53.rangeSplit 478
          (Packed53.rangeSplit 476
            (Packed53.rangeOne case5Row_475_ok)
            (Packed53.rangeSplit 477
              (Packed53.rangeOne case5Row_476_ok)
              (Packed53.rangeOne case5Row_477_ok)))
          (Packed53.rangeSplit 479
            (Packed53.rangeOne case5Row_478_ok)
            (Packed53.rangeSplit 480
              (Packed53.rangeOne case5Row_479_ok)
              (Packed53.rangeOne case5Row_480_ok)))))
      (Packed53.rangeSplit 487
        (Packed53.rangeSplit 484
          (Packed53.rangeSplit 482
            (Packed53.rangeOne case5Row_481_ok)
            (Packed53.rangeSplit 483
              (Packed53.rangeOne case5Row_482_ok)
              (Packed53.rangeOne case5Row_483_ok)))
          (Packed53.rangeSplit 485
            (Packed53.rangeOne case5Row_484_ok)
            (Packed53.rangeSplit 486
              (Packed53.rangeOne case5Row_485_ok)
              (Packed53.rangeOne case5Row_486_ok))))
        (Packed53.rangeSplit 490
          (Packed53.rangeSplit 488
            (Packed53.rangeOne case5Row_487_ok)
            (Packed53.rangeSplit 489
              (Packed53.rangeOne case5Row_488_ok)
              (Packed53.rangeOne case5Row_489_ok)))
          (Packed53.rangeSplit 492
            (Packed53.rangeSplit 491
              (Packed53.rangeOne case5Row_490_ok)
              (Packed53.rangeOne case5Row_491_ok))
            (Packed53.rangeSplit 493
              (Packed53.rangeOne case5Row_492_ok)
              (Packed53.rangeOne case5Row_493_ok))))))
    (Packed53.rangeSplit 506
      (Packed53.rangeSplit 500
        (Packed53.rangeSplit 497
          (Packed53.rangeSplit 495
            (Packed53.rangeOne case5Row_494_ok)
            (Packed53.rangeSplit 496
              (Packed53.rangeOne case5Row_495_ok)
              (Packed53.rangeOne case5Row_496_ok)))
          (Packed53.rangeSplit 498
            (Packed53.rangeOne case5Row_497_ok)
            (Packed53.rangeSplit 499
              (Packed53.rangeOne case5Row_498_ok)
              (Packed53.rangeOne case5Row_499_ok))))
        (Packed53.rangeSplit 503
          (Packed53.rangeSplit 501
            (Packed53.rangeOne case5Row_500_ok)
            (Packed53.rangeSplit 502
              (Packed53.rangeOne case5Row_501_ok)
              (Packed53.rangeOne case5Row_502_ok)))
          (Packed53.rangeSplit 504
            (Packed53.rangeOne case5Row_503_ok)
            (Packed53.rangeSplit 505
              (Packed53.rangeOne case5Row_504_ok)
              (Packed53.rangeOne case5Row_505_ok)))))
      (Packed53.rangeSplit 512
        (Packed53.rangeSplit 509
          (Packed53.rangeSplit 507
            (Packed53.rangeOne case5Row_506_ok)
            (Packed53.rangeSplit 508
              (Packed53.rangeOne case5Row_507_ok)
              (Packed53.rangeOne case5Row_508_ok)))
          (Packed53.rangeSplit 510
            (Packed53.rangeOne case5Row_509_ok)
            (Packed53.rangeSplit 511
              (Packed53.rangeOne case5Row_510_ok)
              (Packed53.rangeOne case5Row_511_ok))))
        (Packed53.rangeSplit 515
          (Packed53.rangeSplit 513
            (Packed53.rangeOne case5Row_512_ok)
            (Packed53.rangeSplit 514
              (Packed53.rangeOne case5Row_513_ok)
              (Packed53.rangeOne case5Row_514_ok)))
          (Packed53.rangeSplit 517
            (Packed53.rangeSplit 516
              (Packed53.rangeOne case5Row_515_ok)
              (Packed53.rangeOne case5Row_516_ok))
            (Packed53.rangeSplit 518
              (Packed53.rangeOne case5Row_517_ok)
              (Packed53.rangeOne case5Row_518_ok)))))))

end Conjectures.Erdos.P931
