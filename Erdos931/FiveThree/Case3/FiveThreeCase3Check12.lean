module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_464 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_464_bind : case3MRow_464 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_464_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 464 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_464_ok : checkLimbsB 32 4294967296 1009 1649 464 0 (spComb 0 case3MRow_464 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_465 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_465_bind : case3MRow_465 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_465_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 465 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_465_ok : checkLimbsB 32 4294967296 1009 1649 465 0 (spComb 0 case3MRow_465 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_466 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_466_bind : case3MRow_466 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_466_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 466 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_466_ok : checkLimbsB 32 4294967296 1009 1649 466 0 (spComb 0 case3MRow_466 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_467 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_467_bind : case3MRow_467 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_467_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 467 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_467_ok : checkLimbsB 32 4294967296 1009 1649 467 0 (spComb 0 case3MRow_467 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_468 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_468_bind : case3MRow_468 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_468_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 468 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_468_ok : checkLimbsB 32 4294967296 1009 1649 468 0 (spComb 0 case3MRow_468 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_469 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_469_bind : case3MRow_469 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_469_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 469 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_469_ok : checkLimbsB 32 4294967296 1009 1649 469 0 (spComb 0 case3MRow_469 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_470 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_470_bind : case3MRow_470 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_470_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 470 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_470_ok : checkLimbsB 32 4294967296 1009 1649 470 0 (spComb 0 case3MRow_470 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_471 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_471_bind : case3MRow_471 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_471_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 471 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_471_ok : checkLimbsB 32 4294967296 1009 1649 471 0 (spComb 0 case3MRow_471 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_472 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_472_bind : case3MRow_472 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_472_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 472 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_472_ok : checkLimbsB 32 4294967296 1009 1649 472 0 (spComb 0 case3MRow_472 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_473 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_473_bind : case3MRow_473 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_473_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 473 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_473_ok : checkLimbsB 32 4294967296 1009 1649 473 0 (spComb 0 case3MRow_473 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_474 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_474_bind : case3MRow_474 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_474_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 474 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_474_ok : checkLimbsB 32 4294967296 1009 1649 474 0 (spComb 0 case3MRow_474 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_475 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_475_bind : case3MRow_475 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_475_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 475 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_475_ok : checkLimbsB 32 4294967296 1009 1649 475 0 (spComb 0 case3MRow_475 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_476 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_476_bind : case3MRow_476 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_476_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 476 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_476_ok : checkLimbsB 32 4294967296 1009 1649 476 0 (spComb 0 case3MRow_476 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_477 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_477_bind : case3MRow_477 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_477_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 477 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_477_ok : checkLimbsB 32 4294967296 1009 1649 477 0 (spComb 0 case3MRow_477 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_478 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_478_bind : case3MRow_478 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_478_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 478 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_478_ok : checkLimbsB 32 4294967296 1009 1649 478 0 (spComb 0 case3MRow_478 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_479 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_479_bind : case3MRow_479 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_479_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 479 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_479_ok : checkLimbsB 32 4294967296 1009 1649 479 0 (spComb 0 case3MRow_479 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_480 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_480_bind : case3MRow_480 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_480_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 480 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_480_ok : checkLimbsB 32 4294967296 1009 1649 480 0 (spComb 0 case3MRow_480 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_481 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_481_bind : case3MRow_481 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_481_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 481 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_481_ok : checkLimbsB 32 4294967296 1009 1649 481 0 (spComb 0 case3MRow_481 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_482 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_482_bind : case3MRow_482 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_482_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 482 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_482_ok : checkLimbsB 32 4294967296 1009 1649 482 0 (spComb 0 case3MRow_482 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_483 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_483_bind : case3MRow_483 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_483_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 483 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_483_ok : checkLimbsB 32 4294967296 1009 1649 483 0 (spComb 0 case3MRow_483 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_484 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_484_bind : case3MRow_484 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_484_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 484 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_484_ok : checkLimbsB 32 4294967296 1009 1649 484 0 (spComb 0 case3MRow_484 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_485 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_485_bind : case3MRow_485 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_485_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 485 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_485_ok : checkLimbsB 32 4294967296 1009 1649 485 0 (spComb 0 case3MRow_485 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_486 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_486_bind : case3MRow_486 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_486_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 486 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_486_ok : checkLimbsB 32 4294967296 1009 1649 486 0 (spComb 0 case3MRow_486 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_487 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_487_bind : case3MRow_487 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_487_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 487 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_487_ok : checkLimbsB 32 4294967296 1009 1649 487 0 (spComb 0 case3MRow_487 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_488 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_488_bind : case3MRow_488 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_488_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 488 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_488_ok : checkLimbsB 32 4294967296 1009 1649 488 0 (spComb 0 case3MRow_488 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_489 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_489_bind : case3MRow_489 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_489_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 489 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_489_ok : checkLimbsB 32 4294967296 1009 1649 489 0 (spComb 0 case3MRow_489 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_490 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_490_bind : case3MRow_490 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_490_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 490 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_490_ok : checkLimbsB 32 4294967296 1009 1649 490 0 (spComb 0 case3MRow_490 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_491 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_491_bind : case3MRow_491 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_491_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 491 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_491_ok : checkLimbsB 32 4294967296 1009 1649 491 0 (spComb 0 case3MRow_491 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_492 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_492_bind : case3MRow_492 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_492_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 492 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_492_ok : checkLimbsB 32 4294967296 1009 1649 492 0 (spComb 0 case3MRow_492 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_493 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_493_bind : case3MRow_493 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_493_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 493 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_493_ok : checkLimbsB 32 4294967296 1009 1649 493 0 (spComb 0 case3MRow_493 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_494 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_494_bind : case3MRow_494 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_494_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 494 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_494_ok : checkLimbsB 32 4294967296 1009 1649 494 0 (spComb 0 case3MRow_494 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_495 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_495_bind : case3MRow_495 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_495_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 495 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_495_ok : checkLimbsB 32 4294967296 1009 1649 495 0 (spComb 0 case3MRow_495 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_496 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_496_bind : case3MRow_496 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_496_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 496 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_496_ok : checkLimbsB 32 4294967296 1009 1649 496 0 (spComb 0 case3MRow_496 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_497 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_497_bind : case3MRow_497 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_497_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 497 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_497_ok : checkLimbsB 32 4294967296 1009 1649 497 0 (spComb 0 case3MRow_497 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_498 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_498_bind : case3MRow_498 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_498_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 498 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_498_ok : checkLimbsB 32 4294967296 1009 1649 498 0 (spComb 0 case3MRow_498 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_499 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_499_bind : case3MRow_499 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_499_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 499 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_499_ok : checkLimbsB 32 4294967296 1009 1649 499 0 (spComb 0 case3MRow_499 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_500 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_500_bind : case3MRow_500 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_500_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 500 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_500_ok : checkLimbsB 32 4294967296 1009 1649 500 0 (spComb 0 case3MRow_500 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_501 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_501_bind : case3MRow_501 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_501_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 501 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_501_ok : checkLimbsB 32 4294967296 1009 1649 501 0 (spComb 0 case3MRow_501 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_502 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_502_bind : case3MRow_502 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_502_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 502 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_502_ok : checkLimbsB 32 4294967296 1009 1649 502 0 (spComb 0 case3MRow_502 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_503 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_503_bind : case3MRow_503 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_503_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 503 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_503_ok : checkLimbsB 32 4294967296 1009 1649 503 0 (spComb 0 case3MRow_503 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_504 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_504_bind : case3MRow_504 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_504_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 504 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_504_ok : checkLimbsB 32 4294967296 1009 1649 504 0 (spComb 0 case3MRow_504 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_505 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_505_bind : case3MRow_505 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_505_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 505 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_505_ok : checkLimbsB 32 4294967296 1009 1649 505 0 (spComb 0 case3MRow_505 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_506 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_506_bind : case3MRow_506 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_506_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 506 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_506_ok : checkLimbsB 32 4294967296 1009 1649 506 0 (spComb 0 case3MRow_506 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_507 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_507_bind : case3MRow_507 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_507_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 507 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_507_ok : checkLimbsB 32 4294967296 1009 1649 507 0 (spComb 0 case3MRow_507 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_508 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_508_bind : case3MRow_508 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_508_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 508 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_508_ok : checkLimbsB 32 4294967296 1009 1649 508 0 (spComb 0 case3MRow_508 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_12 : List (List ℕ) := [
  case3MRow_464, case3MRow_465, case3MRow_466, case3MRow_467, case3MRow_468, case3MRow_469, case3MRow_470, case3MRow_471,
  case3MRow_472, case3MRow_473, case3MRow_474, case3MRow_475, case3MRow_476, case3MRow_477, case3MRow_478, case3MRow_479,
  case3MRow_480, case3MRow_481, case3MRow_482, case3MRow_483, case3MRow_484, case3MRow_485, case3MRow_486, case3MRow_487,
  case3MRow_488, case3MRow_489, case3MRow_490, case3MRow_491, case3MRow_492, case3MRow_493, case3MRow_494, case3MRow_495,
  case3MRow_496, case3MRow_497, case3MRow_498, case3MRow_499, case3MRow_500, case3MRow_501, case3MRow_502, case3MRow_503,
  case3MRow_504, case3MRow_505, case3MRow_506, case3MRow_507, case3MRow_508
]
theorem case3MRows_12_len : case3MRows_12.length = 45 := by simp only [case3MRows_12, List.length_cons, List.length_nil]

theorem case3NBound_c12 (i : ℕ) (h1 : 464 ≤ i) (h2 : i < 509) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 486
    (Packed53.rangeSplit 475
      (Packed53.rangeSplit 469
        (Packed53.rangeSplit 466
          (Packed53.rangeSplit 465
            (Packed53.rangeOne case3NBound_464_ok)
            (Packed53.rangeOne case3NBound_465_ok))
          (Packed53.rangeSplit 467
            (Packed53.rangeOne case3NBound_466_ok)
            (Packed53.rangeSplit 468
              (Packed53.rangeOne case3NBound_467_ok)
              (Packed53.rangeOne case3NBound_468_ok))))
        (Packed53.rangeSplit 472
          (Packed53.rangeSplit 470
            (Packed53.rangeOne case3NBound_469_ok)
            (Packed53.rangeSplit 471
              (Packed53.rangeOne case3NBound_470_ok)
              (Packed53.rangeOne case3NBound_471_ok)))
          (Packed53.rangeSplit 473
            (Packed53.rangeOne case3NBound_472_ok)
            (Packed53.rangeSplit 474
              (Packed53.rangeOne case3NBound_473_ok)
              (Packed53.rangeOne case3NBound_474_ok)))))
      (Packed53.rangeSplit 480
        (Packed53.rangeSplit 477
          (Packed53.rangeSplit 476
            (Packed53.rangeOne case3NBound_475_ok)
            (Packed53.rangeOne case3NBound_476_ok))
          (Packed53.rangeSplit 478
            (Packed53.rangeOne case3NBound_477_ok)
            (Packed53.rangeSplit 479
              (Packed53.rangeOne case3NBound_478_ok)
              (Packed53.rangeOne case3NBound_479_ok))))
        (Packed53.rangeSplit 483
          (Packed53.rangeSplit 481
            (Packed53.rangeOne case3NBound_480_ok)
            (Packed53.rangeSplit 482
              (Packed53.rangeOne case3NBound_481_ok)
              (Packed53.rangeOne case3NBound_482_ok)))
          (Packed53.rangeSplit 484
            (Packed53.rangeOne case3NBound_483_ok)
            (Packed53.rangeSplit 485
              (Packed53.rangeOne case3NBound_484_ok)
              (Packed53.rangeOne case3NBound_485_ok))))))
    (Packed53.rangeSplit 497
      (Packed53.rangeSplit 491
        (Packed53.rangeSplit 488
          (Packed53.rangeSplit 487
            (Packed53.rangeOne case3NBound_486_ok)
            (Packed53.rangeOne case3NBound_487_ok))
          (Packed53.rangeSplit 489
            (Packed53.rangeOne case3NBound_488_ok)
            (Packed53.rangeSplit 490
              (Packed53.rangeOne case3NBound_489_ok)
              (Packed53.rangeOne case3NBound_490_ok))))
        (Packed53.rangeSplit 494
          (Packed53.rangeSplit 492
            (Packed53.rangeOne case3NBound_491_ok)
            (Packed53.rangeSplit 493
              (Packed53.rangeOne case3NBound_492_ok)
              (Packed53.rangeOne case3NBound_493_ok)))
          (Packed53.rangeSplit 495
            (Packed53.rangeOne case3NBound_494_ok)
            (Packed53.rangeSplit 496
              (Packed53.rangeOne case3NBound_495_ok)
              (Packed53.rangeOne case3NBound_496_ok)))))
      (Packed53.rangeSplit 503
        (Packed53.rangeSplit 500
          (Packed53.rangeSplit 498
            (Packed53.rangeOne case3NBound_497_ok)
            (Packed53.rangeSplit 499
              (Packed53.rangeOne case3NBound_498_ok)
              (Packed53.rangeOne case3NBound_499_ok)))
          (Packed53.rangeSplit 501
            (Packed53.rangeOne case3NBound_500_ok)
            (Packed53.rangeSplit 502
              (Packed53.rangeOne case3NBound_501_ok)
              (Packed53.rangeOne case3NBound_502_ok))))
        (Packed53.rangeSplit 506
          (Packed53.rangeSplit 504
            (Packed53.rangeOne case3NBound_503_ok)
            (Packed53.rangeSplit 505
              (Packed53.rangeOne case3NBound_504_ok)
              (Packed53.rangeOne case3NBound_505_ok)))
          (Packed53.rangeSplit 507
            (Packed53.rangeOne case3NBound_506_ok)
            (Packed53.rangeSplit 508
              (Packed53.rangeOne case3NBound_507_ok)
              (Packed53.rangeOne case3NBound_508_ok)))))))

theorem case3MRow_bind_c12 (i : ℕ) (h1 : 464 ≤ i) (h2 : i < 509) :
    case3MRows_12.getD (i - 464) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 486
    (Packed53.rangeSplit 475
      (Packed53.rangeSplit 469
        (Packed53.rangeSplit 466
          (Packed53.rangeSplit 465
            (Packed53.rangeOne case3MRow_464_bind)
            (Packed53.rangeOne case3MRow_465_bind))
          (Packed53.rangeSplit 467
            (Packed53.rangeOne case3MRow_466_bind)
            (Packed53.rangeSplit 468
              (Packed53.rangeOne case3MRow_467_bind)
              (Packed53.rangeOne case3MRow_468_bind))))
        (Packed53.rangeSplit 472
          (Packed53.rangeSplit 470
            (Packed53.rangeOne case3MRow_469_bind)
            (Packed53.rangeSplit 471
              (Packed53.rangeOne case3MRow_470_bind)
              (Packed53.rangeOne case3MRow_471_bind)))
          (Packed53.rangeSplit 473
            (Packed53.rangeOne case3MRow_472_bind)
            (Packed53.rangeSplit 474
              (Packed53.rangeOne case3MRow_473_bind)
              (Packed53.rangeOne case3MRow_474_bind)))))
      (Packed53.rangeSplit 480
        (Packed53.rangeSplit 477
          (Packed53.rangeSplit 476
            (Packed53.rangeOne case3MRow_475_bind)
            (Packed53.rangeOne case3MRow_476_bind))
          (Packed53.rangeSplit 478
            (Packed53.rangeOne case3MRow_477_bind)
            (Packed53.rangeSplit 479
              (Packed53.rangeOne case3MRow_478_bind)
              (Packed53.rangeOne case3MRow_479_bind))))
        (Packed53.rangeSplit 483
          (Packed53.rangeSplit 481
            (Packed53.rangeOne case3MRow_480_bind)
            (Packed53.rangeSplit 482
              (Packed53.rangeOne case3MRow_481_bind)
              (Packed53.rangeOne case3MRow_482_bind)))
          (Packed53.rangeSplit 484
            (Packed53.rangeOne case3MRow_483_bind)
            (Packed53.rangeSplit 485
              (Packed53.rangeOne case3MRow_484_bind)
              (Packed53.rangeOne case3MRow_485_bind))))))
    (Packed53.rangeSplit 497
      (Packed53.rangeSplit 491
        (Packed53.rangeSplit 488
          (Packed53.rangeSplit 487
            (Packed53.rangeOne case3MRow_486_bind)
            (Packed53.rangeOne case3MRow_487_bind))
          (Packed53.rangeSplit 489
            (Packed53.rangeOne case3MRow_488_bind)
            (Packed53.rangeSplit 490
              (Packed53.rangeOne case3MRow_489_bind)
              (Packed53.rangeOne case3MRow_490_bind))))
        (Packed53.rangeSplit 494
          (Packed53.rangeSplit 492
            (Packed53.rangeOne case3MRow_491_bind)
            (Packed53.rangeSplit 493
              (Packed53.rangeOne case3MRow_492_bind)
              (Packed53.rangeOne case3MRow_493_bind)))
          (Packed53.rangeSplit 495
            (Packed53.rangeOne case3MRow_494_bind)
            (Packed53.rangeSplit 496
              (Packed53.rangeOne case3MRow_495_bind)
              (Packed53.rangeOne case3MRow_496_bind)))))
      (Packed53.rangeSplit 503
        (Packed53.rangeSplit 500
          (Packed53.rangeSplit 498
            (Packed53.rangeOne case3MRow_497_bind)
            (Packed53.rangeSplit 499
              (Packed53.rangeOne case3MRow_498_bind)
              (Packed53.rangeOne case3MRow_499_bind)))
          (Packed53.rangeSplit 501
            (Packed53.rangeOne case3MRow_500_bind)
            (Packed53.rangeSplit 502
              (Packed53.rangeOne case3MRow_501_bind)
              (Packed53.rangeOne case3MRow_502_bind))))
        (Packed53.rangeSplit 506
          (Packed53.rangeSplit 504
            (Packed53.rangeOne case3MRow_503_bind)
            (Packed53.rangeSplit 505
              (Packed53.rangeOne case3MRow_504_bind)
              (Packed53.rangeOne case3MRow_505_bind)))
          (Packed53.rangeSplit 507
            (Packed53.rangeOne case3MRow_506_bind)
            (Packed53.rangeSplit 508
              (Packed53.rangeOne case3MRow_507_bind)
              (Packed53.rangeOne case3MRow_508_bind)))))))

theorem case3Row_ok_c12 (i : ℕ) (h1 : 464 ≤ i) (h2 : i < 509) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_12.getD (i - 464) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 486
    (Packed53.rangeSplit 475
      (Packed53.rangeSplit 469
        (Packed53.rangeSplit 466
          (Packed53.rangeSplit 465
            (Packed53.rangeOne case3Row_464_ok)
            (Packed53.rangeOne case3Row_465_ok))
          (Packed53.rangeSplit 467
            (Packed53.rangeOne case3Row_466_ok)
            (Packed53.rangeSplit 468
              (Packed53.rangeOne case3Row_467_ok)
              (Packed53.rangeOne case3Row_468_ok))))
        (Packed53.rangeSplit 472
          (Packed53.rangeSplit 470
            (Packed53.rangeOne case3Row_469_ok)
            (Packed53.rangeSplit 471
              (Packed53.rangeOne case3Row_470_ok)
              (Packed53.rangeOne case3Row_471_ok)))
          (Packed53.rangeSplit 473
            (Packed53.rangeOne case3Row_472_ok)
            (Packed53.rangeSplit 474
              (Packed53.rangeOne case3Row_473_ok)
              (Packed53.rangeOne case3Row_474_ok)))))
      (Packed53.rangeSplit 480
        (Packed53.rangeSplit 477
          (Packed53.rangeSplit 476
            (Packed53.rangeOne case3Row_475_ok)
            (Packed53.rangeOne case3Row_476_ok))
          (Packed53.rangeSplit 478
            (Packed53.rangeOne case3Row_477_ok)
            (Packed53.rangeSplit 479
              (Packed53.rangeOne case3Row_478_ok)
              (Packed53.rangeOne case3Row_479_ok))))
        (Packed53.rangeSplit 483
          (Packed53.rangeSplit 481
            (Packed53.rangeOne case3Row_480_ok)
            (Packed53.rangeSplit 482
              (Packed53.rangeOne case3Row_481_ok)
              (Packed53.rangeOne case3Row_482_ok)))
          (Packed53.rangeSplit 484
            (Packed53.rangeOne case3Row_483_ok)
            (Packed53.rangeSplit 485
              (Packed53.rangeOne case3Row_484_ok)
              (Packed53.rangeOne case3Row_485_ok))))))
    (Packed53.rangeSplit 497
      (Packed53.rangeSplit 491
        (Packed53.rangeSplit 488
          (Packed53.rangeSplit 487
            (Packed53.rangeOne case3Row_486_ok)
            (Packed53.rangeOne case3Row_487_ok))
          (Packed53.rangeSplit 489
            (Packed53.rangeOne case3Row_488_ok)
            (Packed53.rangeSplit 490
              (Packed53.rangeOne case3Row_489_ok)
              (Packed53.rangeOne case3Row_490_ok))))
        (Packed53.rangeSplit 494
          (Packed53.rangeSplit 492
            (Packed53.rangeOne case3Row_491_ok)
            (Packed53.rangeSplit 493
              (Packed53.rangeOne case3Row_492_ok)
              (Packed53.rangeOne case3Row_493_ok)))
          (Packed53.rangeSplit 495
            (Packed53.rangeOne case3Row_494_ok)
            (Packed53.rangeSplit 496
              (Packed53.rangeOne case3Row_495_ok)
              (Packed53.rangeOne case3Row_496_ok)))))
      (Packed53.rangeSplit 503
        (Packed53.rangeSplit 500
          (Packed53.rangeSplit 498
            (Packed53.rangeOne case3Row_497_ok)
            (Packed53.rangeSplit 499
              (Packed53.rangeOne case3Row_498_ok)
              (Packed53.rangeOne case3Row_499_ok)))
          (Packed53.rangeSplit 501
            (Packed53.rangeOne case3Row_500_ok)
            (Packed53.rangeSplit 502
              (Packed53.rangeOne case3Row_501_ok)
              (Packed53.rangeOne case3Row_502_ok))))
        (Packed53.rangeSplit 506
          (Packed53.rangeSplit 504
            (Packed53.rangeOne case3Row_503_ok)
            (Packed53.rangeSplit 505
              (Packed53.rangeOne case3Row_504_ok)
              (Packed53.rangeOne case3Row_505_ok)))
          (Packed53.rangeSplit 507
            (Packed53.rangeOne case3Row_506_ok)
            (Packed53.rangeSplit 508
              (Packed53.rangeOne case3Row_507_ok)
              (Packed53.rangeOne case3Row_508_ok)))))))

end Conjectures.Erdos.P931
