module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case2.FiveThreeCase2NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case2MRow_460 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 460 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_460_bind : case2MRow_460 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 460 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_460_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 460 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_460_ok : checkLimbsB 32 4294967296 1009 1050 460 0 (spComb 0 case2MRow_460 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_461 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 461 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_461_bind : case2MRow_461 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 461 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_461_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 461 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_461_ok : checkLimbsB 32 4294967296 1009 1050 461 0 (spComb 0 case2MRow_461 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_462 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 462 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_462_bind : case2MRow_462 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 462 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_462_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 462 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_462_ok : checkLimbsB 32 4294967296 1009 1050 462 0 (spComb 0 case2MRow_462 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_463 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 463 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_463_bind : case2MRow_463 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 463 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_463_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 463 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_463_ok : checkLimbsB 32 4294967296 1009 1050 463 0 (spComb 0 case2MRow_463 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_464 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_464_bind : case2MRow_464 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_464_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 464 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_464_ok : checkLimbsB 32 4294967296 1009 1050 464 0 (spComb 0 case2MRow_464 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_465 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_465_bind : case2MRow_465 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_465_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 465 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_465_ok : checkLimbsB 32 4294967296 1009 1050 465 0 (spComb 0 case2MRow_465 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_466 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_466_bind : case2MRow_466 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_466_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 466 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_466_ok : checkLimbsB 32 4294967296 1009 1050 466 0 (spComb 0 case2MRow_466 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_467 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_467_bind : case2MRow_467 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_467_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 467 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_467_ok : checkLimbsB 32 4294967296 1009 1050 467 0 (spComb 0 case2MRow_467 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_468 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_468_bind : case2MRow_468 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_468_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 468 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_468_ok : checkLimbsB 32 4294967296 1009 1050 468 0 (spComb 0 case2MRow_468 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_469 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_469_bind : case2MRow_469 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_469_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 469 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_469_ok : checkLimbsB 32 4294967296 1009 1050 469 0 (spComb 0 case2MRow_469 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_470 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_470_bind : case2MRow_470 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_470_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 470 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_470_ok : checkLimbsB 32 4294967296 1009 1050 470 0 (spComb 0 case2MRow_470 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_471 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_471_bind : case2MRow_471 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_471_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 471 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_471_ok : checkLimbsB 32 4294967296 1009 1050 471 0 (spComb 0 case2MRow_471 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_472 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_472_bind : case2MRow_472 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_472_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 472 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_472_ok : checkLimbsB 32 4294967296 1009 1050 472 0 (spComb 0 case2MRow_472 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_473 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_473_bind : case2MRow_473 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_473_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 473 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_473_ok : checkLimbsB 32 4294967296 1009 1050 473 0 (spComb 0 case2MRow_473 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_474 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_474_bind : case2MRow_474 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_474_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 474 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_474_ok : checkLimbsB 32 4294967296 1009 1050 474 0 (spComb 0 case2MRow_474 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_475 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_475_bind : case2MRow_475 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_475_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 475 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_475_ok : checkLimbsB 32 4294967296 1009 1050 475 0 (spComb 0 case2MRow_475 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_476 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_476_bind : case2MRow_476 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_476_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 476 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_476_ok : checkLimbsB 32 4294967296 1009 1050 476 0 (spComb 0 case2MRow_476 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_477 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_477_bind : case2MRow_477 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_477_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 477 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_477_ok : checkLimbsB 32 4294967296 1009 1050 477 0 (spComb 0 case2MRow_477 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_478 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_478_bind : case2MRow_478 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_478_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 478 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_478_ok : checkLimbsB 32 4294967296 1009 1050 478 0 (spComb 0 case2MRow_478 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_479 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_479_bind : case2MRow_479 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_479_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 479 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_479_ok : checkLimbsB 32 4294967296 1009 1050 479 0 (spComb 0 case2MRow_479 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_480 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_480_bind : case2MRow_480 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_480_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 480 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_480_ok : checkLimbsB 32 4294967296 1009 1050 480 0 (spComb 0 case2MRow_480 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_481 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_481_bind : case2MRow_481 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_481_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 481 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_481_ok : checkLimbsB 32 4294967296 1009 1050 481 0 (spComb 0 case2MRow_481 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_482 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_482_bind : case2MRow_482 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_482_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 482 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_482_ok : checkLimbsB 32 4294967296 1009 1050 482 0 (spComb 0 case2MRow_482 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_483 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_483_bind : case2MRow_483 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_483_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 483 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_483_ok : checkLimbsB 32 4294967296 1009 1050 483 0 (spComb 0 case2MRow_483 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_484 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_484_bind : case2MRow_484 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_484_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 484 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_484_ok : checkLimbsB 32 4294967296 1009 1050 484 0 (spComb 0 case2MRow_484 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_485 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_485_bind : case2MRow_485 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_485_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 485 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_485_ok : checkLimbsB 32 4294967296 1009 1050 485 0 (spComb 0 case2MRow_485 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_486 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_486_bind : case2MRow_486 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_486_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 486 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_486_ok : checkLimbsB 32 4294967296 1009 1050 486 0 (spComb 0 case2MRow_486 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_487 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_487_bind : case2MRow_487 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_487_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 487 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_487_ok : checkLimbsB 32 4294967296 1009 1050 487 0 (spComb 0 case2MRow_487 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_488 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_488_bind : case2MRow_488 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_488_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 488 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_488_ok : checkLimbsB 32 4294967296 1009 1050 488 0 (spComb 0 case2MRow_488 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_489 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_489_bind : case2MRow_489 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_489_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 489 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_489_ok : checkLimbsB 32 4294967296 1009 1050 489 0 (spComb 0 case2MRow_489 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_490 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_490_bind : case2MRow_490 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_490_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 490 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_490_ok : checkLimbsB 32 4294967296 1009 1050 490 0 (spComb 0 case2MRow_490 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_491 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_491_bind : case2MRow_491 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_491_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 491 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_491_ok : checkLimbsB 32 4294967296 1009 1050 491 0 (spComb 0 case2MRow_491 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_492 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_492_bind : case2MRow_492 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_492_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 492 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_492_ok : checkLimbsB 32 4294967296 1009 1050 492 0 (spComb 0 case2MRow_492 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_493 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_493_bind : case2MRow_493 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_493_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 493 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_493_ok : checkLimbsB 32 4294967296 1009 1050 493 0 (spComb 0 case2MRow_493 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_494 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_494_bind : case2MRow_494 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_494_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 494 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_494_ok : checkLimbsB 32 4294967296 1009 1050 494 0 (spComb 0 case2MRow_494 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_495 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_495_bind : case2MRow_495 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_495_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 495 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_495_ok : checkLimbsB 32 4294967296 1009 1050 495 0 (spComb 0 case2MRow_495 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_496 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_496_bind : case2MRow_496 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_496_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 496 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_496_ok : checkLimbsB 32 4294967296 1009 1050 496 0 (spComb 0 case2MRow_496 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_497 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_497_bind : case2MRow_497 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_497_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 497 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_497_ok : checkLimbsB 32 4294967296 1009 1050 497 0 (spComb 0 case2MRow_497 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_498 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_498_bind : case2MRow_498 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_498_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 498 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_498_ok : checkLimbsB 32 4294967296 1009 1050 498 0 (spComb 0 case2MRow_498 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_499 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_499_bind : case2MRow_499 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_499_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 499 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_499_ok : checkLimbsB 32 4294967296 1009 1050 499 0 (spComb 0 case2MRow_499 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_500 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_500_bind : case2MRow_500 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_500_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 500 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_500_ok : checkLimbsB 32 4294967296 1009 1050 500 0 (spComb 0 case2MRow_500 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_501 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_501_bind : case2MRow_501 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_501_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 501 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_501_ok : checkLimbsB 32 4294967296 1009 1050 501 0 (spComb 0 case2MRow_501 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_502 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_502_bind : case2MRow_502 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_502_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 502 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_502_ok : checkLimbsB 32 4294967296 1009 1050 502 0 (spComb 0 case2MRow_502 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_503 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_503_bind : case2MRow_503 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_503_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 503 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_503_ok : checkLimbsB 32 4294967296 1009 1050 503 0 (spComb 0 case2MRow_503 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_504 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_504_bind : case2MRow_504 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_504_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 504 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_504_ok : checkLimbsB 32 4294967296 1009 1050 504 0 (spComb 0 case2MRow_504 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_505 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_505_bind : case2MRow_505 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_505_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 505 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_505_ok : checkLimbsB 32 4294967296 1009 1050 505 0 (spComb 0 case2MRow_505 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_506 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_506_bind : case2MRow_506 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_506_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 506 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_506_ok : checkLimbsB 32 4294967296 1009 1050 506 0 (spComb 0 case2MRow_506 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_507 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_507_bind : case2MRow_507 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_507_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 507 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_507_ok : checkLimbsB 32 4294967296 1009 1050 507 0 (spComb 0 case2MRow_507 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_508 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_508_bind : case2MRow_508 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_508_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 508 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_508_ok : checkLimbsB 32 4294967296 1009 1050 508 0 (spComb 0 case2MRow_508 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_509 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_509_bind : case2MRow_509 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_509_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 509 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_509_ok : checkLimbsB 32 4294967296 1009 1050 509 0 (spComb 0 case2MRow_509 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_510 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_510_bind : case2MRow_510 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_510_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 510 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_510_ok : checkLimbsB 32 4294967296 1009 1050 510 0 (spComb 0 case2MRow_510 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_511 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_511_bind : case2MRow_511 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_511_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 511 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_511_ok : checkLimbsB 32 4294967296 1009 1050 511 0 (spComb 0 case2MRow_511 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_512 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_512_bind : case2MRow_512 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_512_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 512 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_512_ok : checkLimbsB 32 4294967296 1009 1050 512 0 (spComb 0 case2MRow_512 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_513 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_513_bind : case2MRow_513 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_513_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 513 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_513_ok : checkLimbsB 32 4294967296 1009 1050 513 0 (spComb 0 case2MRow_513 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_514 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_514_bind : case2MRow_514 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_514_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 514 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_514_ok : checkLimbsB 32 4294967296 1009 1050 514 0 (spComb 0 case2MRow_514 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_515 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_515_bind : case2MRow_515 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_515_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 515 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_515_ok : checkLimbsB 32 4294967296 1009 1050 515 0 (spComb 0 case2MRow_515 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_516 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_516_bind : case2MRow_516 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_516_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 516 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_516_ok : checkLimbsB 32 4294967296 1009 1050 516 0 (spComb 0 case2MRow_516 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_517 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_517_bind : case2MRow_517 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_517_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 517 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_517_ok : checkLimbsB 32 4294967296 1009 1050 517 0 (spComb 0 case2MRow_517 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_518 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_518_bind : case2MRow_518 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_518_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 518 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_518_ok : checkLimbsB 32 4294967296 1009 1050 518 0 (spComb 0 case2MRow_518 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_519 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_519_bind : case2MRow_519 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_519_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 519 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_519_ok : checkLimbsB 32 4294967296 1009 1050 519 0 (spComb 0 case2MRow_519 case2NPacked) = true := case2Product (by decide +kernel)

end Conjectures.Erdos.P931
