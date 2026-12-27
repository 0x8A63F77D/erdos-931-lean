module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_450 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 450 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_450_bind : case9MRow_450 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 450 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_450_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 450 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_450_ok : checkLimbsB 32 4294967296 1009 1919 450 0 (spComb 0 case9MRow_450 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_451 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 451 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_451_bind : case9MRow_451 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 451 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_451_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 451 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_451_ok : checkLimbsB 32 4294967296 1009 1919 451 0 (spComb 0 case9MRow_451 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_452 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 452 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_452_bind : case9MRow_452 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 452 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_452_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 452 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_452_ok : checkLimbsB 32 4294967296 1009 1919 452 0 (spComb 0 case9MRow_452 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_453 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 453 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_453_bind : case9MRow_453 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 453 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_453_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 453 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_453_ok : checkLimbsB 32 4294967296 1009 1919 453 0 (spComb 0 case9MRow_453 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_454 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 454 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_454_bind : case9MRow_454 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 454 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_454_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 454 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_454_ok : checkLimbsB 32 4294967296 1009 1919 454 0 (spComb 0 case9MRow_454 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_455 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 455 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_455_bind : case9MRow_455 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 455 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_455_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 455 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_455_ok : checkLimbsB 32 4294967296 1009 1919 455 0 (spComb 0 case9MRow_455 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_456 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 456 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_456_bind : case9MRow_456 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 456 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_456_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 456 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_456_ok : checkLimbsB 32 4294967296 1009 1919 456 0 (spComb 0 case9MRow_456 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_457 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 457 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_457_bind : case9MRow_457 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 457 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_457_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 457 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_457_ok : checkLimbsB 32 4294967296 1009 1919 457 0 (spComb 0 case9MRow_457 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_458 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 458 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_458_bind : case9MRow_458 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 458 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_458_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 458 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_458_ok : checkLimbsB 32 4294967296 1009 1919 458 0 (spComb 0 case9MRow_458 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_459 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 459 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_459_bind : case9MRow_459 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 459 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_459_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 459 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_459_ok : checkLimbsB 32 4294967296 1009 1919 459 0 (spComb 0 case9MRow_459 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_460 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 460 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_460_bind : case9MRow_460 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 460 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_460_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 460 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_460_ok : checkLimbsB 32 4294967296 1009 1919 460 0 (spComb 0 case9MRow_460 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_461 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 461 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_461_bind : case9MRow_461 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 461 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_461_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 461 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_461_ok : checkLimbsB 32 4294967296 1009 1919 461 0 (spComb 0 case9MRow_461 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_462 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 462 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_462_bind : case9MRow_462 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 462 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_462_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 462 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_462_ok : checkLimbsB 32 4294967296 1009 1919 462 0 (spComb 0 case9MRow_462 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_463 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 463 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_463_bind : case9MRow_463 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 463 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_463_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 463 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_463_ok : checkLimbsB 32 4294967296 1009 1919 463 0 (spComb 0 case9MRow_463 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_464 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_464_bind : case9MRow_464 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_464_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 464 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_464_ok : checkLimbsB 32 4294967296 1009 1919 464 0 (spComb 0 case9MRow_464 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_465 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_465_bind : case9MRow_465 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_465_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 465 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_465_ok : checkLimbsB 32 4294967296 1009 1919 465 0 (spComb 0 case9MRow_465 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_466 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_466_bind : case9MRow_466 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_466_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 466 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_466_ok : checkLimbsB 32 4294967296 1009 1919 466 0 (spComb 0 case9MRow_466 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_467 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_467_bind : case9MRow_467 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_467_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 467 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_467_ok : checkLimbsB 32 4294967296 1009 1919 467 0 (spComb 0 case9MRow_467 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_468 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_468_bind : case9MRow_468 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_468_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 468 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_468_ok : checkLimbsB 32 4294967296 1009 1919 468 0 (spComb 0 case9MRow_468 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_469 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_469_bind : case9MRow_469 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_469_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 469 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_469_ok : checkLimbsB 32 4294967296 1009 1919 469 0 (spComb 0 case9MRow_469 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_470 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_470_bind : case9MRow_470 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_470_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 470 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_470_ok : checkLimbsB 32 4294967296 1009 1919 470 0 (spComb 0 case9MRow_470 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_471 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_471_bind : case9MRow_471 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_471_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 471 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_471_ok : checkLimbsB 32 4294967296 1009 1919 471 0 (spComb 0 case9MRow_471 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_472 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_472_bind : case9MRow_472 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_472_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 472 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_472_ok : checkLimbsB 32 4294967296 1009 1919 472 0 (spComb 0 case9MRow_472 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_473 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_473_bind : case9MRow_473 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_473_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 473 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_473_ok : checkLimbsB 32 4294967296 1009 1919 473 0 (spComb 0 case9MRow_473 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_474 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_474_bind : case9MRow_474 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_474_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 474 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_474_ok : checkLimbsB 32 4294967296 1009 1919 474 0 (spComb 0 case9MRow_474 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_475 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_475_bind : case9MRow_475 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_475_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 475 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_475_ok : checkLimbsB 32 4294967296 1009 1919 475 0 (spComb 0 case9MRow_475 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_476 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_476_bind : case9MRow_476 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_476_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 476 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_476_ok : checkLimbsB 32 4294967296 1009 1919 476 0 (spComb 0 case9MRow_476 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_477 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_477_bind : case9MRow_477 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_477_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 477 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_477_ok : checkLimbsB 32 4294967296 1009 1919 477 0 (spComb 0 case9MRow_477 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_478 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_478_bind : case9MRow_478 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_478_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 478 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_478_ok : checkLimbsB 32 4294967296 1009 1919 478 0 (spComb 0 case9MRow_478 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_479 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_479_bind : case9MRow_479 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_479_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 479 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_479_ok : checkLimbsB 32 4294967296 1009 1919 479 0 (spComb 0 case9MRow_479 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_480 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_480_bind : case9MRow_480 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_480_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 480 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_480_ok : checkLimbsB 32 4294967296 1009 1919 480 0 (spComb 0 case9MRow_480 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_481 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_481_bind : case9MRow_481 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_481_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 481 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_481_ok : checkLimbsB 32 4294967296 1009 1919 481 0 (spComb 0 case9MRow_481 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_482 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_482_bind : case9MRow_482 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_482_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 482 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_482_ok : checkLimbsB 32 4294967296 1009 1919 482 0 (spComb 0 case9MRow_482 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_483 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_483_bind : case9MRow_483 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_483_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 483 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_483_ok : checkLimbsB 32 4294967296 1009 1919 483 0 (spComb 0 case9MRow_483 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_484 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_484_bind : case9MRow_484 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_484_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 484 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_484_ok : checkLimbsB 32 4294967296 1009 1919 484 0 (spComb 0 case9MRow_484 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_485 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_485_bind : case9MRow_485 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_485_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 485 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_485_ok : checkLimbsB 32 4294967296 1009 1919 485 0 (spComb 0 case9MRow_485 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_486 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_486_bind : case9MRow_486 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_486_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 486 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_486_ok : checkLimbsB 32 4294967296 1009 1919 486 0 (spComb 0 case9MRow_486 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_487 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_487_bind : case9MRow_487 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_487_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 487 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_487_ok : checkLimbsB 32 4294967296 1009 1919 487 0 (spComb 0 case9MRow_487 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_488 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_488_bind : case9MRow_488 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_488_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 488 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_488_ok : checkLimbsB 32 4294967296 1009 1919 488 0 (spComb 0 case9MRow_488 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
