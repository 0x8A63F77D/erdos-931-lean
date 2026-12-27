module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case8.FiveThreeCase8NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case8MRow_434 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 434 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_434_bind : case8MRow_434 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 434 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_434_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 434 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_434_ok : checkLimbsB 32 4294967296 1009 1286 434 0 (spComb 0 case8MRow_434 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_435 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 435 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_435_bind : case8MRow_435 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 435 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_435_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 435 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_435_ok : checkLimbsB 32 4294967296 1009 1286 435 0 (spComb 0 case8MRow_435 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_436 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 436 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_436_bind : case8MRow_436 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 436 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_436_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 436 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_436_ok : checkLimbsB 32 4294967296 1009 1286 436 0 (spComb 0 case8MRow_436 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_437 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 437 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_437_bind : case8MRow_437 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 437 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_437_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 437 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_437_ok : checkLimbsB 32 4294967296 1009 1286 437 0 (spComb 0 case8MRow_437 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_438 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 438 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_438_bind : case8MRow_438 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 438 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_438_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 438 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_438_ok : checkLimbsB 32 4294967296 1009 1286 438 0 (spComb 0 case8MRow_438 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_439 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 439 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_439_bind : case8MRow_439 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 439 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_439_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 439 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_439_ok : checkLimbsB 32 4294967296 1009 1286 439 0 (spComb 0 case8MRow_439 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_440 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 440 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_440_bind : case8MRow_440 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 440 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_440_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 440 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_440_ok : checkLimbsB 32 4294967296 1009 1286 440 0 (spComb 0 case8MRow_440 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_441 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 441 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_441_bind : case8MRow_441 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 441 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_441_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 441 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_441_ok : checkLimbsB 32 4294967296 1009 1286 441 0 (spComb 0 case8MRow_441 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_442 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 442 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_442_bind : case8MRow_442 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 442 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_442_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 442 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_442_ok : checkLimbsB 32 4294967296 1009 1286 442 0 (spComb 0 case8MRow_442 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_443 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 443 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_443_bind : case8MRow_443 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 443 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_443_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 443 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_443_ok : checkLimbsB 32 4294967296 1009 1286 443 0 (spComb 0 case8MRow_443 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_444 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 444 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_444_bind : case8MRow_444 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 444 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_444_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 444 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_444_ok : checkLimbsB 32 4294967296 1009 1286 444 0 (spComb 0 case8MRow_444 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_445 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 445 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_445_bind : case8MRow_445 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 445 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_445_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 445 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_445_ok : checkLimbsB 32 4294967296 1009 1286 445 0 (spComb 0 case8MRow_445 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_446 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 446 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_446_bind : case8MRow_446 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 446 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_446_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 446 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_446_ok : checkLimbsB 32 4294967296 1009 1286 446 0 (spComb 0 case8MRow_446 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_447 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 447 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_447_bind : case8MRow_447 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 447 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_447_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 447 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_447_ok : checkLimbsB 32 4294967296 1009 1286 447 0 (spComb 0 case8MRow_447 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_448 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 448 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_448_bind : case8MRow_448 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 448 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_448_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 448 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_448_ok : checkLimbsB 32 4294967296 1009 1286 448 0 (spComb 0 case8MRow_448 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_449 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 449 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_449_bind : case8MRow_449 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 449 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_449_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 449 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_449_ok : checkLimbsB 32 4294967296 1009 1286 449 0 (spComb 0 case8MRow_449 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_450 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 450 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_450_bind : case8MRow_450 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 450 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_450_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 450 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_450_ok : checkLimbsB 32 4294967296 1009 1286 450 0 (spComb 0 case8MRow_450 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_451 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 451 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_451_bind : case8MRow_451 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 451 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_451_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 451 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_451_ok : checkLimbsB 32 4294967296 1009 1286 451 0 (spComb 0 case8MRow_451 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_452 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 452 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_452_bind : case8MRow_452 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 452 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_452_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 452 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_452_ok : checkLimbsB 32 4294967296 1009 1286 452 0 (spComb 0 case8MRow_452 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_453 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 453 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_453_bind : case8MRow_453 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 453 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_453_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 453 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_453_ok : checkLimbsB 32 4294967296 1009 1286 453 0 (spComb 0 case8MRow_453 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_454 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 454 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_454_bind : case8MRow_454 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 454 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_454_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 454 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_454_ok : checkLimbsB 32 4294967296 1009 1286 454 0 (spComb 0 case8MRow_454 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_455 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 455 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_455_bind : case8MRow_455 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 455 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_455_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 455 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_455_ok : checkLimbsB 32 4294967296 1009 1286 455 0 (spComb 0 case8MRow_455 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_456 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 456 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_456_bind : case8MRow_456 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 456 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_456_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 456 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_456_ok : checkLimbsB 32 4294967296 1009 1286 456 0 (spComb 0 case8MRow_456 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_457 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 457 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_457_bind : case8MRow_457 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 457 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_457_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 457 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_457_ok : checkLimbsB 32 4294967296 1009 1286 457 0 (spComb 0 case8MRow_457 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_458 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 458 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_458_bind : case8MRow_458 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 458 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_458_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 458 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_458_ok : checkLimbsB 32 4294967296 1009 1286 458 0 (spComb 0 case8MRow_458 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_459 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 459 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_459_bind : case8MRow_459 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 459 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_459_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 459 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_459_ok : checkLimbsB 32 4294967296 1009 1286 459 0 (spComb 0 case8MRow_459 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_460 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 460 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_460_bind : case8MRow_460 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 460 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_460_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 460 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_460_ok : checkLimbsB 32 4294967296 1009 1286 460 0 (spComb 0 case8MRow_460 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_461 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 461 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_461_bind : case8MRow_461 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 461 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_461_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 461 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_461_ok : checkLimbsB 32 4294967296 1009 1286 461 0 (spComb 0 case8MRow_461 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_462 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 462 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_462_bind : case8MRow_462 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 462 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_462_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 462 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_462_ok : checkLimbsB 32 4294967296 1009 1286 462 0 (spComb 0 case8MRow_462 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_463 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 463 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_463_bind : case8MRow_463 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 463 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_463_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 463 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_463_ok : checkLimbsB 32 4294967296 1009 1286 463 0 (spComb 0 case8MRow_463 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_464 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_464_bind : case8MRow_464 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_464_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 464 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_464_ok : checkLimbsB 32 4294967296 1009 1286 464 0 (spComb 0 case8MRow_464 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_465 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_465_bind : case8MRow_465 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_465_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 465 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_465_ok : checkLimbsB 32 4294967296 1009 1286 465 0 (spComb 0 case8MRow_465 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_466 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_466_bind : case8MRow_466 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_466_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 466 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_466_ok : checkLimbsB 32 4294967296 1009 1286 466 0 (spComb 0 case8MRow_466 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_467 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_467_bind : case8MRow_467 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_467_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 467 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_467_ok : checkLimbsB 32 4294967296 1009 1286 467 0 (spComb 0 case8MRow_467 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_468 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_468_bind : case8MRow_468 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_468_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 468 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_468_ok : checkLimbsB 32 4294967296 1009 1286 468 0 (spComb 0 case8MRow_468 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_469 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_469_bind : case8MRow_469 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_469_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 469 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_469_ok : checkLimbsB 32 4294967296 1009 1286 469 0 (spComb 0 case8MRow_469 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_470 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_470_bind : case8MRow_470 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_470_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 470 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_470_ok : checkLimbsB 32 4294967296 1009 1286 470 0 (spComb 0 case8MRow_470 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_471 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_471_bind : case8MRow_471 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_471_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 471 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_471_ok : checkLimbsB 32 4294967296 1009 1286 471 0 (spComb 0 case8MRow_471 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_472 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_472_bind : case8MRow_472 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_472_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 472 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_472_ok : checkLimbsB 32 4294967296 1009 1286 472 0 (spComb 0 case8MRow_472 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_473 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_473_bind : case8MRow_473 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_473_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 473 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_473_ok : checkLimbsB 32 4294967296 1009 1286 473 0 (spComb 0 case8MRow_473 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_474 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_474_bind : case8MRow_474 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_474_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 474 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_474_ok : checkLimbsB 32 4294967296 1009 1286 474 0 (spComb 0 case8MRow_474 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_475 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_475_bind : case8MRow_475 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_475_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 475 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_475_ok : checkLimbsB 32 4294967296 1009 1286 475 0 (spComb 0 case8MRow_475 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_476 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_476_bind : case8MRow_476 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_476_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 476 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_476_ok : checkLimbsB 32 4294967296 1009 1286 476 0 (spComb 0 case8MRow_476 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_477 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_477_bind : case8MRow_477 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_477_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 477 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_477_ok : checkLimbsB 32 4294967296 1009 1286 477 0 (spComb 0 case8MRow_477 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_478 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_478_bind : case8MRow_478 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_478_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 478 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_478_ok : checkLimbsB 32 4294967296 1009 1286 478 0 (spComb 0 case8MRow_478 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_479 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_479_bind : case8MRow_479 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_479_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 479 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_479_ok : checkLimbsB 32 4294967296 1009 1286 479 0 (spComb 0 case8MRow_479 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_480 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_480_bind : case8MRow_480 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_480_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 480 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_480_ok : checkLimbsB 32 4294967296 1009 1286 480 0 (spComb 0 case8MRow_480 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_481 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_481_bind : case8MRow_481 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_481_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 481 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_481_ok : checkLimbsB 32 4294967296 1009 1286 481 0 (spComb 0 case8MRow_481 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_482 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_482_bind : case8MRow_482 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_482_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 482 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_482_ok : checkLimbsB 32 4294967296 1009 1286 482 0 (spComb 0 case8MRow_482 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRows_9 : List (List ℕ) := [
  case8MRow_434, case8MRow_435, case8MRow_436, case8MRow_437, case8MRow_438, case8MRow_439, case8MRow_440, case8MRow_441,
  case8MRow_442, case8MRow_443, case8MRow_444, case8MRow_445, case8MRow_446, case8MRow_447, case8MRow_448, case8MRow_449,
  case8MRow_450, case8MRow_451, case8MRow_452, case8MRow_453, case8MRow_454, case8MRow_455, case8MRow_456, case8MRow_457,
  case8MRow_458, case8MRow_459, case8MRow_460, case8MRow_461, case8MRow_462, case8MRow_463, case8MRow_464, case8MRow_465,
  case8MRow_466, case8MRow_467, case8MRow_468, case8MRow_469, case8MRow_470, case8MRow_471, case8MRow_472, case8MRow_473,
  case8MRow_474, case8MRow_475, case8MRow_476, case8MRow_477, case8MRow_478, case8MRow_479, case8MRow_480, case8MRow_481,
  case8MRow_482
]
theorem case8MRows_9_len : case8MRows_9.length = 49 := by simp only [case8MRows_9, List.length_cons, List.length_nil]

theorem case8NBound_c9 (i : ℕ) (h1 : 434 ≤ i) (h2 : i < 483) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 458
    (Packed53.rangeSplit 446
      (Packed53.rangeSplit 440
        (Packed53.rangeSplit 437
          (Packed53.rangeSplit 435
            (Packed53.rangeOne case8NBound_434_ok)
            (Packed53.rangeSplit 436
              (Packed53.rangeOne case8NBound_435_ok)
              (Packed53.rangeOne case8NBound_436_ok)))
          (Packed53.rangeSplit 438
            (Packed53.rangeOne case8NBound_437_ok)
            (Packed53.rangeSplit 439
              (Packed53.rangeOne case8NBound_438_ok)
              (Packed53.rangeOne case8NBound_439_ok))))
        (Packed53.rangeSplit 443
          (Packed53.rangeSplit 441
            (Packed53.rangeOne case8NBound_440_ok)
            (Packed53.rangeSplit 442
              (Packed53.rangeOne case8NBound_441_ok)
              (Packed53.rangeOne case8NBound_442_ok)))
          (Packed53.rangeSplit 444
            (Packed53.rangeOne case8NBound_443_ok)
            (Packed53.rangeSplit 445
              (Packed53.rangeOne case8NBound_444_ok)
              (Packed53.rangeOne case8NBound_445_ok)))))
      (Packed53.rangeSplit 452
        (Packed53.rangeSplit 449
          (Packed53.rangeSplit 447
            (Packed53.rangeOne case8NBound_446_ok)
            (Packed53.rangeSplit 448
              (Packed53.rangeOne case8NBound_447_ok)
              (Packed53.rangeOne case8NBound_448_ok)))
          (Packed53.rangeSplit 450
            (Packed53.rangeOne case8NBound_449_ok)
            (Packed53.rangeSplit 451
              (Packed53.rangeOne case8NBound_450_ok)
              (Packed53.rangeOne case8NBound_451_ok))))
        (Packed53.rangeSplit 455
          (Packed53.rangeSplit 453
            (Packed53.rangeOne case8NBound_452_ok)
            (Packed53.rangeSplit 454
              (Packed53.rangeOne case8NBound_453_ok)
              (Packed53.rangeOne case8NBound_454_ok)))
          (Packed53.rangeSplit 456
            (Packed53.rangeOne case8NBound_455_ok)
            (Packed53.rangeSplit 457
              (Packed53.rangeOne case8NBound_456_ok)
              (Packed53.rangeOne case8NBound_457_ok))))))
    (Packed53.rangeSplit 470
      (Packed53.rangeSplit 464
        (Packed53.rangeSplit 461
          (Packed53.rangeSplit 459
            (Packed53.rangeOne case8NBound_458_ok)
            (Packed53.rangeSplit 460
              (Packed53.rangeOne case8NBound_459_ok)
              (Packed53.rangeOne case8NBound_460_ok)))
          (Packed53.rangeSplit 462
            (Packed53.rangeOne case8NBound_461_ok)
            (Packed53.rangeSplit 463
              (Packed53.rangeOne case8NBound_462_ok)
              (Packed53.rangeOne case8NBound_463_ok))))
        (Packed53.rangeSplit 467
          (Packed53.rangeSplit 465
            (Packed53.rangeOne case8NBound_464_ok)
            (Packed53.rangeSplit 466
              (Packed53.rangeOne case8NBound_465_ok)
              (Packed53.rangeOne case8NBound_466_ok)))
          (Packed53.rangeSplit 468
            (Packed53.rangeOne case8NBound_467_ok)
            (Packed53.rangeSplit 469
              (Packed53.rangeOne case8NBound_468_ok)
              (Packed53.rangeOne case8NBound_469_ok)))))
      (Packed53.rangeSplit 476
        (Packed53.rangeSplit 473
          (Packed53.rangeSplit 471
            (Packed53.rangeOne case8NBound_470_ok)
            (Packed53.rangeSplit 472
              (Packed53.rangeOne case8NBound_471_ok)
              (Packed53.rangeOne case8NBound_472_ok)))
          (Packed53.rangeSplit 474
            (Packed53.rangeOne case8NBound_473_ok)
            (Packed53.rangeSplit 475
              (Packed53.rangeOne case8NBound_474_ok)
              (Packed53.rangeOne case8NBound_475_ok))))
        (Packed53.rangeSplit 479
          (Packed53.rangeSplit 477
            (Packed53.rangeOne case8NBound_476_ok)
            (Packed53.rangeSplit 478
              (Packed53.rangeOne case8NBound_477_ok)
              (Packed53.rangeOne case8NBound_478_ok)))
          (Packed53.rangeSplit 481
            (Packed53.rangeSplit 480
              (Packed53.rangeOne case8NBound_479_ok)
              (Packed53.rangeOne case8NBound_480_ok))
            (Packed53.rangeSplit 482
              (Packed53.rangeOne case8NBound_481_ok)
              (Packed53.rangeOne case8NBound_482_ok)))))))

theorem case8MRow_bind_c9 (i : ℕ) (h1 : 434 ≤ i) (h2 : i < 483) :
    case8MRows_9.getD (i - 434) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 458
    (Packed53.rangeSplit 446
      (Packed53.rangeSplit 440
        (Packed53.rangeSplit 437
          (Packed53.rangeSplit 435
            (Packed53.rangeOne case8MRow_434_bind)
            (Packed53.rangeSplit 436
              (Packed53.rangeOne case8MRow_435_bind)
              (Packed53.rangeOne case8MRow_436_bind)))
          (Packed53.rangeSplit 438
            (Packed53.rangeOne case8MRow_437_bind)
            (Packed53.rangeSplit 439
              (Packed53.rangeOne case8MRow_438_bind)
              (Packed53.rangeOne case8MRow_439_bind))))
        (Packed53.rangeSplit 443
          (Packed53.rangeSplit 441
            (Packed53.rangeOne case8MRow_440_bind)
            (Packed53.rangeSplit 442
              (Packed53.rangeOne case8MRow_441_bind)
              (Packed53.rangeOne case8MRow_442_bind)))
          (Packed53.rangeSplit 444
            (Packed53.rangeOne case8MRow_443_bind)
            (Packed53.rangeSplit 445
              (Packed53.rangeOne case8MRow_444_bind)
              (Packed53.rangeOne case8MRow_445_bind)))))
      (Packed53.rangeSplit 452
        (Packed53.rangeSplit 449
          (Packed53.rangeSplit 447
            (Packed53.rangeOne case8MRow_446_bind)
            (Packed53.rangeSplit 448
              (Packed53.rangeOne case8MRow_447_bind)
              (Packed53.rangeOne case8MRow_448_bind)))
          (Packed53.rangeSplit 450
            (Packed53.rangeOne case8MRow_449_bind)
            (Packed53.rangeSplit 451
              (Packed53.rangeOne case8MRow_450_bind)
              (Packed53.rangeOne case8MRow_451_bind))))
        (Packed53.rangeSplit 455
          (Packed53.rangeSplit 453
            (Packed53.rangeOne case8MRow_452_bind)
            (Packed53.rangeSplit 454
              (Packed53.rangeOne case8MRow_453_bind)
              (Packed53.rangeOne case8MRow_454_bind)))
          (Packed53.rangeSplit 456
            (Packed53.rangeOne case8MRow_455_bind)
            (Packed53.rangeSplit 457
              (Packed53.rangeOne case8MRow_456_bind)
              (Packed53.rangeOne case8MRow_457_bind))))))
    (Packed53.rangeSplit 470
      (Packed53.rangeSplit 464
        (Packed53.rangeSplit 461
          (Packed53.rangeSplit 459
            (Packed53.rangeOne case8MRow_458_bind)
            (Packed53.rangeSplit 460
              (Packed53.rangeOne case8MRow_459_bind)
              (Packed53.rangeOne case8MRow_460_bind)))
          (Packed53.rangeSplit 462
            (Packed53.rangeOne case8MRow_461_bind)
            (Packed53.rangeSplit 463
              (Packed53.rangeOne case8MRow_462_bind)
              (Packed53.rangeOne case8MRow_463_bind))))
        (Packed53.rangeSplit 467
          (Packed53.rangeSplit 465
            (Packed53.rangeOne case8MRow_464_bind)
            (Packed53.rangeSplit 466
              (Packed53.rangeOne case8MRow_465_bind)
              (Packed53.rangeOne case8MRow_466_bind)))
          (Packed53.rangeSplit 468
            (Packed53.rangeOne case8MRow_467_bind)
            (Packed53.rangeSplit 469
              (Packed53.rangeOne case8MRow_468_bind)
              (Packed53.rangeOne case8MRow_469_bind)))))
      (Packed53.rangeSplit 476
        (Packed53.rangeSplit 473
          (Packed53.rangeSplit 471
            (Packed53.rangeOne case8MRow_470_bind)
            (Packed53.rangeSplit 472
              (Packed53.rangeOne case8MRow_471_bind)
              (Packed53.rangeOne case8MRow_472_bind)))
          (Packed53.rangeSplit 474
            (Packed53.rangeOne case8MRow_473_bind)
            (Packed53.rangeSplit 475
              (Packed53.rangeOne case8MRow_474_bind)
              (Packed53.rangeOne case8MRow_475_bind))))
        (Packed53.rangeSplit 479
          (Packed53.rangeSplit 477
            (Packed53.rangeOne case8MRow_476_bind)
            (Packed53.rangeSplit 478
              (Packed53.rangeOne case8MRow_477_bind)
              (Packed53.rangeOne case8MRow_478_bind)))
          (Packed53.rangeSplit 481
            (Packed53.rangeSplit 480
              (Packed53.rangeOne case8MRow_479_bind)
              (Packed53.rangeOne case8MRow_480_bind))
            (Packed53.rangeSplit 482
              (Packed53.rangeOne case8MRow_481_bind)
              (Packed53.rangeOne case8MRow_482_bind)))))))

theorem case8Row_ok_c9 (i : ℕ) (h1 : 434 ≤ i) (h2 : i < 483) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MRows_9.getD (i - 434) []) case8NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 458
    (Packed53.rangeSplit 446
      (Packed53.rangeSplit 440
        (Packed53.rangeSplit 437
          (Packed53.rangeSplit 435
            (Packed53.rangeOne case8Row_434_ok)
            (Packed53.rangeSplit 436
              (Packed53.rangeOne case8Row_435_ok)
              (Packed53.rangeOne case8Row_436_ok)))
          (Packed53.rangeSplit 438
            (Packed53.rangeOne case8Row_437_ok)
            (Packed53.rangeSplit 439
              (Packed53.rangeOne case8Row_438_ok)
              (Packed53.rangeOne case8Row_439_ok))))
        (Packed53.rangeSplit 443
          (Packed53.rangeSplit 441
            (Packed53.rangeOne case8Row_440_ok)
            (Packed53.rangeSplit 442
              (Packed53.rangeOne case8Row_441_ok)
              (Packed53.rangeOne case8Row_442_ok)))
          (Packed53.rangeSplit 444
            (Packed53.rangeOne case8Row_443_ok)
            (Packed53.rangeSplit 445
              (Packed53.rangeOne case8Row_444_ok)
              (Packed53.rangeOne case8Row_445_ok)))))
      (Packed53.rangeSplit 452
        (Packed53.rangeSplit 449
          (Packed53.rangeSplit 447
            (Packed53.rangeOne case8Row_446_ok)
            (Packed53.rangeSplit 448
              (Packed53.rangeOne case8Row_447_ok)
              (Packed53.rangeOne case8Row_448_ok)))
          (Packed53.rangeSplit 450
            (Packed53.rangeOne case8Row_449_ok)
            (Packed53.rangeSplit 451
              (Packed53.rangeOne case8Row_450_ok)
              (Packed53.rangeOne case8Row_451_ok))))
        (Packed53.rangeSplit 455
          (Packed53.rangeSplit 453
            (Packed53.rangeOne case8Row_452_ok)
            (Packed53.rangeSplit 454
              (Packed53.rangeOne case8Row_453_ok)
              (Packed53.rangeOne case8Row_454_ok)))
          (Packed53.rangeSplit 456
            (Packed53.rangeOne case8Row_455_ok)
            (Packed53.rangeSplit 457
              (Packed53.rangeOne case8Row_456_ok)
              (Packed53.rangeOne case8Row_457_ok))))))
    (Packed53.rangeSplit 470
      (Packed53.rangeSplit 464
        (Packed53.rangeSplit 461
          (Packed53.rangeSplit 459
            (Packed53.rangeOne case8Row_458_ok)
            (Packed53.rangeSplit 460
              (Packed53.rangeOne case8Row_459_ok)
              (Packed53.rangeOne case8Row_460_ok)))
          (Packed53.rangeSplit 462
            (Packed53.rangeOne case8Row_461_ok)
            (Packed53.rangeSplit 463
              (Packed53.rangeOne case8Row_462_ok)
              (Packed53.rangeOne case8Row_463_ok))))
        (Packed53.rangeSplit 467
          (Packed53.rangeSplit 465
            (Packed53.rangeOne case8Row_464_ok)
            (Packed53.rangeSplit 466
              (Packed53.rangeOne case8Row_465_ok)
              (Packed53.rangeOne case8Row_466_ok)))
          (Packed53.rangeSplit 468
            (Packed53.rangeOne case8Row_467_ok)
            (Packed53.rangeSplit 469
              (Packed53.rangeOne case8Row_468_ok)
              (Packed53.rangeOne case8Row_469_ok)))))
      (Packed53.rangeSplit 476
        (Packed53.rangeSplit 473
          (Packed53.rangeSplit 471
            (Packed53.rangeOne case8Row_470_ok)
            (Packed53.rangeSplit 472
              (Packed53.rangeOne case8Row_471_ok)
              (Packed53.rangeOne case8Row_472_ok)))
          (Packed53.rangeSplit 474
            (Packed53.rangeOne case8Row_473_ok)
            (Packed53.rangeSplit 475
              (Packed53.rangeOne case8Row_474_ok)
              (Packed53.rangeOne case8Row_475_ok))))
        (Packed53.rangeSplit 479
          (Packed53.rangeSplit 477
            (Packed53.rangeOne case8Row_476_ok)
            (Packed53.rangeSplit 478
              (Packed53.rangeOne case8Row_477_ok)
              (Packed53.rangeOne case8Row_478_ok)))
          (Packed53.rangeSplit 481
            (Packed53.rangeSplit 480
              (Packed53.rangeOne case8Row_479_ok)
              (Packed53.rangeOne case8Row_480_ok))
            (Packed53.rangeSplit 482
              (Packed53.rangeOne case8Row_481_ok)
              (Packed53.rangeOne case8Row_482_ok)))))))

end Conjectures.Erdos.P931
