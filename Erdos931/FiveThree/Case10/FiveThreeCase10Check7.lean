module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case10.FiveThreeCase10NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case10MRow_420 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 420 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_420_bind : case10MRow_420 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 420 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_420_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 420 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_420_ok : checkLimbsB 32 4294967296 1009 1017 420 0 (spComb 0 case10MRow_420 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_421 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 421 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_421_bind : case10MRow_421 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 421 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_421_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 421 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_421_ok : checkLimbsB 32 4294967296 1009 1017 421 0 (spComb 0 case10MRow_421 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_422 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 422 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_422_bind : case10MRow_422 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 422 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_422_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 422 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_422_ok : checkLimbsB 32 4294967296 1009 1017 422 0 (spComb 0 case10MRow_422 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_423 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 423 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_423_bind : case10MRow_423 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 423 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_423_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 423 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_423_ok : checkLimbsB 32 4294967296 1009 1017 423 0 (spComb 0 case10MRow_423 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_424 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 424 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_424_bind : case10MRow_424 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 424 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_424_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 424 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_424_ok : checkLimbsB 32 4294967296 1009 1017 424 0 (spComb 0 case10MRow_424 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_425 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 425 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_425_bind : case10MRow_425 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 425 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_425_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 425 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_425_ok : checkLimbsB 32 4294967296 1009 1017 425 0 (spComb 0 case10MRow_425 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_426 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 426 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_426_bind : case10MRow_426 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 426 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_426_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 426 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_426_ok : checkLimbsB 32 4294967296 1009 1017 426 0 (spComb 0 case10MRow_426 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_427 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 427 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_427_bind : case10MRow_427 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 427 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_427_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 427 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_427_ok : checkLimbsB 32 4294967296 1009 1017 427 0 (spComb 0 case10MRow_427 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_428 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 428 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_428_bind : case10MRow_428 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 428 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_428_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 428 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_428_ok : checkLimbsB 32 4294967296 1009 1017 428 0 (spComb 0 case10MRow_428 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_429 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 429 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_429_bind : case10MRow_429 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 429 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_429_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 429 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_429_ok : checkLimbsB 32 4294967296 1009 1017 429 0 (spComb 0 case10MRow_429 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_430 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 430 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_430_bind : case10MRow_430 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 430 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_430_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 430 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_430_ok : checkLimbsB 32 4294967296 1009 1017 430 0 (spComb 0 case10MRow_430 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_431 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 431 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_431_bind : case10MRow_431 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 431 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_431_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 431 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_431_ok : checkLimbsB 32 4294967296 1009 1017 431 0 (spComb 0 case10MRow_431 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_432 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 432 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_432_bind : case10MRow_432 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 432 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_432_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 432 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_432_ok : checkLimbsB 32 4294967296 1009 1017 432 0 (spComb 0 case10MRow_432 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_433 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 433 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_433_bind : case10MRow_433 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 433 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_433_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 433 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_433_ok : checkLimbsB 32 4294967296 1009 1017 433 0 (spComb 0 case10MRow_433 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_434 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 434 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_434_bind : case10MRow_434 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 434 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_434_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 434 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_434_ok : checkLimbsB 32 4294967296 1009 1017 434 0 (spComb 0 case10MRow_434 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_435 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 435 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_435_bind : case10MRow_435 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 435 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_435_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 435 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_435_ok : checkLimbsB 32 4294967296 1009 1017 435 0 (spComb 0 case10MRow_435 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_436 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 436 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_436_bind : case10MRow_436 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 436 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_436_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 436 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_436_ok : checkLimbsB 32 4294967296 1009 1017 436 0 (spComb 0 case10MRow_436 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_437 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 437 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_437_bind : case10MRow_437 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 437 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_437_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 437 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_437_ok : checkLimbsB 32 4294967296 1009 1017 437 0 (spComb 0 case10MRow_437 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_438 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 438 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_438_bind : case10MRow_438 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 438 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_438_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 438 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_438_ok : checkLimbsB 32 4294967296 1009 1017 438 0 (spComb 0 case10MRow_438 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_439 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 439 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_439_bind : case10MRow_439 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 439 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_439_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 439 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_439_ok : checkLimbsB 32 4294967296 1009 1017 439 0 (spComb 0 case10MRow_439 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_440 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 440 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_440_bind : case10MRow_440 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 440 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_440_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 440 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_440_ok : checkLimbsB 32 4294967296 1009 1017 440 0 (spComb 0 case10MRow_440 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_441 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 441 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_441_bind : case10MRow_441 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 441 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_441_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 441 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_441_ok : checkLimbsB 32 4294967296 1009 1017 441 0 (spComb 0 case10MRow_441 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_442 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 442 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_442_bind : case10MRow_442 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 442 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_442_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 442 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_442_ok : checkLimbsB 32 4294967296 1009 1017 442 0 (spComb 0 case10MRow_442 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_443 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 443 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_443_bind : case10MRow_443 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 443 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_443_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 443 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_443_ok : checkLimbsB 32 4294967296 1009 1017 443 0 (spComb 0 case10MRow_443 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_444 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 444 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_444_bind : case10MRow_444 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 444 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_444_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 444 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_444_ok : checkLimbsB 32 4294967296 1009 1017 444 0 (spComb 0 case10MRow_444 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_445 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 445 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_445_bind : case10MRow_445 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 445 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_445_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 445 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_445_ok : checkLimbsB 32 4294967296 1009 1017 445 0 (spComb 0 case10MRow_445 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_446 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 446 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_446_bind : case10MRow_446 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 446 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_446_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 446 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_446_ok : checkLimbsB 32 4294967296 1009 1017 446 0 (spComb 0 case10MRow_446 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_447 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 447 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_447_bind : case10MRow_447 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 447 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_447_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 447 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_447_ok : checkLimbsB 32 4294967296 1009 1017 447 0 (spComb 0 case10MRow_447 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_448 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 448 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_448_bind : case10MRow_448 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 448 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_448_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 448 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_448_ok : checkLimbsB 32 4294967296 1009 1017 448 0 (spComb 0 case10MRow_448 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_449 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 449 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_449_bind : case10MRow_449 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 449 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_449_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 449 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_449_ok : checkLimbsB 32 4294967296 1009 1017 449 0 (spComb 0 case10MRow_449 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_450 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 450 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_450_bind : case10MRow_450 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 450 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_450_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 450 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_450_ok : checkLimbsB 32 4294967296 1009 1017 450 0 (spComb 0 case10MRow_450 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_451 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 451 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_451_bind : case10MRow_451 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 451 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_451_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 451 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_451_ok : checkLimbsB 32 4294967296 1009 1017 451 0 (spComb 0 case10MRow_451 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_452 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 452 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_452_bind : case10MRow_452 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 452 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_452_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 452 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_452_ok : checkLimbsB 32 4294967296 1009 1017 452 0 (spComb 0 case10MRow_452 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_453 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 453 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_453_bind : case10MRow_453 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 453 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_453_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 453 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_453_ok : checkLimbsB 32 4294967296 1009 1017 453 0 (spComb 0 case10MRow_453 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_454 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 454 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_454_bind : case10MRow_454 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 454 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_454_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 454 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_454_ok : checkLimbsB 32 4294967296 1009 1017 454 0 (spComb 0 case10MRow_454 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_455 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 455 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_455_bind : case10MRow_455 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 455 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_455_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 455 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_455_ok : checkLimbsB 32 4294967296 1009 1017 455 0 (spComb 0 case10MRow_455 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_456 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 456 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_456_bind : case10MRow_456 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 456 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_456_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 456 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_456_ok : checkLimbsB 32 4294967296 1009 1017 456 0 (spComb 0 case10MRow_456 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_457 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 457 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_457_bind : case10MRow_457 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 457 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_457_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 457 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_457_ok : checkLimbsB 32 4294967296 1009 1017 457 0 (spComb 0 case10MRow_457 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_458 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 458 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_458_bind : case10MRow_458 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 458 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_458_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 458 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_458_ok : checkLimbsB 32 4294967296 1009 1017 458 0 (spComb 0 case10MRow_458 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_459 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 459 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_459_bind : case10MRow_459 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 459 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_459_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 459 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_459_ok : checkLimbsB 32 4294967296 1009 1017 459 0 (spComb 0 case10MRow_459 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_460 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 460 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_460_bind : case10MRow_460 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 460 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_460_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 460 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_460_ok : checkLimbsB 32 4294967296 1009 1017 460 0 (spComb 0 case10MRow_460 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_461 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 461 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_461_bind : case10MRow_461 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 461 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_461_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 461 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_461_ok : checkLimbsB 32 4294967296 1009 1017 461 0 (spComb 0 case10MRow_461 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_462 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 462 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_462_bind : case10MRow_462 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 462 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_462_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 462 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_462_ok : checkLimbsB 32 4294967296 1009 1017 462 0 (spComb 0 case10MRow_462 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_463 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 463 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_463_bind : case10MRow_463 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 463 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_463_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 463 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_463_ok : checkLimbsB 32 4294967296 1009 1017 463 0 (spComb 0 case10MRow_463 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_464 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_464_bind : case10MRow_464 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_464_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 464 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_464_ok : checkLimbsB 32 4294967296 1009 1017 464 0 (spComb 0 case10MRow_464 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_465 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_465_bind : case10MRow_465 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_465_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 465 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_465_ok : checkLimbsB 32 4294967296 1009 1017 465 0 (spComb 0 case10MRow_465 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_466 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_466_bind : case10MRow_466 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_466_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 466 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_466_ok : checkLimbsB 32 4294967296 1009 1017 466 0 (spComb 0 case10MRow_466 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_467 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_467_bind : case10MRow_467 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_467_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 467 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_467_ok : checkLimbsB 32 4294967296 1009 1017 467 0 (spComb 0 case10MRow_467 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_468 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_468_bind : case10MRow_468 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_468_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 468 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_468_ok : checkLimbsB 32 4294967296 1009 1017 468 0 (spComb 0 case10MRow_468 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_469 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_469_bind : case10MRow_469 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_469_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 469 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_469_ok : checkLimbsB 32 4294967296 1009 1017 469 0 (spComb 0 case10MRow_469 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_470 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_470_bind : case10MRow_470 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_470_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 470 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_470_ok : checkLimbsB 32 4294967296 1009 1017 470 0 (spComb 0 case10MRow_470 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_471 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_471_bind : case10MRow_471 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_471_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 471 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_471_ok : checkLimbsB 32 4294967296 1009 1017 471 0 (spComb 0 case10MRow_471 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_472 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_472_bind : case10MRow_472 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_472_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 472 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_472_ok : checkLimbsB 32 4294967296 1009 1017 472 0 (spComb 0 case10MRow_472 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_473 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_473_bind : case10MRow_473 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_473_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 473 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_473_ok : checkLimbsB 32 4294967296 1009 1017 473 0 (spComb 0 case10MRow_473 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_474 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_474_bind : case10MRow_474 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_474_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 474 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_474_ok : checkLimbsB 32 4294967296 1009 1017 474 0 (spComb 0 case10MRow_474 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_475 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_475_bind : case10MRow_475 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_475_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 475 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_475_ok : checkLimbsB 32 4294967296 1009 1017 475 0 (spComb 0 case10MRow_475 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_476 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_476_bind : case10MRow_476 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_476_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 476 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_476_ok : checkLimbsB 32 4294967296 1009 1017 476 0 (spComb 0 case10MRow_476 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_477 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_477_bind : case10MRow_477 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_477_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 477 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_477_ok : checkLimbsB 32 4294967296 1009 1017 477 0 (spComb 0 case10MRow_477 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_478 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_478_bind : case10MRow_478 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_478_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 478 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_478_ok : checkLimbsB 32 4294967296 1009 1017 478 0 (spComb 0 case10MRow_478 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_479 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_479_bind : case10MRow_479 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_479_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 479 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_479_ok : checkLimbsB 32 4294967296 1009 1017 479 0 (spComb 0 case10MRow_479 case10NPacked) = true := case10Product (by decide +kernel)

end Conjectures.Erdos.P931
