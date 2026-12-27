module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_405 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_405_bind : case9MRow_405 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_405_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 405 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_405_ok : checkLimbsB 32 4294967296 1009 1919 405 0 (spComb 0 case9MRow_405 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_406 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_406_bind : case9MRow_406 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_406_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 406 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_406_ok : checkLimbsB 32 4294967296 1009 1919 406 0 (spComb 0 case9MRow_406 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_407 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_407_bind : case9MRow_407 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_407_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 407 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_407_ok : checkLimbsB 32 4294967296 1009 1919 407 0 (spComb 0 case9MRow_407 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_408 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_408_bind : case9MRow_408 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_408_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 408 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_408_ok : checkLimbsB 32 4294967296 1009 1919 408 0 (spComb 0 case9MRow_408 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_409 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_409_bind : case9MRow_409 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_409_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 409 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_409_ok : checkLimbsB 32 4294967296 1009 1919 409 0 (spComb 0 case9MRow_409 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_410 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_410_bind : case9MRow_410 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_410_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 410 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_410_ok : checkLimbsB 32 4294967296 1009 1919 410 0 (spComb 0 case9MRow_410 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_411 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_411_bind : case9MRow_411 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_411_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 411 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_411_ok : checkLimbsB 32 4294967296 1009 1919 411 0 (spComb 0 case9MRow_411 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_412 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_412_bind : case9MRow_412 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_412_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 412 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_412_ok : checkLimbsB 32 4294967296 1009 1919 412 0 (spComb 0 case9MRow_412 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_413 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_413_bind : case9MRow_413 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_413_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 413 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_413_ok : checkLimbsB 32 4294967296 1009 1919 413 0 (spComb 0 case9MRow_413 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_414 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_414_bind : case9MRow_414 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_414_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 414 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_414_ok : checkLimbsB 32 4294967296 1009 1919 414 0 (spComb 0 case9MRow_414 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_415 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_415_bind : case9MRow_415 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_415_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 415 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_415_ok : checkLimbsB 32 4294967296 1009 1919 415 0 (spComb 0 case9MRow_415 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_416 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_416_bind : case9MRow_416 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_416_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 416 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_416_ok : checkLimbsB 32 4294967296 1009 1919 416 0 (spComb 0 case9MRow_416 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_417 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_417_bind : case9MRow_417 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_417_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 417 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_417_ok : checkLimbsB 32 4294967296 1009 1919 417 0 (spComb 0 case9MRow_417 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_418 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_418_bind : case9MRow_418 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_418_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 418 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_418_ok : checkLimbsB 32 4294967296 1009 1919 418 0 (spComb 0 case9MRow_418 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_419 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 419 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_419_bind : case9MRow_419 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 419 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_419_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 419 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_419_ok : checkLimbsB 32 4294967296 1009 1919 419 0 (spComb 0 case9MRow_419 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_420 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 420 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_420_bind : case9MRow_420 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 420 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_420_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 420 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_420_ok : checkLimbsB 32 4294967296 1009 1919 420 0 (spComb 0 case9MRow_420 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_421 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 421 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_421_bind : case9MRow_421 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 421 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_421_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 421 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_421_ok : checkLimbsB 32 4294967296 1009 1919 421 0 (spComb 0 case9MRow_421 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_422 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 422 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_422_bind : case9MRow_422 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 422 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_422_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 422 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_422_ok : checkLimbsB 32 4294967296 1009 1919 422 0 (spComb 0 case9MRow_422 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_423 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 423 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_423_bind : case9MRow_423 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 423 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_423_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 423 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_423_ok : checkLimbsB 32 4294967296 1009 1919 423 0 (spComb 0 case9MRow_423 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_424 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 424 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_424_bind : case9MRow_424 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 424 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_424_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 424 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_424_ok : checkLimbsB 32 4294967296 1009 1919 424 0 (spComb 0 case9MRow_424 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_425 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 425 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_425_bind : case9MRow_425 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 425 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_425_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 425 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_425_ok : checkLimbsB 32 4294967296 1009 1919 425 0 (spComb 0 case9MRow_425 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_426 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 426 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_426_bind : case9MRow_426 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 426 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_426_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 426 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_426_ok : checkLimbsB 32 4294967296 1009 1919 426 0 (spComb 0 case9MRow_426 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_427 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 427 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_427_bind : case9MRow_427 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 427 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_427_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 427 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_427_ok : checkLimbsB 32 4294967296 1009 1919 427 0 (spComb 0 case9MRow_427 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_428 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 428 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_428_bind : case9MRow_428 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 428 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_428_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 428 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_428_ok : checkLimbsB 32 4294967296 1009 1919 428 0 (spComb 0 case9MRow_428 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_429 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 429 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_429_bind : case9MRow_429 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 429 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_429_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 429 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_429_ok : checkLimbsB 32 4294967296 1009 1919 429 0 (spComb 0 case9MRow_429 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_430 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 430 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_430_bind : case9MRow_430 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 430 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_430_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 430 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_430_ok : checkLimbsB 32 4294967296 1009 1919 430 0 (spComb 0 case9MRow_430 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_431 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 431 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_431_bind : case9MRow_431 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 431 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_431_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 431 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_431_ok : checkLimbsB 32 4294967296 1009 1919 431 0 (spComb 0 case9MRow_431 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_432 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 432 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_432_bind : case9MRow_432 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 432 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_432_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 432 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_432_ok : checkLimbsB 32 4294967296 1009 1919 432 0 (spComb 0 case9MRow_432 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_433 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 433 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_433_bind : case9MRow_433 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 433 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_433_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 433 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_433_ok : checkLimbsB 32 4294967296 1009 1919 433 0 (spComb 0 case9MRow_433 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_434 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 434 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_434_bind : case9MRow_434 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 434 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_434_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 434 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_434_ok : checkLimbsB 32 4294967296 1009 1919 434 0 (spComb 0 case9MRow_434 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_435 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 435 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_435_bind : case9MRow_435 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 435 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_435_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 435 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_435_ok : checkLimbsB 32 4294967296 1009 1919 435 0 (spComb 0 case9MRow_435 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_436 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 436 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_436_bind : case9MRow_436 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 436 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_436_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 436 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_436_ok : checkLimbsB 32 4294967296 1009 1919 436 0 (spComb 0 case9MRow_436 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_437 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 437 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_437_bind : case9MRow_437 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 437 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_437_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 437 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_437_ok : checkLimbsB 32 4294967296 1009 1919 437 0 (spComb 0 case9MRow_437 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_438 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 438 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_438_bind : case9MRow_438 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 438 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_438_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 438 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_438_ok : checkLimbsB 32 4294967296 1009 1919 438 0 (spComb 0 case9MRow_438 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_439 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 439 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_439_bind : case9MRow_439 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 439 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_439_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 439 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_439_ok : checkLimbsB 32 4294967296 1009 1919 439 0 (spComb 0 case9MRow_439 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_440 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 440 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_440_bind : case9MRow_440 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 440 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_440_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 440 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_440_ok : checkLimbsB 32 4294967296 1009 1919 440 0 (spComb 0 case9MRow_440 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_441 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 441 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_441_bind : case9MRow_441 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 441 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_441_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 441 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_441_ok : checkLimbsB 32 4294967296 1009 1919 441 0 (spComb 0 case9MRow_441 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_442 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 442 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_442_bind : case9MRow_442 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 442 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_442_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 442 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_442_ok : checkLimbsB 32 4294967296 1009 1919 442 0 (spComb 0 case9MRow_442 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_443 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 443 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_443_bind : case9MRow_443 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 443 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_443_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 443 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_443_ok : checkLimbsB 32 4294967296 1009 1919 443 0 (spComb 0 case9MRow_443 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_444 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 444 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_444_bind : case9MRow_444 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 444 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_444_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 444 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_444_ok : checkLimbsB 32 4294967296 1009 1919 444 0 (spComb 0 case9MRow_444 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_445 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 445 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_445_bind : case9MRow_445 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 445 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_445_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 445 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_445_ok : checkLimbsB 32 4294967296 1009 1919 445 0 (spComb 0 case9MRow_445 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_446 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 446 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_446_bind : case9MRow_446 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 446 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_446_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 446 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_446_ok : checkLimbsB 32 4294967296 1009 1919 446 0 (spComb 0 case9MRow_446 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_447 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 447 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_447_bind : case9MRow_447 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 447 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_447_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 447 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_447_ok : checkLimbsB 32 4294967296 1009 1919 447 0 (spComb 0 case9MRow_447 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_448 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 448 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_448_bind : case9MRow_448 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 448 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_448_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 448 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_448_ok : checkLimbsB 32 4294967296 1009 1919 448 0 (spComb 0 case9MRow_448 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_449 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 449 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_449_bind : case9MRow_449 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 449 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_449_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 449 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_449_ok : checkLimbsB 32 4294967296 1009 1919 449 0 (spComb 0 case9MRow_449 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
