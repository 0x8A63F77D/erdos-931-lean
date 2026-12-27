module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_405 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_405_bind : case4MRow_405 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_405_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 405 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_405_ok : checkLimbsB 32 4294967296 1009 1664 405 0 (spComb 0 case4MRow_405 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_406 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_406_bind : case4MRow_406 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_406_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 406 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_406_ok : checkLimbsB 32 4294967296 1009 1664 406 0 (spComb 0 case4MRow_406 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_407 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_407_bind : case4MRow_407 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_407_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 407 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_407_ok : checkLimbsB 32 4294967296 1009 1664 407 0 (spComb 0 case4MRow_407 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_408 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_408_bind : case4MRow_408 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_408_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 408 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_408_ok : checkLimbsB 32 4294967296 1009 1664 408 0 (spComb 0 case4MRow_408 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_409 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_409_bind : case4MRow_409 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_409_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 409 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_409_ok : checkLimbsB 32 4294967296 1009 1664 409 0 (spComb 0 case4MRow_409 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_410 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_410_bind : case4MRow_410 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_410_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 410 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_410_ok : checkLimbsB 32 4294967296 1009 1664 410 0 (spComb 0 case4MRow_410 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_411 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_411_bind : case4MRow_411 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_411_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 411 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_411_ok : checkLimbsB 32 4294967296 1009 1664 411 0 (spComb 0 case4MRow_411 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_412 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_412_bind : case4MRow_412 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_412_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 412 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_412_ok : checkLimbsB 32 4294967296 1009 1664 412 0 (spComb 0 case4MRow_412 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_413 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_413_bind : case4MRow_413 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_413_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 413 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_413_ok : checkLimbsB 32 4294967296 1009 1664 413 0 (spComb 0 case4MRow_413 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_414 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_414_bind : case4MRow_414 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_414_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 414 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_414_ok : checkLimbsB 32 4294967296 1009 1664 414 0 (spComb 0 case4MRow_414 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_415 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_415_bind : case4MRow_415 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_415_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 415 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_415_ok : checkLimbsB 32 4294967296 1009 1664 415 0 (spComb 0 case4MRow_415 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_416 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_416_bind : case4MRow_416 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_416_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 416 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_416_ok : checkLimbsB 32 4294967296 1009 1664 416 0 (spComb 0 case4MRow_416 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_417 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_417_bind : case4MRow_417 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_417_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 417 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_417_ok : checkLimbsB 32 4294967296 1009 1664 417 0 (spComb 0 case4MRow_417 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_418 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_418_bind : case4MRow_418 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_418_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 418 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_418_ok : checkLimbsB 32 4294967296 1009 1664 418 0 (spComb 0 case4MRow_418 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_419 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 419 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_419_bind : case4MRow_419 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 419 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_419_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 419 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_419_ok : checkLimbsB 32 4294967296 1009 1664 419 0 (spComb 0 case4MRow_419 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_420 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 420 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_420_bind : case4MRow_420 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 420 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_420_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 420 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_420_ok : checkLimbsB 32 4294967296 1009 1664 420 0 (spComb 0 case4MRow_420 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_421 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 421 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_421_bind : case4MRow_421 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 421 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_421_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 421 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_421_ok : checkLimbsB 32 4294967296 1009 1664 421 0 (spComb 0 case4MRow_421 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_422 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 422 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_422_bind : case4MRow_422 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 422 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_422_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 422 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_422_ok : checkLimbsB 32 4294967296 1009 1664 422 0 (spComb 0 case4MRow_422 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_423 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 423 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_423_bind : case4MRow_423 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 423 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_423_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 423 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_423_ok : checkLimbsB 32 4294967296 1009 1664 423 0 (spComb 0 case4MRow_423 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_424 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 424 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_424_bind : case4MRow_424 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 424 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_424_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 424 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_424_ok : checkLimbsB 32 4294967296 1009 1664 424 0 (spComb 0 case4MRow_424 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_425 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 425 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_425_bind : case4MRow_425 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 425 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_425_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 425 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_425_ok : checkLimbsB 32 4294967296 1009 1664 425 0 (spComb 0 case4MRow_425 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_426 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 426 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_426_bind : case4MRow_426 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 426 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_426_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 426 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_426_ok : checkLimbsB 32 4294967296 1009 1664 426 0 (spComb 0 case4MRow_426 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_427 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 427 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_427_bind : case4MRow_427 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 427 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_427_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 427 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_427_ok : checkLimbsB 32 4294967296 1009 1664 427 0 (spComb 0 case4MRow_427 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_428 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 428 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_428_bind : case4MRow_428 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 428 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_428_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 428 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_428_ok : checkLimbsB 32 4294967296 1009 1664 428 0 (spComb 0 case4MRow_428 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_429 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 429 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_429_bind : case4MRow_429 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 429 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_429_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 429 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_429_ok : checkLimbsB 32 4294967296 1009 1664 429 0 (spComb 0 case4MRow_429 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_430 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 430 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_430_bind : case4MRow_430 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 430 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_430_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 430 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_430_ok : checkLimbsB 32 4294967296 1009 1664 430 0 (spComb 0 case4MRow_430 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_431 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 431 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_431_bind : case4MRow_431 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 431 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_431_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 431 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_431_ok : checkLimbsB 32 4294967296 1009 1664 431 0 (spComb 0 case4MRow_431 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_432 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 432 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_432_bind : case4MRow_432 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 432 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_432_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 432 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_432_ok : checkLimbsB 32 4294967296 1009 1664 432 0 (spComb 0 case4MRow_432 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_433 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 433 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_433_bind : case4MRow_433 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 433 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_433_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 433 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_433_ok : checkLimbsB 32 4294967296 1009 1664 433 0 (spComb 0 case4MRow_433 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_434 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 434 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_434_bind : case4MRow_434 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 434 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_434_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 434 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_434_ok : checkLimbsB 32 4294967296 1009 1664 434 0 (spComb 0 case4MRow_434 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_435 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 435 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_435_bind : case4MRow_435 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 435 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_435_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 435 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_435_ok : checkLimbsB 32 4294967296 1009 1664 435 0 (spComb 0 case4MRow_435 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_436 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 436 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_436_bind : case4MRow_436 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 436 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_436_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 436 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_436_ok : checkLimbsB 32 4294967296 1009 1664 436 0 (spComb 0 case4MRow_436 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_9 : List (List ℕ) := [
  case4MRow_405, case4MRow_406, case4MRow_407, case4MRow_408, case4MRow_409, case4MRow_410, case4MRow_411, case4MRow_412,
  case4MRow_413, case4MRow_414, case4MRow_415, case4MRow_416, case4MRow_417, case4MRow_418, case4MRow_419, case4MRow_420,
  case4MRow_421, case4MRow_422, case4MRow_423, case4MRow_424, case4MRow_425, case4MRow_426, case4MRow_427, case4MRow_428,
  case4MRow_429, case4MRow_430, case4MRow_431, case4MRow_432, case4MRow_433, case4MRow_434, case4MRow_435, case4MRow_436
]
theorem case4MRows_9_len : case4MRows_9.length = 32 := by simp only [case4MRows_9, List.length_cons, List.length_nil]

theorem case4NBound_c9 (i : ℕ) (h1 : 405 ≤ i) (h2 : i < 437) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 421
    (Packed53.rangeSplit 413
      (Packed53.rangeSplit 409
        (Packed53.rangeSplit 407
          (Packed53.rangeSplit 406
            (Packed53.rangeOne case4NBound_405_ok)
            (Packed53.rangeOne case4NBound_406_ok))
          (Packed53.rangeSplit 408
            (Packed53.rangeOne case4NBound_407_ok)
            (Packed53.rangeOne case4NBound_408_ok)))
        (Packed53.rangeSplit 411
          (Packed53.rangeSplit 410
            (Packed53.rangeOne case4NBound_409_ok)
            (Packed53.rangeOne case4NBound_410_ok))
          (Packed53.rangeSplit 412
            (Packed53.rangeOne case4NBound_411_ok)
            (Packed53.rangeOne case4NBound_412_ok))))
      (Packed53.rangeSplit 417
        (Packed53.rangeSplit 415
          (Packed53.rangeSplit 414
            (Packed53.rangeOne case4NBound_413_ok)
            (Packed53.rangeOne case4NBound_414_ok))
          (Packed53.rangeSplit 416
            (Packed53.rangeOne case4NBound_415_ok)
            (Packed53.rangeOne case4NBound_416_ok)))
        (Packed53.rangeSplit 419
          (Packed53.rangeSplit 418
            (Packed53.rangeOne case4NBound_417_ok)
            (Packed53.rangeOne case4NBound_418_ok))
          (Packed53.rangeSplit 420
            (Packed53.rangeOne case4NBound_419_ok)
            (Packed53.rangeOne case4NBound_420_ok)))))
    (Packed53.rangeSplit 429
      (Packed53.rangeSplit 425
        (Packed53.rangeSplit 423
          (Packed53.rangeSplit 422
            (Packed53.rangeOne case4NBound_421_ok)
            (Packed53.rangeOne case4NBound_422_ok))
          (Packed53.rangeSplit 424
            (Packed53.rangeOne case4NBound_423_ok)
            (Packed53.rangeOne case4NBound_424_ok)))
        (Packed53.rangeSplit 427
          (Packed53.rangeSplit 426
            (Packed53.rangeOne case4NBound_425_ok)
            (Packed53.rangeOne case4NBound_426_ok))
          (Packed53.rangeSplit 428
            (Packed53.rangeOne case4NBound_427_ok)
            (Packed53.rangeOne case4NBound_428_ok))))
      (Packed53.rangeSplit 433
        (Packed53.rangeSplit 431
          (Packed53.rangeSplit 430
            (Packed53.rangeOne case4NBound_429_ok)
            (Packed53.rangeOne case4NBound_430_ok))
          (Packed53.rangeSplit 432
            (Packed53.rangeOne case4NBound_431_ok)
            (Packed53.rangeOne case4NBound_432_ok)))
        (Packed53.rangeSplit 435
          (Packed53.rangeSplit 434
            (Packed53.rangeOne case4NBound_433_ok)
            (Packed53.rangeOne case4NBound_434_ok))
          (Packed53.rangeSplit 436
            (Packed53.rangeOne case4NBound_435_ok)
            (Packed53.rangeOne case4NBound_436_ok))))))

theorem case4MRow_bind_c9 (i : ℕ) (h1 : 405 ≤ i) (h2 : i < 437) :
    case4MRows_9.getD (i - 405) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 421
    (Packed53.rangeSplit 413
      (Packed53.rangeSplit 409
        (Packed53.rangeSplit 407
          (Packed53.rangeSplit 406
            (Packed53.rangeOne case4MRow_405_bind)
            (Packed53.rangeOne case4MRow_406_bind))
          (Packed53.rangeSplit 408
            (Packed53.rangeOne case4MRow_407_bind)
            (Packed53.rangeOne case4MRow_408_bind)))
        (Packed53.rangeSplit 411
          (Packed53.rangeSplit 410
            (Packed53.rangeOne case4MRow_409_bind)
            (Packed53.rangeOne case4MRow_410_bind))
          (Packed53.rangeSplit 412
            (Packed53.rangeOne case4MRow_411_bind)
            (Packed53.rangeOne case4MRow_412_bind))))
      (Packed53.rangeSplit 417
        (Packed53.rangeSplit 415
          (Packed53.rangeSplit 414
            (Packed53.rangeOne case4MRow_413_bind)
            (Packed53.rangeOne case4MRow_414_bind))
          (Packed53.rangeSplit 416
            (Packed53.rangeOne case4MRow_415_bind)
            (Packed53.rangeOne case4MRow_416_bind)))
        (Packed53.rangeSplit 419
          (Packed53.rangeSplit 418
            (Packed53.rangeOne case4MRow_417_bind)
            (Packed53.rangeOne case4MRow_418_bind))
          (Packed53.rangeSplit 420
            (Packed53.rangeOne case4MRow_419_bind)
            (Packed53.rangeOne case4MRow_420_bind)))))
    (Packed53.rangeSplit 429
      (Packed53.rangeSplit 425
        (Packed53.rangeSplit 423
          (Packed53.rangeSplit 422
            (Packed53.rangeOne case4MRow_421_bind)
            (Packed53.rangeOne case4MRow_422_bind))
          (Packed53.rangeSplit 424
            (Packed53.rangeOne case4MRow_423_bind)
            (Packed53.rangeOne case4MRow_424_bind)))
        (Packed53.rangeSplit 427
          (Packed53.rangeSplit 426
            (Packed53.rangeOne case4MRow_425_bind)
            (Packed53.rangeOne case4MRow_426_bind))
          (Packed53.rangeSplit 428
            (Packed53.rangeOne case4MRow_427_bind)
            (Packed53.rangeOne case4MRow_428_bind))))
      (Packed53.rangeSplit 433
        (Packed53.rangeSplit 431
          (Packed53.rangeSplit 430
            (Packed53.rangeOne case4MRow_429_bind)
            (Packed53.rangeOne case4MRow_430_bind))
          (Packed53.rangeSplit 432
            (Packed53.rangeOne case4MRow_431_bind)
            (Packed53.rangeOne case4MRow_432_bind)))
        (Packed53.rangeSplit 435
          (Packed53.rangeSplit 434
            (Packed53.rangeOne case4MRow_433_bind)
            (Packed53.rangeOne case4MRow_434_bind))
          (Packed53.rangeSplit 436
            (Packed53.rangeOne case4MRow_435_bind)
            (Packed53.rangeOne case4MRow_436_bind))))))

theorem case4Row_ok_c9 (i : ℕ) (h1 : 405 ≤ i) (h2 : i < 437) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_9.getD (i - 405) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 421
    (Packed53.rangeSplit 413
      (Packed53.rangeSplit 409
        (Packed53.rangeSplit 407
          (Packed53.rangeSplit 406
            (Packed53.rangeOne case4Row_405_ok)
            (Packed53.rangeOne case4Row_406_ok))
          (Packed53.rangeSplit 408
            (Packed53.rangeOne case4Row_407_ok)
            (Packed53.rangeOne case4Row_408_ok)))
        (Packed53.rangeSplit 411
          (Packed53.rangeSplit 410
            (Packed53.rangeOne case4Row_409_ok)
            (Packed53.rangeOne case4Row_410_ok))
          (Packed53.rangeSplit 412
            (Packed53.rangeOne case4Row_411_ok)
            (Packed53.rangeOne case4Row_412_ok))))
      (Packed53.rangeSplit 417
        (Packed53.rangeSplit 415
          (Packed53.rangeSplit 414
            (Packed53.rangeOne case4Row_413_ok)
            (Packed53.rangeOne case4Row_414_ok))
          (Packed53.rangeSplit 416
            (Packed53.rangeOne case4Row_415_ok)
            (Packed53.rangeOne case4Row_416_ok)))
        (Packed53.rangeSplit 419
          (Packed53.rangeSplit 418
            (Packed53.rangeOne case4Row_417_ok)
            (Packed53.rangeOne case4Row_418_ok))
          (Packed53.rangeSplit 420
            (Packed53.rangeOne case4Row_419_ok)
            (Packed53.rangeOne case4Row_420_ok)))))
    (Packed53.rangeSplit 429
      (Packed53.rangeSplit 425
        (Packed53.rangeSplit 423
          (Packed53.rangeSplit 422
            (Packed53.rangeOne case4Row_421_ok)
            (Packed53.rangeOne case4Row_422_ok))
          (Packed53.rangeSplit 424
            (Packed53.rangeOne case4Row_423_ok)
            (Packed53.rangeOne case4Row_424_ok)))
        (Packed53.rangeSplit 427
          (Packed53.rangeSplit 426
            (Packed53.rangeOne case4Row_425_ok)
            (Packed53.rangeOne case4Row_426_ok))
          (Packed53.rangeSplit 428
            (Packed53.rangeOne case4Row_427_ok)
            (Packed53.rangeOne case4Row_428_ok))))
      (Packed53.rangeSplit 433
        (Packed53.rangeSplit 431
          (Packed53.rangeSplit 430
            (Packed53.rangeOne case4Row_429_ok)
            (Packed53.rangeOne case4Row_430_ok))
          (Packed53.rangeSplit 432
            (Packed53.rangeOne case4Row_431_ok)
            (Packed53.rangeOne case4Row_432_ok)))
        (Packed53.rangeSplit 435
          (Packed53.rangeSplit 434
            (Packed53.rangeOne case4Row_433_ok)
            (Packed53.rangeOne case4Row_434_ok))
          (Packed53.rangeSplit 436
            (Packed53.rangeOne case4Row_435_ok)
            (Packed53.rangeOne case4Row_436_ok))))))

end Conjectures.Erdos.P931
