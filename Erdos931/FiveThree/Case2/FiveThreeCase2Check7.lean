module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case2.FiveThreeCase2NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case2MRow_400 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_400_bind : case2MRow_400 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_400_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 400 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_400_ok : checkLimbsB 32 4294967296 1009 1050 400 0 (spComb 0 case2MRow_400 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_401 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_401_bind : case2MRow_401 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_401_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 401 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_401_ok : checkLimbsB 32 4294967296 1009 1050 401 0 (spComb 0 case2MRow_401 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_402 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_402_bind : case2MRow_402 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_402_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 402 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_402_ok : checkLimbsB 32 4294967296 1009 1050 402 0 (spComb 0 case2MRow_402 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_403 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_403_bind : case2MRow_403 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_403_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 403 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_403_ok : checkLimbsB 32 4294967296 1009 1050 403 0 (spComb 0 case2MRow_403 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_404 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_404_bind : case2MRow_404 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_404_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 404 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_404_ok : checkLimbsB 32 4294967296 1009 1050 404 0 (spComb 0 case2MRow_404 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_405 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_405_bind : case2MRow_405 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_405_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 405 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_405_ok : checkLimbsB 32 4294967296 1009 1050 405 0 (spComb 0 case2MRow_405 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_406 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_406_bind : case2MRow_406 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_406_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 406 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_406_ok : checkLimbsB 32 4294967296 1009 1050 406 0 (spComb 0 case2MRow_406 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_407 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_407_bind : case2MRow_407 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_407_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 407 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_407_ok : checkLimbsB 32 4294967296 1009 1050 407 0 (spComb 0 case2MRow_407 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_408 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_408_bind : case2MRow_408 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_408_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 408 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_408_ok : checkLimbsB 32 4294967296 1009 1050 408 0 (spComb 0 case2MRow_408 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_409 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_409_bind : case2MRow_409 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_409_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 409 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_409_ok : checkLimbsB 32 4294967296 1009 1050 409 0 (spComb 0 case2MRow_409 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_410 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_410_bind : case2MRow_410 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_410_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 410 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_410_ok : checkLimbsB 32 4294967296 1009 1050 410 0 (spComb 0 case2MRow_410 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_411 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_411_bind : case2MRow_411 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_411_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 411 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_411_ok : checkLimbsB 32 4294967296 1009 1050 411 0 (spComb 0 case2MRow_411 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_412 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_412_bind : case2MRow_412 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_412_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 412 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_412_ok : checkLimbsB 32 4294967296 1009 1050 412 0 (spComb 0 case2MRow_412 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_413 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_413_bind : case2MRow_413 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_413_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 413 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_413_ok : checkLimbsB 32 4294967296 1009 1050 413 0 (spComb 0 case2MRow_413 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_414 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_414_bind : case2MRow_414 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_414_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 414 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_414_ok : checkLimbsB 32 4294967296 1009 1050 414 0 (spComb 0 case2MRow_414 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_415 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_415_bind : case2MRow_415 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_415_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 415 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_415_ok : checkLimbsB 32 4294967296 1009 1050 415 0 (spComb 0 case2MRow_415 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_416 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_416_bind : case2MRow_416 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_416_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 416 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_416_ok : checkLimbsB 32 4294967296 1009 1050 416 0 (spComb 0 case2MRow_416 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_417 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_417_bind : case2MRow_417 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_417_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 417 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_417_ok : checkLimbsB 32 4294967296 1009 1050 417 0 (spComb 0 case2MRow_417 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_418 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_418_bind : case2MRow_418 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_418_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 418 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_418_ok : checkLimbsB 32 4294967296 1009 1050 418 0 (spComb 0 case2MRow_418 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_419 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 419 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_419_bind : case2MRow_419 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 419 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_419_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 419 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_419_ok : checkLimbsB 32 4294967296 1009 1050 419 0 (spComb 0 case2MRow_419 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_420 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 420 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_420_bind : case2MRow_420 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 420 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_420_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 420 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_420_ok : checkLimbsB 32 4294967296 1009 1050 420 0 (spComb 0 case2MRow_420 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_421 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 421 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_421_bind : case2MRow_421 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 421 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_421_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 421 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_421_ok : checkLimbsB 32 4294967296 1009 1050 421 0 (spComb 0 case2MRow_421 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_422 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 422 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_422_bind : case2MRow_422 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 422 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_422_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 422 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_422_ok : checkLimbsB 32 4294967296 1009 1050 422 0 (spComb 0 case2MRow_422 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_423 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 423 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_423_bind : case2MRow_423 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 423 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_423_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 423 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_423_ok : checkLimbsB 32 4294967296 1009 1050 423 0 (spComb 0 case2MRow_423 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_424 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 424 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_424_bind : case2MRow_424 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 424 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_424_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 424 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_424_ok : checkLimbsB 32 4294967296 1009 1050 424 0 (spComb 0 case2MRow_424 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_425 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 425 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_425_bind : case2MRow_425 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 425 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_425_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 425 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_425_ok : checkLimbsB 32 4294967296 1009 1050 425 0 (spComb 0 case2MRow_425 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_426 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 426 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_426_bind : case2MRow_426 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 426 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_426_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 426 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_426_ok : checkLimbsB 32 4294967296 1009 1050 426 0 (spComb 0 case2MRow_426 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_427 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 427 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_427_bind : case2MRow_427 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 427 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_427_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 427 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_427_ok : checkLimbsB 32 4294967296 1009 1050 427 0 (spComb 0 case2MRow_427 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_428 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 428 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_428_bind : case2MRow_428 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 428 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_428_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 428 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_428_ok : checkLimbsB 32 4294967296 1009 1050 428 0 (spComb 0 case2MRow_428 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_429 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 429 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_429_bind : case2MRow_429 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 429 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_429_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 429 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_429_ok : checkLimbsB 32 4294967296 1009 1050 429 0 (spComb 0 case2MRow_429 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_430 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 430 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_430_bind : case2MRow_430 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 430 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_430_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 430 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_430_ok : checkLimbsB 32 4294967296 1009 1050 430 0 (spComb 0 case2MRow_430 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_431 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 431 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_431_bind : case2MRow_431 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 431 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_431_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 431 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_431_ok : checkLimbsB 32 4294967296 1009 1050 431 0 (spComb 0 case2MRow_431 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_432 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 432 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_432_bind : case2MRow_432 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 432 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_432_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 432 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_432_ok : checkLimbsB 32 4294967296 1009 1050 432 0 (spComb 0 case2MRow_432 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_433 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 433 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_433_bind : case2MRow_433 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 433 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_433_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 433 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_433_ok : checkLimbsB 32 4294967296 1009 1050 433 0 (spComb 0 case2MRow_433 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_434 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 434 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_434_bind : case2MRow_434 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 434 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_434_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 434 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_434_ok : checkLimbsB 32 4294967296 1009 1050 434 0 (spComb 0 case2MRow_434 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_435 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 435 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_435_bind : case2MRow_435 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 435 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_435_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 435 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_435_ok : checkLimbsB 32 4294967296 1009 1050 435 0 (spComb 0 case2MRow_435 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_436 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 436 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_436_bind : case2MRow_436 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 436 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_436_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 436 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_436_ok : checkLimbsB 32 4294967296 1009 1050 436 0 (spComb 0 case2MRow_436 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_437 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 437 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_437_bind : case2MRow_437 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 437 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_437_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 437 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_437_ok : checkLimbsB 32 4294967296 1009 1050 437 0 (spComb 0 case2MRow_437 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_438 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 438 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_438_bind : case2MRow_438 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 438 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_438_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 438 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_438_ok : checkLimbsB 32 4294967296 1009 1050 438 0 (spComb 0 case2MRow_438 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_439 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 439 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_439_bind : case2MRow_439 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 439 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_439_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 439 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_439_ok : checkLimbsB 32 4294967296 1009 1050 439 0 (spComb 0 case2MRow_439 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_440 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 440 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_440_bind : case2MRow_440 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 440 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_440_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 440 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_440_ok : checkLimbsB 32 4294967296 1009 1050 440 0 (spComb 0 case2MRow_440 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_441 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 441 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_441_bind : case2MRow_441 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 441 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_441_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 441 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_441_ok : checkLimbsB 32 4294967296 1009 1050 441 0 (spComb 0 case2MRow_441 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_442 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 442 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_442_bind : case2MRow_442 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 442 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_442_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 442 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_442_ok : checkLimbsB 32 4294967296 1009 1050 442 0 (spComb 0 case2MRow_442 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_443 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 443 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_443_bind : case2MRow_443 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 443 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_443_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 443 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_443_ok : checkLimbsB 32 4294967296 1009 1050 443 0 (spComb 0 case2MRow_443 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_444 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 444 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_444_bind : case2MRow_444 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 444 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_444_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 444 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_444_ok : checkLimbsB 32 4294967296 1009 1050 444 0 (spComb 0 case2MRow_444 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_445 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 445 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_445_bind : case2MRow_445 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 445 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_445_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 445 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_445_ok : checkLimbsB 32 4294967296 1009 1050 445 0 (spComb 0 case2MRow_445 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_446 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 446 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_446_bind : case2MRow_446 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 446 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_446_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 446 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_446_ok : checkLimbsB 32 4294967296 1009 1050 446 0 (spComb 0 case2MRow_446 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_447 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 447 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_447_bind : case2MRow_447 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 447 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_447_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 447 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_447_ok : checkLimbsB 32 4294967296 1009 1050 447 0 (spComb 0 case2MRow_447 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_448 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 448 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_448_bind : case2MRow_448 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 448 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_448_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 448 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_448_ok : checkLimbsB 32 4294967296 1009 1050 448 0 (spComb 0 case2MRow_448 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_449 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 449 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_449_bind : case2MRow_449 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 449 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_449_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 449 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_449_ok : checkLimbsB 32 4294967296 1009 1050 449 0 (spComb 0 case2MRow_449 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_450 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 450 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_450_bind : case2MRow_450 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 450 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_450_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 450 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_450_ok : checkLimbsB 32 4294967296 1009 1050 450 0 (spComb 0 case2MRow_450 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_451 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 451 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_451_bind : case2MRow_451 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 451 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_451_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 451 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_451_ok : checkLimbsB 32 4294967296 1009 1050 451 0 (spComb 0 case2MRow_451 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_452 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 452 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_452_bind : case2MRow_452 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 452 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_452_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 452 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_452_ok : checkLimbsB 32 4294967296 1009 1050 452 0 (spComb 0 case2MRow_452 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_453 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 453 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_453_bind : case2MRow_453 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 453 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_453_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 453 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_453_ok : checkLimbsB 32 4294967296 1009 1050 453 0 (spComb 0 case2MRow_453 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_454 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 454 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_454_bind : case2MRow_454 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 454 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_454_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 454 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_454_ok : checkLimbsB 32 4294967296 1009 1050 454 0 (spComb 0 case2MRow_454 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_455 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 455 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_455_bind : case2MRow_455 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 455 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_455_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 455 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_455_ok : checkLimbsB 32 4294967296 1009 1050 455 0 (spComb 0 case2MRow_455 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_456 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 456 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_456_bind : case2MRow_456 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 456 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_456_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 456 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_456_ok : checkLimbsB 32 4294967296 1009 1050 456 0 (spComb 0 case2MRow_456 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_457 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 457 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_457_bind : case2MRow_457 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 457 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_457_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 457 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_457_ok : checkLimbsB 32 4294967296 1009 1050 457 0 (spComb 0 case2MRow_457 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_458 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 458 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_458_bind : case2MRow_458 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 458 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_458_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 458 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_458_ok : checkLimbsB 32 4294967296 1009 1050 458 0 (spComb 0 case2MRow_458 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_459 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 459 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_459_bind : case2MRow_459 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 459 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_459_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 459 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_459_ok : checkLimbsB 32 4294967296 1009 1050 459 0 (spComb 0 case2MRow_459 case2NPacked) = true := case2Product (by decide +kernel)

end Conjectures.Erdos.P931
