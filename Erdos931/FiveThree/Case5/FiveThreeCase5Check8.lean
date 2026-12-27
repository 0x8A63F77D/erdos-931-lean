module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_389 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_389_bind : case5MRow_389 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_389_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 389 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_389_ok : checkLimbsB 32 4294967296 1009 1397 389 0 (spComb 0 case5MRow_389 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_390 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_390_bind : case5MRow_390 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_390_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 390 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_390_ok : checkLimbsB 32 4294967296 1009 1397 390 0 (spComb 0 case5MRow_390 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_391 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_391_bind : case5MRow_391 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_391_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 391 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_391_ok : checkLimbsB 32 4294967296 1009 1397 391 0 (spComb 0 case5MRow_391 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_392 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_392_bind : case5MRow_392 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_392_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 392 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_392_ok : checkLimbsB 32 4294967296 1009 1397 392 0 (spComb 0 case5MRow_392 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_393 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_393_bind : case5MRow_393 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_393_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 393 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_393_ok : checkLimbsB 32 4294967296 1009 1397 393 0 (spComb 0 case5MRow_393 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_394 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_394_bind : case5MRow_394 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_394_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 394 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_394_ok : checkLimbsB 32 4294967296 1009 1397 394 0 (spComb 0 case5MRow_394 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_395 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_395_bind : case5MRow_395 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_395_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 395 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_395_ok : checkLimbsB 32 4294967296 1009 1397 395 0 (spComb 0 case5MRow_395 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_396 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_396_bind : case5MRow_396 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_396_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 396 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_396_ok : checkLimbsB 32 4294967296 1009 1397 396 0 (spComb 0 case5MRow_396 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_397 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_397_bind : case5MRow_397 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_397_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 397 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_397_ok : checkLimbsB 32 4294967296 1009 1397 397 0 (spComb 0 case5MRow_397 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_398 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_398_bind : case5MRow_398 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_398_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 398 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_398_ok : checkLimbsB 32 4294967296 1009 1397 398 0 (spComb 0 case5MRow_398 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_399 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_399_bind : case5MRow_399 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_399_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 399 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_399_ok : checkLimbsB 32 4294967296 1009 1397 399 0 (spComb 0 case5MRow_399 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_400 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_400_bind : case5MRow_400 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_400_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 400 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_400_ok : checkLimbsB 32 4294967296 1009 1397 400 0 (spComb 0 case5MRow_400 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_401 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_401_bind : case5MRow_401 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_401_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 401 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_401_ok : checkLimbsB 32 4294967296 1009 1397 401 0 (spComb 0 case5MRow_401 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_402 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_402_bind : case5MRow_402 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_402_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 402 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_402_ok : checkLimbsB 32 4294967296 1009 1397 402 0 (spComb 0 case5MRow_402 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_403 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_403_bind : case5MRow_403 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_403_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 403 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_403_ok : checkLimbsB 32 4294967296 1009 1397 403 0 (spComb 0 case5MRow_403 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_404 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_404_bind : case5MRow_404 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_404_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 404 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_404_ok : checkLimbsB 32 4294967296 1009 1397 404 0 (spComb 0 case5MRow_404 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_405 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_405_bind : case5MRow_405 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_405_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 405 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_405_ok : checkLimbsB 32 4294967296 1009 1397 405 0 (spComb 0 case5MRow_405 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_406 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_406_bind : case5MRow_406 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_406_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 406 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_406_ok : checkLimbsB 32 4294967296 1009 1397 406 0 (spComb 0 case5MRow_406 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_407 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_407_bind : case5MRow_407 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_407_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 407 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_407_ok : checkLimbsB 32 4294967296 1009 1397 407 0 (spComb 0 case5MRow_407 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_408 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_408_bind : case5MRow_408 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_408_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 408 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_408_ok : checkLimbsB 32 4294967296 1009 1397 408 0 (spComb 0 case5MRow_408 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_409 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_409_bind : case5MRow_409 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_409_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 409 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_409_ok : checkLimbsB 32 4294967296 1009 1397 409 0 (spComb 0 case5MRow_409 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_410 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_410_bind : case5MRow_410 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_410_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 410 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_410_ok : checkLimbsB 32 4294967296 1009 1397 410 0 (spComb 0 case5MRow_410 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_411 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_411_bind : case5MRow_411 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_411_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 411 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_411_ok : checkLimbsB 32 4294967296 1009 1397 411 0 (spComb 0 case5MRow_411 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_412 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_412_bind : case5MRow_412 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_412_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 412 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_412_ok : checkLimbsB 32 4294967296 1009 1397 412 0 (spComb 0 case5MRow_412 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_413 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_413_bind : case5MRow_413 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_413_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 413 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_413_ok : checkLimbsB 32 4294967296 1009 1397 413 0 (spComb 0 case5MRow_413 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_414 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_414_bind : case5MRow_414 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_414_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 414 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_414_ok : checkLimbsB 32 4294967296 1009 1397 414 0 (spComb 0 case5MRow_414 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_415 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_415_bind : case5MRow_415 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_415_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 415 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_415_ok : checkLimbsB 32 4294967296 1009 1397 415 0 (spComb 0 case5MRow_415 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_416 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_416_bind : case5MRow_416 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_416_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 416 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_416_ok : checkLimbsB 32 4294967296 1009 1397 416 0 (spComb 0 case5MRow_416 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_417 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_417_bind : case5MRow_417 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_417_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 417 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_417_ok : checkLimbsB 32 4294967296 1009 1397 417 0 (spComb 0 case5MRow_417 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_418 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_418_bind : case5MRow_418 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_418_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 418 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_418_ok : checkLimbsB 32 4294967296 1009 1397 418 0 (spComb 0 case5MRow_418 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_8 : List (List ℕ) := [
  case5MRow_389, case5MRow_390, case5MRow_391, case5MRow_392, case5MRow_393, case5MRow_394, case5MRow_395, case5MRow_396,
  case5MRow_397, case5MRow_398, case5MRow_399, case5MRow_400, case5MRow_401, case5MRow_402, case5MRow_403, case5MRow_404,
  case5MRow_405, case5MRow_406, case5MRow_407, case5MRow_408, case5MRow_409, case5MRow_410, case5MRow_411, case5MRow_412,
  case5MRow_413, case5MRow_414, case5MRow_415, case5MRow_416, case5MRow_417, case5MRow_418
]
theorem case5MRows_8_len : case5MRows_8.length = 30 := by simp only [case5MRows_8, List.length_cons, List.length_nil]

theorem case5NBound_c8 (i : ℕ) (h1 : 389 ≤ i) (h2 : i < 419) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 404
    (Packed53.rangeSplit 396
      (Packed53.rangeSplit 392
        (Packed53.rangeSplit 390
          (Packed53.rangeOne case5NBound_389_ok)
          (Packed53.rangeSplit 391
            (Packed53.rangeOne case5NBound_390_ok)
            (Packed53.rangeOne case5NBound_391_ok)))
        (Packed53.rangeSplit 394
          (Packed53.rangeSplit 393
            (Packed53.rangeOne case5NBound_392_ok)
            (Packed53.rangeOne case5NBound_393_ok))
          (Packed53.rangeSplit 395
            (Packed53.rangeOne case5NBound_394_ok)
            (Packed53.rangeOne case5NBound_395_ok))))
      (Packed53.rangeSplit 400
        (Packed53.rangeSplit 398
          (Packed53.rangeSplit 397
            (Packed53.rangeOne case5NBound_396_ok)
            (Packed53.rangeOne case5NBound_397_ok))
          (Packed53.rangeSplit 399
            (Packed53.rangeOne case5NBound_398_ok)
            (Packed53.rangeOne case5NBound_399_ok)))
        (Packed53.rangeSplit 402
          (Packed53.rangeSplit 401
            (Packed53.rangeOne case5NBound_400_ok)
            (Packed53.rangeOne case5NBound_401_ok))
          (Packed53.rangeSplit 403
            (Packed53.rangeOne case5NBound_402_ok)
            (Packed53.rangeOne case5NBound_403_ok)))))
    (Packed53.rangeSplit 411
      (Packed53.rangeSplit 407
        (Packed53.rangeSplit 405
          (Packed53.rangeOne case5NBound_404_ok)
          (Packed53.rangeSplit 406
            (Packed53.rangeOne case5NBound_405_ok)
            (Packed53.rangeOne case5NBound_406_ok)))
        (Packed53.rangeSplit 409
          (Packed53.rangeSplit 408
            (Packed53.rangeOne case5NBound_407_ok)
            (Packed53.rangeOne case5NBound_408_ok))
          (Packed53.rangeSplit 410
            (Packed53.rangeOne case5NBound_409_ok)
            (Packed53.rangeOne case5NBound_410_ok))))
      (Packed53.rangeSplit 415
        (Packed53.rangeSplit 413
          (Packed53.rangeSplit 412
            (Packed53.rangeOne case5NBound_411_ok)
            (Packed53.rangeOne case5NBound_412_ok))
          (Packed53.rangeSplit 414
            (Packed53.rangeOne case5NBound_413_ok)
            (Packed53.rangeOne case5NBound_414_ok)))
        (Packed53.rangeSplit 417
          (Packed53.rangeSplit 416
            (Packed53.rangeOne case5NBound_415_ok)
            (Packed53.rangeOne case5NBound_416_ok))
          (Packed53.rangeSplit 418
            (Packed53.rangeOne case5NBound_417_ok)
            (Packed53.rangeOne case5NBound_418_ok))))))

theorem case5MRow_bind_c8 (i : ℕ) (h1 : 389 ≤ i) (h2 : i < 419) :
    case5MRows_8.getD (i - 389) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 404
    (Packed53.rangeSplit 396
      (Packed53.rangeSplit 392
        (Packed53.rangeSplit 390
          (Packed53.rangeOne case5MRow_389_bind)
          (Packed53.rangeSplit 391
            (Packed53.rangeOne case5MRow_390_bind)
            (Packed53.rangeOne case5MRow_391_bind)))
        (Packed53.rangeSplit 394
          (Packed53.rangeSplit 393
            (Packed53.rangeOne case5MRow_392_bind)
            (Packed53.rangeOne case5MRow_393_bind))
          (Packed53.rangeSplit 395
            (Packed53.rangeOne case5MRow_394_bind)
            (Packed53.rangeOne case5MRow_395_bind))))
      (Packed53.rangeSplit 400
        (Packed53.rangeSplit 398
          (Packed53.rangeSplit 397
            (Packed53.rangeOne case5MRow_396_bind)
            (Packed53.rangeOne case5MRow_397_bind))
          (Packed53.rangeSplit 399
            (Packed53.rangeOne case5MRow_398_bind)
            (Packed53.rangeOne case5MRow_399_bind)))
        (Packed53.rangeSplit 402
          (Packed53.rangeSplit 401
            (Packed53.rangeOne case5MRow_400_bind)
            (Packed53.rangeOne case5MRow_401_bind))
          (Packed53.rangeSplit 403
            (Packed53.rangeOne case5MRow_402_bind)
            (Packed53.rangeOne case5MRow_403_bind)))))
    (Packed53.rangeSplit 411
      (Packed53.rangeSplit 407
        (Packed53.rangeSplit 405
          (Packed53.rangeOne case5MRow_404_bind)
          (Packed53.rangeSplit 406
            (Packed53.rangeOne case5MRow_405_bind)
            (Packed53.rangeOne case5MRow_406_bind)))
        (Packed53.rangeSplit 409
          (Packed53.rangeSplit 408
            (Packed53.rangeOne case5MRow_407_bind)
            (Packed53.rangeOne case5MRow_408_bind))
          (Packed53.rangeSplit 410
            (Packed53.rangeOne case5MRow_409_bind)
            (Packed53.rangeOne case5MRow_410_bind))))
      (Packed53.rangeSplit 415
        (Packed53.rangeSplit 413
          (Packed53.rangeSplit 412
            (Packed53.rangeOne case5MRow_411_bind)
            (Packed53.rangeOne case5MRow_412_bind))
          (Packed53.rangeSplit 414
            (Packed53.rangeOne case5MRow_413_bind)
            (Packed53.rangeOne case5MRow_414_bind)))
        (Packed53.rangeSplit 417
          (Packed53.rangeSplit 416
            (Packed53.rangeOne case5MRow_415_bind)
            (Packed53.rangeOne case5MRow_416_bind))
          (Packed53.rangeSplit 418
            (Packed53.rangeOne case5MRow_417_bind)
            (Packed53.rangeOne case5MRow_418_bind))))))

theorem case5Row_ok_c8 (i : ℕ) (h1 : 389 ≤ i) (h2 : i < 419) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_8.getD (i - 389) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 404
    (Packed53.rangeSplit 396
      (Packed53.rangeSplit 392
        (Packed53.rangeSplit 390
          (Packed53.rangeOne case5Row_389_ok)
          (Packed53.rangeSplit 391
            (Packed53.rangeOne case5Row_390_ok)
            (Packed53.rangeOne case5Row_391_ok)))
        (Packed53.rangeSplit 394
          (Packed53.rangeSplit 393
            (Packed53.rangeOne case5Row_392_ok)
            (Packed53.rangeOne case5Row_393_ok))
          (Packed53.rangeSplit 395
            (Packed53.rangeOne case5Row_394_ok)
            (Packed53.rangeOne case5Row_395_ok))))
      (Packed53.rangeSplit 400
        (Packed53.rangeSplit 398
          (Packed53.rangeSplit 397
            (Packed53.rangeOne case5Row_396_ok)
            (Packed53.rangeOne case5Row_397_ok))
          (Packed53.rangeSplit 399
            (Packed53.rangeOne case5Row_398_ok)
            (Packed53.rangeOne case5Row_399_ok)))
        (Packed53.rangeSplit 402
          (Packed53.rangeSplit 401
            (Packed53.rangeOne case5Row_400_ok)
            (Packed53.rangeOne case5Row_401_ok))
          (Packed53.rangeSplit 403
            (Packed53.rangeOne case5Row_402_ok)
            (Packed53.rangeOne case5Row_403_ok)))))
    (Packed53.rangeSplit 411
      (Packed53.rangeSplit 407
        (Packed53.rangeSplit 405
          (Packed53.rangeOne case5Row_404_ok)
          (Packed53.rangeSplit 406
            (Packed53.rangeOne case5Row_405_ok)
            (Packed53.rangeOne case5Row_406_ok)))
        (Packed53.rangeSplit 409
          (Packed53.rangeSplit 408
            (Packed53.rangeOne case5Row_407_ok)
            (Packed53.rangeOne case5Row_408_ok))
          (Packed53.rangeSplit 410
            (Packed53.rangeOne case5Row_409_ok)
            (Packed53.rangeOne case5Row_410_ok))))
      (Packed53.rangeSplit 415
        (Packed53.rangeSplit 413
          (Packed53.rangeSplit 412
            (Packed53.rangeOne case5Row_411_ok)
            (Packed53.rangeOne case5Row_412_ok))
          (Packed53.rangeSplit 414
            (Packed53.rangeOne case5Row_413_ok)
            (Packed53.rangeOne case5Row_414_ok)))
        (Packed53.rangeSplit 417
          (Packed53.rangeSplit 416
            (Packed53.rangeOne case5Row_415_ok)
            (Packed53.rangeOne case5Row_416_ok))
          (Packed53.rangeSplit 418
            (Packed53.rangeOne case5Row_417_ok)
            (Packed53.rangeOne case5Row_418_ok))))))

end Conjectures.Erdos.P931
