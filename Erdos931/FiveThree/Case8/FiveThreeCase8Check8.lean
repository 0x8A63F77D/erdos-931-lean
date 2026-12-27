module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case8.FiveThreeCase8NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case8MRow_384 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_384_bind : case8MRow_384 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_384_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 384 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_384_ok : checkLimbsB 32 4294967296 1009 1286 384 0 (spComb 0 case8MRow_384 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_385 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_385_bind : case8MRow_385 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_385_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 385 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_385_ok : checkLimbsB 32 4294967296 1009 1286 385 0 (spComb 0 case8MRow_385 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_386 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_386_bind : case8MRow_386 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_386_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 386 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_386_ok : checkLimbsB 32 4294967296 1009 1286 386 0 (spComb 0 case8MRow_386 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_387 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_387_bind : case8MRow_387 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_387_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 387 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_387_ok : checkLimbsB 32 4294967296 1009 1286 387 0 (spComb 0 case8MRow_387 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_388 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_388_bind : case8MRow_388 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_388_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 388 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_388_ok : checkLimbsB 32 4294967296 1009 1286 388 0 (spComb 0 case8MRow_388 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_389 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_389_bind : case8MRow_389 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_389_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 389 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_389_ok : checkLimbsB 32 4294967296 1009 1286 389 0 (spComb 0 case8MRow_389 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_390 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_390_bind : case8MRow_390 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_390_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 390 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_390_ok : checkLimbsB 32 4294967296 1009 1286 390 0 (spComb 0 case8MRow_390 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_391 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_391_bind : case8MRow_391 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_391_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 391 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_391_ok : checkLimbsB 32 4294967296 1009 1286 391 0 (spComb 0 case8MRow_391 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_392 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_392_bind : case8MRow_392 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_392_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 392 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_392_ok : checkLimbsB 32 4294967296 1009 1286 392 0 (spComb 0 case8MRow_392 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_393 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_393_bind : case8MRow_393 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_393_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 393 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_393_ok : checkLimbsB 32 4294967296 1009 1286 393 0 (spComb 0 case8MRow_393 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_394 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_394_bind : case8MRow_394 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_394_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 394 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_394_ok : checkLimbsB 32 4294967296 1009 1286 394 0 (spComb 0 case8MRow_394 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_395 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_395_bind : case8MRow_395 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_395_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 395 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_395_ok : checkLimbsB 32 4294967296 1009 1286 395 0 (spComb 0 case8MRow_395 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_396 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_396_bind : case8MRow_396 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_396_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 396 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_396_ok : checkLimbsB 32 4294967296 1009 1286 396 0 (spComb 0 case8MRow_396 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_397 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_397_bind : case8MRow_397 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_397_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 397 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_397_ok : checkLimbsB 32 4294967296 1009 1286 397 0 (spComb 0 case8MRow_397 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_398 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_398_bind : case8MRow_398 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_398_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 398 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_398_ok : checkLimbsB 32 4294967296 1009 1286 398 0 (spComb 0 case8MRow_398 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_399 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_399_bind : case8MRow_399 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_399_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 399 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_399_ok : checkLimbsB 32 4294967296 1009 1286 399 0 (spComb 0 case8MRow_399 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_400 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_400_bind : case8MRow_400 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_400_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 400 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_400_ok : checkLimbsB 32 4294967296 1009 1286 400 0 (spComb 0 case8MRow_400 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_401 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_401_bind : case8MRow_401 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_401_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 401 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_401_ok : checkLimbsB 32 4294967296 1009 1286 401 0 (spComb 0 case8MRow_401 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_402 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_402_bind : case8MRow_402 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_402_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 402 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_402_ok : checkLimbsB 32 4294967296 1009 1286 402 0 (spComb 0 case8MRow_402 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_403 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_403_bind : case8MRow_403 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_403_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 403 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_403_ok : checkLimbsB 32 4294967296 1009 1286 403 0 (spComb 0 case8MRow_403 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_404 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_404_bind : case8MRow_404 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_404_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 404 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_404_ok : checkLimbsB 32 4294967296 1009 1286 404 0 (spComb 0 case8MRow_404 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_405 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_405_bind : case8MRow_405 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_405_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 405 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_405_ok : checkLimbsB 32 4294967296 1009 1286 405 0 (spComb 0 case8MRow_405 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_406 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_406_bind : case8MRow_406 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_406_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 406 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_406_ok : checkLimbsB 32 4294967296 1009 1286 406 0 (spComb 0 case8MRow_406 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_407 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_407_bind : case8MRow_407 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_407_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 407 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_407_ok : checkLimbsB 32 4294967296 1009 1286 407 0 (spComb 0 case8MRow_407 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_408 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_408_bind : case8MRow_408 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_408_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 408 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_408_ok : checkLimbsB 32 4294967296 1009 1286 408 0 (spComb 0 case8MRow_408 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_409 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_409_bind : case8MRow_409 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_409_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 409 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_409_ok : checkLimbsB 32 4294967296 1009 1286 409 0 (spComb 0 case8MRow_409 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_410 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_410_bind : case8MRow_410 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_410_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 410 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_410_ok : checkLimbsB 32 4294967296 1009 1286 410 0 (spComb 0 case8MRow_410 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_411 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_411_bind : case8MRow_411 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_411_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 411 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_411_ok : checkLimbsB 32 4294967296 1009 1286 411 0 (spComb 0 case8MRow_411 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_412 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_412_bind : case8MRow_412 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_412_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 412 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_412_ok : checkLimbsB 32 4294967296 1009 1286 412 0 (spComb 0 case8MRow_412 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_413 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_413_bind : case8MRow_413 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_413_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 413 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_413_ok : checkLimbsB 32 4294967296 1009 1286 413 0 (spComb 0 case8MRow_413 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_414 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_414_bind : case8MRow_414 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_414_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 414 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_414_ok : checkLimbsB 32 4294967296 1009 1286 414 0 (spComb 0 case8MRow_414 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_415 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_415_bind : case8MRow_415 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_415_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 415 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_415_ok : checkLimbsB 32 4294967296 1009 1286 415 0 (spComb 0 case8MRow_415 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_416 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_416_bind : case8MRow_416 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_416_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 416 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_416_ok : checkLimbsB 32 4294967296 1009 1286 416 0 (spComb 0 case8MRow_416 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_417 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_417_bind : case8MRow_417 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_417_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 417 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_417_ok : checkLimbsB 32 4294967296 1009 1286 417 0 (spComb 0 case8MRow_417 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_418 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_418_bind : case8MRow_418 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_418_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 418 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_418_ok : checkLimbsB 32 4294967296 1009 1286 418 0 (spComb 0 case8MRow_418 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_419 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 419 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_419_bind : case8MRow_419 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 419 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_419_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 419 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_419_ok : checkLimbsB 32 4294967296 1009 1286 419 0 (spComb 0 case8MRow_419 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_420 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 420 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_420_bind : case8MRow_420 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 420 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_420_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 420 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_420_ok : checkLimbsB 32 4294967296 1009 1286 420 0 (spComb 0 case8MRow_420 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_421 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 421 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_421_bind : case8MRow_421 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 421 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_421_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 421 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_421_ok : checkLimbsB 32 4294967296 1009 1286 421 0 (spComb 0 case8MRow_421 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_422 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 422 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_422_bind : case8MRow_422 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 422 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_422_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 422 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_422_ok : checkLimbsB 32 4294967296 1009 1286 422 0 (spComb 0 case8MRow_422 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_423 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 423 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_423_bind : case8MRow_423 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 423 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_423_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 423 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_423_ok : checkLimbsB 32 4294967296 1009 1286 423 0 (spComb 0 case8MRow_423 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_424 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 424 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_424_bind : case8MRow_424 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 424 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_424_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 424 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_424_ok : checkLimbsB 32 4294967296 1009 1286 424 0 (spComb 0 case8MRow_424 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_425 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 425 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_425_bind : case8MRow_425 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 425 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_425_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 425 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_425_ok : checkLimbsB 32 4294967296 1009 1286 425 0 (spComb 0 case8MRow_425 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_426 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 426 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_426_bind : case8MRow_426 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 426 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_426_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 426 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_426_ok : checkLimbsB 32 4294967296 1009 1286 426 0 (spComb 0 case8MRow_426 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_427 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 427 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_427_bind : case8MRow_427 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 427 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_427_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 427 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_427_ok : checkLimbsB 32 4294967296 1009 1286 427 0 (spComb 0 case8MRow_427 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_428 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 428 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_428_bind : case8MRow_428 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 428 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_428_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 428 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_428_ok : checkLimbsB 32 4294967296 1009 1286 428 0 (spComb 0 case8MRow_428 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_429 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 429 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_429_bind : case8MRow_429 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 429 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_429_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 429 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_429_ok : checkLimbsB 32 4294967296 1009 1286 429 0 (spComb 0 case8MRow_429 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_430 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 430 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_430_bind : case8MRow_430 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 430 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_430_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 430 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_430_ok : checkLimbsB 32 4294967296 1009 1286 430 0 (spComb 0 case8MRow_430 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_431 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 431 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_431_bind : case8MRow_431 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 431 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_431_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 431 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_431_ok : checkLimbsB 32 4294967296 1009 1286 431 0 (spComb 0 case8MRow_431 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_432 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 432 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_432_bind : case8MRow_432 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 432 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_432_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 432 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_432_ok : checkLimbsB 32 4294967296 1009 1286 432 0 (spComb 0 case8MRow_432 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_433 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 433 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_433_bind : case8MRow_433 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 433 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_433_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 433 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_433_ok : checkLimbsB 32 4294967296 1009 1286 433 0 (spComb 0 case8MRow_433 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRows_8 : List (List ℕ) := [
  case8MRow_384, case8MRow_385, case8MRow_386, case8MRow_387, case8MRow_388, case8MRow_389, case8MRow_390, case8MRow_391,
  case8MRow_392, case8MRow_393, case8MRow_394, case8MRow_395, case8MRow_396, case8MRow_397, case8MRow_398, case8MRow_399,
  case8MRow_400, case8MRow_401, case8MRow_402, case8MRow_403, case8MRow_404, case8MRow_405, case8MRow_406, case8MRow_407,
  case8MRow_408, case8MRow_409, case8MRow_410, case8MRow_411, case8MRow_412, case8MRow_413, case8MRow_414, case8MRow_415,
  case8MRow_416, case8MRow_417, case8MRow_418, case8MRow_419, case8MRow_420, case8MRow_421, case8MRow_422, case8MRow_423,
  case8MRow_424, case8MRow_425, case8MRow_426, case8MRow_427, case8MRow_428, case8MRow_429, case8MRow_430, case8MRow_431,
  case8MRow_432, case8MRow_433
]
theorem case8MRows_8_len : case8MRows_8.length = 50 := by simp only [case8MRows_8, List.length_cons, List.length_nil]

theorem case8NBound_c8 (i : ℕ) (h1 : 384 ≤ i) (h2 : i < 434) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 409
    (Packed53.rangeSplit 396
      (Packed53.rangeSplit 390
        (Packed53.rangeSplit 387
          (Packed53.rangeSplit 385
            (Packed53.rangeOne case8NBound_384_ok)
            (Packed53.rangeSplit 386
              (Packed53.rangeOne case8NBound_385_ok)
              (Packed53.rangeOne case8NBound_386_ok)))
          (Packed53.rangeSplit 388
            (Packed53.rangeOne case8NBound_387_ok)
            (Packed53.rangeSplit 389
              (Packed53.rangeOne case8NBound_388_ok)
              (Packed53.rangeOne case8NBound_389_ok))))
        (Packed53.rangeSplit 393
          (Packed53.rangeSplit 391
            (Packed53.rangeOne case8NBound_390_ok)
            (Packed53.rangeSplit 392
              (Packed53.rangeOne case8NBound_391_ok)
              (Packed53.rangeOne case8NBound_392_ok)))
          (Packed53.rangeSplit 394
            (Packed53.rangeOne case8NBound_393_ok)
            (Packed53.rangeSplit 395
              (Packed53.rangeOne case8NBound_394_ok)
              (Packed53.rangeOne case8NBound_395_ok)))))
      (Packed53.rangeSplit 402
        (Packed53.rangeSplit 399
          (Packed53.rangeSplit 397
            (Packed53.rangeOne case8NBound_396_ok)
            (Packed53.rangeSplit 398
              (Packed53.rangeOne case8NBound_397_ok)
              (Packed53.rangeOne case8NBound_398_ok)))
          (Packed53.rangeSplit 400
            (Packed53.rangeOne case8NBound_399_ok)
            (Packed53.rangeSplit 401
              (Packed53.rangeOne case8NBound_400_ok)
              (Packed53.rangeOne case8NBound_401_ok))))
        (Packed53.rangeSplit 405
          (Packed53.rangeSplit 403
            (Packed53.rangeOne case8NBound_402_ok)
            (Packed53.rangeSplit 404
              (Packed53.rangeOne case8NBound_403_ok)
              (Packed53.rangeOne case8NBound_404_ok)))
          (Packed53.rangeSplit 407
            (Packed53.rangeSplit 406
              (Packed53.rangeOne case8NBound_405_ok)
              (Packed53.rangeOne case8NBound_406_ok))
            (Packed53.rangeSplit 408
              (Packed53.rangeOne case8NBound_407_ok)
              (Packed53.rangeOne case8NBound_408_ok))))))
    (Packed53.rangeSplit 421
      (Packed53.rangeSplit 415
        (Packed53.rangeSplit 412
          (Packed53.rangeSplit 410
            (Packed53.rangeOne case8NBound_409_ok)
            (Packed53.rangeSplit 411
              (Packed53.rangeOne case8NBound_410_ok)
              (Packed53.rangeOne case8NBound_411_ok)))
          (Packed53.rangeSplit 413
            (Packed53.rangeOne case8NBound_412_ok)
            (Packed53.rangeSplit 414
              (Packed53.rangeOne case8NBound_413_ok)
              (Packed53.rangeOne case8NBound_414_ok))))
        (Packed53.rangeSplit 418
          (Packed53.rangeSplit 416
            (Packed53.rangeOne case8NBound_415_ok)
            (Packed53.rangeSplit 417
              (Packed53.rangeOne case8NBound_416_ok)
              (Packed53.rangeOne case8NBound_417_ok)))
          (Packed53.rangeSplit 419
            (Packed53.rangeOne case8NBound_418_ok)
            (Packed53.rangeSplit 420
              (Packed53.rangeOne case8NBound_419_ok)
              (Packed53.rangeOne case8NBound_420_ok)))))
      (Packed53.rangeSplit 427
        (Packed53.rangeSplit 424
          (Packed53.rangeSplit 422
            (Packed53.rangeOne case8NBound_421_ok)
            (Packed53.rangeSplit 423
              (Packed53.rangeOne case8NBound_422_ok)
              (Packed53.rangeOne case8NBound_423_ok)))
          (Packed53.rangeSplit 425
            (Packed53.rangeOne case8NBound_424_ok)
            (Packed53.rangeSplit 426
              (Packed53.rangeOne case8NBound_425_ok)
              (Packed53.rangeOne case8NBound_426_ok))))
        (Packed53.rangeSplit 430
          (Packed53.rangeSplit 428
            (Packed53.rangeOne case8NBound_427_ok)
            (Packed53.rangeSplit 429
              (Packed53.rangeOne case8NBound_428_ok)
              (Packed53.rangeOne case8NBound_429_ok)))
          (Packed53.rangeSplit 432
            (Packed53.rangeSplit 431
              (Packed53.rangeOne case8NBound_430_ok)
              (Packed53.rangeOne case8NBound_431_ok))
            (Packed53.rangeSplit 433
              (Packed53.rangeOne case8NBound_432_ok)
              (Packed53.rangeOne case8NBound_433_ok)))))))

theorem case8MRow_bind_c8 (i : ℕ) (h1 : 384 ≤ i) (h2 : i < 434) :
    case8MRows_8.getD (i - 384) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 409
    (Packed53.rangeSplit 396
      (Packed53.rangeSplit 390
        (Packed53.rangeSplit 387
          (Packed53.rangeSplit 385
            (Packed53.rangeOne case8MRow_384_bind)
            (Packed53.rangeSplit 386
              (Packed53.rangeOne case8MRow_385_bind)
              (Packed53.rangeOne case8MRow_386_bind)))
          (Packed53.rangeSplit 388
            (Packed53.rangeOne case8MRow_387_bind)
            (Packed53.rangeSplit 389
              (Packed53.rangeOne case8MRow_388_bind)
              (Packed53.rangeOne case8MRow_389_bind))))
        (Packed53.rangeSplit 393
          (Packed53.rangeSplit 391
            (Packed53.rangeOne case8MRow_390_bind)
            (Packed53.rangeSplit 392
              (Packed53.rangeOne case8MRow_391_bind)
              (Packed53.rangeOne case8MRow_392_bind)))
          (Packed53.rangeSplit 394
            (Packed53.rangeOne case8MRow_393_bind)
            (Packed53.rangeSplit 395
              (Packed53.rangeOne case8MRow_394_bind)
              (Packed53.rangeOne case8MRow_395_bind)))))
      (Packed53.rangeSplit 402
        (Packed53.rangeSplit 399
          (Packed53.rangeSplit 397
            (Packed53.rangeOne case8MRow_396_bind)
            (Packed53.rangeSplit 398
              (Packed53.rangeOne case8MRow_397_bind)
              (Packed53.rangeOne case8MRow_398_bind)))
          (Packed53.rangeSplit 400
            (Packed53.rangeOne case8MRow_399_bind)
            (Packed53.rangeSplit 401
              (Packed53.rangeOne case8MRow_400_bind)
              (Packed53.rangeOne case8MRow_401_bind))))
        (Packed53.rangeSplit 405
          (Packed53.rangeSplit 403
            (Packed53.rangeOne case8MRow_402_bind)
            (Packed53.rangeSplit 404
              (Packed53.rangeOne case8MRow_403_bind)
              (Packed53.rangeOne case8MRow_404_bind)))
          (Packed53.rangeSplit 407
            (Packed53.rangeSplit 406
              (Packed53.rangeOne case8MRow_405_bind)
              (Packed53.rangeOne case8MRow_406_bind))
            (Packed53.rangeSplit 408
              (Packed53.rangeOne case8MRow_407_bind)
              (Packed53.rangeOne case8MRow_408_bind))))))
    (Packed53.rangeSplit 421
      (Packed53.rangeSplit 415
        (Packed53.rangeSplit 412
          (Packed53.rangeSplit 410
            (Packed53.rangeOne case8MRow_409_bind)
            (Packed53.rangeSplit 411
              (Packed53.rangeOne case8MRow_410_bind)
              (Packed53.rangeOne case8MRow_411_bind)))
          (Packed53.rangeSplit 413
            (Packed53.rangeOne case8MRow_412_bind)
            (Packed53.rangeSplit 414
              (Packed53.rangeOne case8MRow_413_bind)
              (Packed53.rangeOne case8MRow_414_bind))))
        (Packed53.rangeSplit 418
          (Packed53.rangeSplit 416
            (Packed53.rangeOne case8MRow_415_bind)
            (Packed53.rangeSplit 417
              (Packed53.rangeOne case8MRow_416_bind)
              (Packed53.rangeOne case8MRow_417_bind)))
          (Packed53.rangeSplit 419
            (Packed53.rangeOne case8MRow_418_bind)
            (Packed53.rangeSplit 420
              (Packed53.rangeOne case8MRow_419_bind)
              (Packed53.rangeOne case8MRow_420_bind)))))
      (Packed53.rangeSplit 427
        (Packed53.rangeSplit 424
          (Packed53.rangeSplit 422
            (Packed53.rangeOne case8MRow_421_bind)
            (Packed53.rangeSplit 423
              (Packed53.rangeOne case8MRow_422_bind)
              (Packed53.rangeOne case8MRow_423_bind)))
          (Packed53.rangeSplit 425
            (Packed53.rangeOne case8MRow_424_bind)
            (Packed53.rangeSplit 426
              (Packed53.rangeOne case8MRow_425_bind)
              (Packed53.rangeOne case8MRow_426_bind))))
        (Packed53.rangeSplit 430
          (Packed53.rangeSplit 428
            (Packed53.rangeOne case8MRow_427_bind)
            (Packed53.rangeSplit 429
              (Packed53.rangeOne case8MRow_428_bind)
              (Packed53.rangeOne case8MRow_429_bind)))
          (Packed53.rangeSplit 432
            (Packed53.rangeSplit 431
              (Packed53.rangeOne case8MRow_430_bind)
              (Packed53.rangeOne case8MRow_431_bind))
            (Packed53.rangeSplit 433
              (Packed53.rangeOne case8MRow_432_bind)
              (Packed53.rangeOne case8MRow_433_bind)))))))

theorem case8Row_ok_c8 (i : ℕ) (h1 : 384 ≤ i) (h2 : i < 434) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MRows_8.getD (i - 384) []) case8NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 409
    (Packed53.rangeSplit 396
      (Packed53.rangeSplit 390
        (Packed53.rangeSplit 387
          (Packed53.rangeSplit 385
            (Packed53.rangeOne case8Row_384_ok)
            (Packed53.rangeSplit 386
              (Packed53.rangeOne case8Row_385_ok)
              (Packed53.rangeOne case8Row_386_ok)))
          (Packed53.rangeSplit 388
            (Packed53.rangeOne case8Row_387_ok)
            (Packed53.rangeSplit 389
              (Packed53.rangeOne case8Row_388_ok)
              (Packed53.rangeOne case8Row_389_ok))))
        (Packed53.rangeSplit 393
          (Packed53.rangeSplit 391
            (Packed53.rangeOne case8Row_390_ok)
            (Packed53.rangeSplit 392
              (Packed53.rangeOne case8Row_391_ok)
              (Packed53.rangeOne case8Row_392_ok)))
          (Packed53.rangeSplit 394
            (Packed53.rangeOne case8Row_393_ok)
            (Packed53.rangeSplit 395
              (Packed53.rangeOne case8Row_394_ok)
              (Packed53.rangeOne case8Row_395_ok)))))
      (Packed53.rangeSplit 402
        (Packed53.rangeSplit 399
          (Packed53.rangeSplit 397
            (Packed53.rangeOne case8Row_396_ok)
            (Packed53.rangeSplit 398
              (Packed53.rangeOne case8Row_397_ok)
              (Packed53.rangeOne case8Row_398_ok)))
          (Packed53.rangeSplit 400
            (Packed53.rangeOne case8Row_399_ok)
            (Packed53.rangeSplit 401
              (Packed53.rangeOne case8Row_400_ok)
              (Packed53.rangeOne case8Row_401_ok))))
        (Packed53.rangeSplit 405
          (Packed53.rangeSplit 403
            (Packed53.rangeOne case8Row_402_ok)
            (Packed53.rangeSplit 404
              (Packed53.rangeOne case8Row_403_ok)
              (Packed53.rangeOne case8Row_404_ok)))
          (Packed53.rangeSplit 407
            (Packed53.rangeSplit 406
              (Packed53.rangeOne case8Row_405_ok)
              (Packed53.rangeOne case8Row_406_ok))
            (Packed53.rangeSplit 408
              (Packed53.rangeOne case8Row_407_ok)
              (Packed53.rangeOne case8Row_408_ok))))))
    (Packed53.rangeSplit 421
      (Packed53.rangeSplit 415
        (Packed53.rangeSplit 412
          (Packed53.rangeSplit 410
            (Packed53.rangeOne case8Row_409_ok)
            (Packed53.rangeSplit 411
              (Packed53.rangeOne case8Row_410_ok)
              (Packed53.rangeOne case8Row_411_ok)))
          (Packed53.rangeSplit 413
            (Packed53.rangeOne case8Row_412_ok)
            (Packed53.rangeSplit 414
              (Packed53.rangeOne case8Row_413_ok)
              (Packed53.rangeOne case8Row_414_ok))))
        (Packed53.rangeSplit 418
          (Packed53.rangeSplit 416
            (Packed53.rangeOne case8Row_415_ok)
            (Packed53.rangeSplit 417
              (Packed53.rangeOne case8Row_416_ok)
              (Packed53.rangeOne case8Row_417_ok)))
          (Packed53.rangeSplit 419
            (Packed53.rangeOne case8Row_418_ok)
            (Packed53.rangeSplit 420
              (Packed53.rangeOne case8Row_419_ok)
              (Packed53.rangeOne case8Row_420_ok)))))
      (Packed53.rangeSplit 427
        (Packed53.rangeSplit 424
          (Packed53.rangeSplit 422
            (Packed53.rangeOne case8Row_421_ok)
            (Packed53.rangeSplit 423
              (Packed53.rangeOne case8Row_422_ok)
              (Packed53.rangeOne case8Row_423_ok)))
          (Packed53.rangeSplit 425
            (Packed53.rangeOne case8Row_424_ok)
            (Packed53.rangeSplit 426
              (Packed53.rangeOne case8Row_425_ok)
              (Packed53.rangeOne case8Row_426_ok))))
        (Packed53.rangeSplit 430
          (Packed53.rangeSplit 428
            (Packed53.rangeOne case8Row_427_ok)
            (Packed53.rangeSplit 429
              (Packed53.rangeOne case8Row_428_ok)
              (Packed53.rangeOne case8Row_429_ok)))
          (Packed53.rangeSplit 432
            (Packed53.rangeSplit 431
              (Packed53.rangeOne case8Row_430_ok)
              (Packed53.rangeOne case8Row_431_ok))
            (Packed53.rangeSplit 433
              (Packed53.rangeOne case8Row_432_ok)
              (Packed53.rangeOne case8Row_433_ok)))))))

end Conjectures.Erdos.P931
