module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_360 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_360_bind : case9MRow_360 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_360_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 360 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_360_ok : checkLimbsB 32 4294967296 1009 1919 360 0 (spComb 0 case9MRow_360 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_361 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_361_bind : case9MRow_361 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_361_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 361 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_361_ok : checkLimbsB 32 4294967296 1009 1919 361 0 (spComb 0 case9MRow_361 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_362 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_362_bind : case9MRow_362 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_362_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 362 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_362_ok : checkLimbsB 32 4294967296 1009 1919 362 0 (spComb 0 case9MRow_362 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_363 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_363_bind : case9MRow_363 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_363_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 363 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_363_ok : checkLimbsB 32 4294967296 1009 1919 363 0 (spComb 0 case9MRow_363 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_364 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_364_bind : case9MRow_364 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_364_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 364 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_364_ok : checkLimbsB 32 4294967296 1009 1919 364 0 (spComb 0 case9MRow_364 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_365 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_365_bind : case9MRow_365 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_365_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 365 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_365_ok : checkLimbsB 32 4294967296 1009 1919 365 0 (spComb 0 case9MRow_365 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_366 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_366_bind : case9MRow_366 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_366_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 366 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_366_ok : checkLimbsB 32 4294967296 1009 1919 366 0 (spComb 0 case9MRow_366 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_367 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_367_bind : case9MRow_367 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_367_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 367 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_367_ok : checkLimbsB 32 4294967296 1009 1919 367 0 (spComb 0 case9MRow_367 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_368 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_368_bind : case9MRow_368 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_368_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 368 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_368_ok : checkLimbsB 32 4294967296 1009 1919 368 0 (spComb 0 case9MRow_368 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_369 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_369_bind : case9MRow_369 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_369_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 369 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_369_ok : checkLimbsB 32 4294967296 1009 1919 369 0 (spComb 0 case9MRow_369 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_370 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_370_bind : case9MRow_370 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_370_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 370 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_370_ok : checkLimbsB 32 4294967296 1009 1919 370 0 (spComb 0 case9MRow_370 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_371 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_371_bind : case9MRow_371 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_371_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 371 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_371_ok : checkLimbsB 32 4294967296 1009 1919 371 0 (spComb 0 case9MRow_371 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_372 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_372_bind : case9MRow_372 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_372_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 372 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_372_ok : checkLimbsB 32 4294967296 1009 1919 372 0 (spComb 0 case9MRow_372 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_373 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_373_bind : case9MRow_373 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_373_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 373 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_373_ok : checkLimbsB 32 4294967296 1009 1919 373 0 (spComb 0 case9MRow_373 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_374 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_374_bind : case9MRow_374 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_374_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 374 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_374_ok : checkLimbsB 32 4294967296 1009 1919 374 0 (spComb 0 case9MRow_374 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_375 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_375_bind : case9MRow_375 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_375_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 375 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_375_ok : checkLimbsB 32 4294967296 1009 1919 375 0 (spComb 0 case9MRow_375 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_376 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_376_bind : case9MRow_376 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_376_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 376 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_376_ok : checkLimbsB 32 4294967296 1009 1919 376 0 (spComb 0 case9MRow_376 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_377 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_377_bind : case9MRow_377 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_377_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 377 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_377_ok : checkLimbsB 32 4294967296 1009 1919 377 0 (spComb 0 case9MRow_377 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_378 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_378_bind : case9MRow_378 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_378_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 378 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_378_ok : checkLimbsB 32 4294967296 1009 1919 378 0 (spComb 0 case9MRow_378 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_379 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_379_bind : case9MRow_379 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_379_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 379 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_379_ok : checkLimbsB 32 4294967296 1009 1919 379 0 (spComb 0 case9MRow_379 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_380 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_380_bind : case9MRow_380 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_380_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 380 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_380_ok : checkLimbsB 32 4294967296 1009 1919 380 0 (spComb 0 case9MRow_380 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_381 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_381_bind : case9MRow_381 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_381_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 381 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_381_ok : checkLimbsB 32 4294967296 1009 1919 381 0 (spComb 0 case9MRow_381 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_382 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_382_bind : case9MRow_382 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_382_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 382 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_382_ok : checkLimbsB 32 4294967296 1009 1919 382 0 (spComb 0 case9MRow_382 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_383 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_383_bind : case9MRow_383 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_383_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 383 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_383_ok : checkLimbsB 32 4294967296 1009 1919 383 0 (spComb 0 case9MRow_383 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_384 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_384_bind : case9MRow_384 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_384_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 384 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_384_ok : checkLimbsB 32 4294967296 1009 1919 384 0 (spComb 0 case9MRow_384 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_385 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_385_bind : case9MRow_385 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_385_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 385 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_385_ok : checkLimbsB 32 4294967296 1009 1919 385 0 (spComb 0 case9MRow_385 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_386 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_386_bind : case9MRow_386 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_386_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 386 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_386_ok : checkLimbsB 32 4294967296 1009 1919 386 0 (spComb 0 case9MRow_386 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_387 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_387_bind : case9MRow_387 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_387_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 387 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_387_ok : checkLimbsB 32 4294967296 1009 1919 387 0 (spComb 0 case9MRow_387 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_388 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_388_bind : case9MRow_388 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_388_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 388 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_388_ok : checkLimbsB 32 4294967296 1009 1919 388 0 (spComb 0 case9MRow_388 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_389 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_389_bind : case9MRow_389 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_389_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 389 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_389_ok : checkLimbsB 32 4294967296 1009 1919 389 0 (spComb 0 case9MRow_389 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_390 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_390_bind : case9MRow_390 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_390_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 390 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_390_ok : checkLimbsB 32 4294967296 1009 1919 390 0 (spComb 0 case9MRow_390 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_391 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_391_bind : case9MRow_391 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_391_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 391 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_391_ok : checkLimbsB 32 4294967296 1009 1919 391 0 (spComb 0 case9MRow_391 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_392 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_392_bind : case9MRow_392 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_392_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 392 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_392_ok : checkLimbsB 32 4294967296 1009 1919 392 0 (spComb 0 case9MRow_392 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_393 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_393_bind : case9MRow_393 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_393_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 393 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_393_ok : checkLimbsB 32 4294967296 1009 1919 393 0 (spComb 0 case9MRow_393 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_394 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_394_bind : case9MRow_394 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_394_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 394 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_394_ok : checkLimbsB 32 4294967296 1009 1919 394 0 (spComb 0 case9MRow_394 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_395 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_395_bind : case9MRow_395 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_395_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 395 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_395_ok : checkLimbsB 32 4294967296 1009 1919 395 0 (spComb 0 case9MRow_395 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_396 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_396_bind : case9MRow_396 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_396_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 396 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_396_ok : checkLimbsB 32 4294967296 1009 1919 396 0 (spComb 0 case9MRow_396 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_397 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_397_bind : case9MRow_397 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_397_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 397 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_397_ok : checkLimbsB 32 4294967296 1009 1919 397 0 (spComb 0 case9MRow_397 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_398 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_398_bind : case9MRow_398 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_398_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 398 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_398_ok : checkLimbsB 32 4294967296 1009 1919 398 0 (spComb 0 case9MRow_398 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_399 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_399_bind : case9MRow_399 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_399_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 399 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_399_ok : checkLimbsB 32 4294967296 1009 1919 399 0 (spComb 0 case9MRow_399 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_400 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_400_bind : case9MRow_400 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_400_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 400 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_400_ok : checkLimbsB 32 4294967296 1009 1919 400 0 (spComb 0 case9MRow_400 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_401 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_401_bind : case9MRow_401 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_401_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 401 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_401_ok : checkLimbsB 32 4294967296 1009 1919 401 0 (spComb 0 case9MRow_401 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_402 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_402_bind : case9MRow_402 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_402_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 402 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_402_ok : checkLimbsB 32 4294967296 1009 1919 402 0 (spComb 0 case9MRow_402 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_403 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_403_bind : case9MRow_403 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_403_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 403 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_403_ok : checkLimbsB 32 4294967296 1009 1919 403 0 (spComb 0 case9MRow_403 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_404 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_404_bind : case9MRow_404 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_404_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 404 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_404_ok : checkLimbsB 32 4294967296 1009 1919 404 0 (spComb 0 case9MRow_404 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
