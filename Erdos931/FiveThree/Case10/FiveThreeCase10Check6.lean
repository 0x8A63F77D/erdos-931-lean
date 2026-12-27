module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case10.FiveThreeCase10NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case10MRow_360 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_360_bind : case10MRow_360 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_360_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 360 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_360_ok : checkLimbsB 32 4294967296 1009 1017 360 0 (spComb 0 case10MRow_360 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_361 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_361_bind : case10MRow_361 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_361_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 361 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_361_ok : checkLimbsB 32 4294967296 1009 1017 361 0 (spComb 0 case10MRow_361 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_362 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_362_bind : case10MRow_362 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_362_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 362 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_362_ok : checkLimbsB 32 4294967296 1009 1017 362 0 (spComb 0 case10MRow_362 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_363 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_363_bind : case10MRow_363 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_363_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 363 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_363_ok : checkLimbsB 32 4294967296 1009 1017 363 0 (spComb 0 case10MRow_363 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_364 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_364_bind : case10MRow_364 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_364_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 364 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_364_ok : checkLimbsB 32 4294967296 1009 1017 364 0 (spComb 0 case10MRow_364 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_365 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_365_bind : case10MRow_365 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_365_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 365 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_365_ok : checkLimbsB 32 4294967296 1009 1017 365 0 (spComb 0 case10MRow_365 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_366 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_366_bind : case10MRow_366 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_366_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 366 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_366_ok : checkLimbsB 32 4294967296 1009 1017 366 0 (spComb 0 case10MRow_366 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_367 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_367_bind : case10MRow_367 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_367_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 367 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_367_ok : checkLimbsB 32 4294967296 1009 1017 367 0 (spComb 0 case10MRow_367 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_368 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_368_bind : case10MRow_368 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_368_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 368 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_368_ok : checkLimbsB 32 4294967296 1009 1017 368 0 (spComb 0 case10MRow_368 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_369 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_369_bind : case10MRow_369 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_369_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 369 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_369_ok : checkLimbsB 32 4294967296 1009 1017 369 0 (spComb 0 case10MRow_369 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_370 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_370_bind : case10MRow_370 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_370_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 370 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_370_ok : checkLimbsB 32 4294967296 1009 1017 370 0 (spComb 0 case10MRow_370 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_371 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_371_bind : case10MRow_371 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_371_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 371 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_371_ok : checkLimbsB 32 4294967296 1009 1017 371 0 (spComb 0 case10MRow_371 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_372 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_372_bind : case10MRow_372 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_372_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 372 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_372_ok : checkLimbsB 32 4294967296 1009 1017 372 0 (spComb 0 case10MRow_372 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_373 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_373_bind : case10MRow_373 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_373_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 373 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_373_ok : checkLimbsB 32 4294967296 1009 1017 373 0 (spComb 0 case10MRow_373 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_374 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_374_bind : case10MRow_374 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_374_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 374 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_374_ok : checkLimbsB 32 4294967296 1009 1017 374 0 (spComb 0 case10MRow_374 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_375 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_375_bind : case10MRow_375 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_375_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 375 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_375_ok : checkLimbsB 32 4294967296 1009 1017 375 0 (spComb 0 case10MRow_375 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_376 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_376_bind : case10MRow_376 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_376_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 376 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_376_ok : checkLimbsB 32 4294967296 1009 1017 376 0 (spComb 0 case10MRow_376 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_377 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_377_bind : case10MRow_377 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_377_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 377 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_377_ok : checkLimbsB 32 4294967296 1009 1017 377 0 (spComb 0 case10MRow_377 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_378 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_378_bind : case10MRow_378 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_378_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 378 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_378_ok : checkLimbsB 32 4294967296 1009 1017 378 0 (spComb 0 case10MRow_378 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_379 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_379_bind : case10MRow_379 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_379_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 379 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_379_ok : checkLimbsB 32 4294967296 1009 1017 379 0 (spComb 0 case10MRow_379 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_380 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_380_bind : case10MRow_380 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_380_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 380 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_380_ok : checkLimbsB 32 4294967296 1009 1017 380 0 (spComb 0 case10MRow_380 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_381 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_381_bind : case10MRow_381 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_381_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 381 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_381_ok : checkLimbsB 32 4294967296 1009 1017 381 0 (spComb 0 case10MRow_381 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_382 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_382_bind : case10MRow_382 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_382_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 382 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_382_ok : checkLimbsB 32 4294967296 1009 1017 382 0 (spComb 0 case10MRow_382 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_383 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_383_bind : case10MRow_383 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_383_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 383 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_383_ok : checkLimbsB 32 4294967296 1009 1017 383 0 (spComb 0 case10MRow_383 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_384 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_384_bind : case10MRow_384 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_384_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 384 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_384_ok : checkLimbsB 32 4294967296 1009 1017 384 0 (spComb 0 case10MRow_384 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_385 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_385_bind : case10MRow_385 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_385_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 385 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_385_ok : checkLimbsB 32 4294967296 1009 1017 385 0 (spComb 0 case10MRow_385 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_386 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_386_bind : case10MRow_386 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_386_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 386 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_386_ok : checkLimbsB 32 4294967296 1009 1017 386 0 (spComb 0 case10MRow_386 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_387 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_387_bind : case10MRow_387 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_387_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 387 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_387_ok : checkLimbsB 32 4294967296 1009 1017 387 0 (spComb 0 case10MRow_387 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_388 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_388_bind : case10MRow_388 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_388_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 388 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_388_ok : checkLimbsB 32 4294967296 1009 1017 388 0 (spComb 0 case10MRow_388 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_389 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_389_bind : case10MRow_389 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_389_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 389 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_389_ok : checkLimbsB 32 4294967296 1009 1017 389 0 (spComb 0 case10MRow_389 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_390 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_390_bind : case10MRow_390 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_390_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 390 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_390_ok : checkLimbsB 32 4294967296 1009 1017 390 0 (spComb 0 case10MRow_390 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_391 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_391_bind : case10MRow_391 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_391_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 391 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_391_ok : checkLimbsB 32 4294967296 1009 1017 391 0 (spComb 0 case10MRow_391 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_392 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_392_bind : case10MRow_392 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_392_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 392 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_392_ok : checkLimbsB 32 4294967296 1009 1017 392 0 (spComb 0 case10MRow_392 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_393 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_393_bind : case10MRow_393 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_393_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 393 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_393_ok : checkLimbsB 32 4294967296 1009 1017 393 0 (spComb 0 case10MRow_393 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_394 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_394_bind : case10MRow_394 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_394_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 394 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_394_ok : checkLimbsB 32 4294967296 1009 1017 394 0 (spComb 0 case10MRow_394 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_395 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_395_bind : case10MRow_395 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_395_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 395 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_395_ok : checkLimbsB 32 4294967296 1009 1017 395 0 (spComb 0 case10MRow_395 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_396 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_396_bind : case10MRow_396 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_396_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 396 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_396_ok : checkLimbsB 32 4294967296 1009 1017 396 0 (spComb 0 case10MRow_396 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_397 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_397_bind : case10MRow_397 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_397_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 397 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_397_ok : checkLimbsB 32 4294967296 1009 1017 397 0 (spComb 0 case10MRow_397 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_398 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_398_bind : case10MRow_398 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_398_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 398 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_398_ok : checkLimbsB 32 4294967296 1009 1017 398 0 (spComb 0 case10MRow_398 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_399 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_399_bind : case10MRow_399 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_399_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 399 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_399_ok : checkLimbsB 32 4294967296 1009 1017 399 0 (spComb 0 case10MRow_399 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_400 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_400_bind : case10MRow_400 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_400_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 400 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_400_ok : checkLimbsB 32 4294967296 1009 1017 400 0 (spComb 0 case10MRow_400 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_401 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_401_bind : case10MRow_401 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_401_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 401 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_401_ok : checkLimbsB 32 4294967296 1009 1017 401 0 (spComb 0 case10MRow_401 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_402 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_402_bind : case10MRow_402 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_402_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 402 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_402_ok : checkLimbsB 32 4294967296 1009 1017 402 0 (spComb 0 case10MRow_402 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_403 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_403_bind : case10MRow_403 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_403_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 403 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_403_ok : checkLimbsB 32 4294967296 1009 1017 403 0 (spComb 0 case10MRow_403 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_404 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_404_bind : case10MRow_404 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_404_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 404 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_404_ok : checkLimbsB 32 4294967296 1009 1017 404 0 (spComb 0 case10MRow_404 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_405 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_405_bind : case10MRow_405 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_405_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 405 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_405_ok : checkLimbsB 32 4294967296 1009 1017 405 0 (spComb 0 case10MRow_405 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_406 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_406_bind : case10MRow_406 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_406_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 406 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_406_ok : checkLimbsB 32 4294967296 1009 1017 406 0 (spComb 0 case10MRow_406 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_407 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_407_bind : case10MRow_407 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_407_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 407 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_407_ok : checkLimbsB 32 4294967296 1009 1017 407 0 (spComb 0 case10MRow_407 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_408 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_408_bind : case10MRow_408 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_408_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 408 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_408_ok : checkLimbsB 32 4294967296 1009 1017 408 0 (spComb 0 case10MRow_408 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_409 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_409_bind : case10MRow_409 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_409_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 409 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_409_ok : checkLimbsB 32 4294967296 1009 1017 409 0 (spComb 0 case10MRow_409 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_410 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_410_bind : case10MRow_410 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_410_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 410 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_410_ok : checkLimbsB 32 4294967296 1009 1017 410 0 (spComb 0 case10MRow_410 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_411 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_411_bind : case10MRow_411 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_411_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 411 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_411_ok : checkLimbsB 32 4294967296 1009 1017 411 0 (spComb 0 case10MRow_411 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_412 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_412_bind : case10MRow_412 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_412_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 412 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_412_ok : checkLimbsB 32 4294967296 1009 1017 412 0 (spComb 0 case10MRow_412 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_413 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_413_bind : case10MRow_413 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_413_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 413 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_413_ok : checkLimbsB 32 4294967296 1009 1017 413 0 (spComb 0 case10MRow_413 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_414 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_414_bind : case10MRow_414 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_414_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 414 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_414_ok : checkLimbsB 32 4294967296 1009 1017 414 0 (spComb 0 case10MRow_414 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_415 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_415_bind : case10MRow_415 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_415_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 415 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_415_ok : checkLimbsB 32 4294967296 1009 1017 415 0 (spComb 0 case10MRow_415 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_416 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_416_bind : case10MRow_416 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_416_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 416 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_416_ok : checkLimbsB 32 4294967296 1009 1017 416 0 (spComb 0 case10MRow_416 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_417 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_417_bind : case10MRow_417 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_417_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 417 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_417_ok : checkLimbsB 32 4294967296 1009 1017 417 0 (spComb 0 case10MRow_417 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_418 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_418_bind : case10MRow_418 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_418_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 418 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_418_ok : checkLimbsB 32 4294967296 1009 1017 418 0 (spComb 0 case10MRow_418 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_419 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 419 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_419_bind : case10MRow_419 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 419 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_419_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 419 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_419_ok : checkLimbsB 32 4294967296 1009 1017 419 0 (spComb 0 case10MRow_419 case10NPacked) = true := case10Product (by decide +kernel)

end Conjectures.Erdos.P931
