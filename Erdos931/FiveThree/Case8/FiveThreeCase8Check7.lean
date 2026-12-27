module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case8.FiveThreeCase8NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case8MRow_350 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_350_bind : case8MRow_350 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_350_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 350 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_350_ok : checkLimbsB 32 4294967296 1009 1286 350 0 (spComb 0 case8MRow_350 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_351 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_351_bind : case8MRow_351 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_351_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 351 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_351_ok : checkLimbsB 32 4294967296 1009 1286 351 0 (spComb 0 case8MRow_351 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_352 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_352_bind : case8MRow_352 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_352_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 352 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_352_ok : checkLimbsB 32 4294967296 1009 1286 352 0 (spComb 0 case8MRow_352 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_353 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_353_bind : case8MRow_353 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_353_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 353 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_353_ok : checkLimbsB 32 4294967296 1009 1286 353 0 (spComb 0 case8MRow_353 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_354 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_354_bind : case8MRow_354 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_354_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 354 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_354_ok : checkLimbsB 32 4294967296 1009 1286 354 0 (spComb 0 case8MRow_354 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_355 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_355_bind : case8MRow_355 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_355_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 355 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_355_ok : checkLimbsB 32 4294967296 1009 1286 355 0 (spComb 0 case8MRow_355 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_356 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_356_bind : case8MRow_356 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_356_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 356 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_356_ok : checkLimbsB 32 4294967296 1009 1286 356 0 (spComb 0 case8MRow_356 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_357 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_357_bind : case8MRow_357 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_357_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 357 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_357_ok : checkLimbsB 32 4294967296 1009 1286 357 0 (spComb 0 case8MRow_357 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_358 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_358_bind : case8MRow_358 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_358_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 358 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_358_ok : checkLimbsB 32 4294967296 1009 1286 358 0 (spComb 0 case8MRow_358 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_359 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_359_bind : case8MRow_359 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_359_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 359 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_359_ok : checkLimbsB 32 4294967296 1009 1286 359 0 (spComb 0 case8MRow_359 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_360 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_360_bind : case8MRow_360 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_360_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 360 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_360_ok : checkLimbsB 32 4294967296 1009 1286 360 0 (spComb 0 case8MRow_360 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_361 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_361_bind : case8MRow_361 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_361_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 361 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_361_ok : checkLimbsB 32 4294967296 1009 1286 361 0 (spComb 0 case8MRow_361 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_362 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_362_bind : case8MRow_362 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_362_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 362 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_362_ok : checkLimbsB 32 4294967296 1009 1286 362 0 (spComb 0 case8MRow_362 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_363 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_363_bind : case8MRow_363 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_363_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 363 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_363_ok : checkLimbsB 32 4294967296 1009 1286 363 0 (spComb 0 case8MRow_363 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_364 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_364_bind : case8MRow_364 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_364_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 364 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_364_ok : checkLimbsB 32 4294967296 1009 1286 364 0 (spComb 0 case8MRow_364 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_365 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_365_bind : case8MRow_365 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_365_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 365 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_365_ok : checkLimbsB 32 4294967296 1009 1286 365 0 (spComb 0 case8MRow_365 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_366 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_366_bind : case8MRow_366 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_366_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 366 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_366_ok : checkLimbsB 32 4294967296 1009 1286 366 0 (spComb 0 case8MRow_366 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_367 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_367_bind : case8MRow_367 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_367_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 367 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_367_ok : checkLimbsB 32 4294967296 1009 1286 367 0 (spComb 0 case8MRow_367 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_368 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_368_bind : case8MRow_368 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_368_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 368 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_368_ok : checkLimbsB 32 4294967296 1009 1286 368 0 (spComb 0 case8MRow_368 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_369 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_369_bind : case8MRow_369 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_369_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 369 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_369_ok : checkLimbsB 32 4294967296 1009 1286 369 0 (spComb 0 case8MRow_369 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_370 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_370_bind : case8MRow_370 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_370_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 370 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_370_ok : checkLimbsB 32 4294967296 1009 1286 370 0 (spComb 0 case8MRow_370 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_371 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_371_bind : case8MRow_371 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_371_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 371 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_371_ok : checkLimbsB 32 4294967296 1009 1286 371 0 (spComb 0 case8MRow_371 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_372 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_372_bind : case8MRow_372 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_372_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 372 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_372_ok : checkLimbsB 32 4294967296 1009 1286 372 0 (spComb 0 case8MRow_372 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_373 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_373_bind : case8MRow_373 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_373_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 373 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_373_ok : checkLimbsB 32 4294967296 1009 1286 373 0 (spComb 0 case8MRow_373 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_374 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_374_bind : case8MRow_374 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_374_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 374 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_374_ok : checkLimbsB 32 4294967296 1009 1286 374 0 (spComb 0 case8MRow_374 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_375 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_375_bind : case8MRow_375 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_375_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 375 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_375_ok : checkLimbsB 32 4294967296 1009 1286 375 0 (spComb 0 case8MRow_375 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_376 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_376_bind : case8MRow_376 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_376_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 376 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_376_ok : checkLimbsB 32 4294967296 1009 1286 376 0 (spComb 0 case8MRow_376 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_377 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_377_bind : case8MRow_377 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_377_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 377 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_377_ok : checkLimbsB 32 4294967296 1009 1286 377 0 (spComb 0 case8MRow_377 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_378 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_378_bind : case8MRow_378 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_378_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 378 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_378_ok : checkLimbsB 32 4294967296 1009 1286 378 0 (spComb 0 case8MRow_378 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_379 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_379_bind : case8MRow_379 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_379_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 379 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_379_ok : checkLimbsB 32 4294967296 1009 1286 379 0 (spComb 0 case8MRow_379 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_380 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_380_bind : case8MRow_380 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_380_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 380 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_380_ok : checkLimbsB 32 4294967296 1009 1286 380 0 (spComb 0 case8MRow_380 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_381 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_381_bind : case8MRow_381 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_381_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 381 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_381_ok : checkLimbsB 32 4294967296 1009 1286 381 0 (spComb 0 case8MRow_381 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_382 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_382_bind : case8MRow_382 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_382_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 382 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_382_ok : checkLimbsB 32 4294967296 1009 1286 382 0 (spComb 0 case8MRow_382 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_383 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_383_bind : case8MRow_383 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_383_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 383 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_383_ok : checkLimbsB 32 4294967296 1009 1286 383 0 (spComb 0 case8MRow_383 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRows_7 : List (List ℕ) := [
  case8MRow_350, case8MRow_351, case8MRow_352, case8MRow_353, case8MRow_354, case8MRow_355, case8MRow_356, case8MRow_357,
  case8MRow_358, case8MRow_359, case8MRow_360, case8MRow_361, case8MRow_362, case8MRow_363, case8MRow_364, case8MRow_365,
  case8MRow_366, case8MRow_367, case8MRow_368, case8MRow_369, case8MRow_370, case8MRow_371, case8MRow_372, case8MRow_373,
  case8MRow_374, case8MRow_375, case8MRow_376, case8MRow_377, case8MRow_378, case8MRow_379, case8MRow_380, case8MRow_381,
  case8MRow_382, case8MRow_383
]
theorem case8MRows_7_len : case8MRows_7.length = 34 := by simp only [case8MRows_7, List.length_cons, List.length_nil]

theorem case8NBound_c7 (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 384) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 367
    (Packed53.rangeSplit 358
      (Packed53.rangeSplit 354
        (Packed53.rangeSplit 352
          (Packed53.rangeSplit 351
            (Packed53.rangeOne case8NBound_350_ok)
            (Packed53.rangeOne case8NBound_351_ok))
          (Packed53.rangeSplit 353
            (Packed53.rangeOne case8NBound_352_ok)
            (Packed53.rangeOne case8NBound_353_ok)))
        (Packed53.rangeSplit 356
          (Packed53.rangeSplit 355
            (Packed53.rangeOne case8NBound_354_ok)
            (Packed53.rangeOne case8NBound_355_ok))
          (Packed53.rangeSplit 357
            (Packed53.rangeOne case8NBound_356_ok)
            (Packed53.rangeOne case8NBound_357_ok))))
      (Packed53.rangeSplit 362
        (Packed53.rangeSplit 360
          (Packed53.rangeSplit 359
            (Packed53.rangeOne case8NBound_358_ok)
            (Packed53.rangeOne case8NBound_359_ok))
          (Packed53.rangeSplit 361
            (Packed53.rangeOne case8NBound_360_ok)
            (Packed53.rangeOne case8NBound_361_ok)))
        (Packed53.rangeSplit 364
          (Packed53.rangeSplit 363
            (Packed53.rangeOne case8NBound_362_ok)
            (Packed53.rangeOne case8NBound_363_ok))
          (Packed53.rangeSplit 365
            (Packed53.rangeOne case8NBound_364_ok)
            (Packed53.rangeSplit 366
              (Packed53.rangeOne case8NBound_365_ok)
              (Packed53.rangeOne case8NBound_366_ok))))))
    (Packed53.rangeSplit 375
      (Packed53.rangeSplit 371
        (Packed53.rangeSplit 369
          (Packed53.rangeSplit 368
            (Packed53.rangeOne case8NBound_367_ok)
            (Packed53.rangeOne case8NBound_368_ok))
          (Packed53.rangeSplit 370
            (Packed53.rangeOne case8NBound_369_ok)
            (Packed53.rangeOne case8NBound_370_ok)))
        (Packed53.rangeSplit 373
          (Packed53.rangeSplit 372
            (Packed53.rangeOne case8NBound_371_ok)
            (Packed53.rangeOne case8NBound_372_ok))
          (Packed53.rangeSplit 374
            (Packed53.rangeOne case8NBound_373_ok)
            (Packed53.rangeOne case8NBound_374_ok))))
      (Packed53.rangeSplit 379
        (Packed53.rangeSplit 377
          (Packed53.rangeSplit 376
            (Packed53.rangeOne case8NBound_375_ok)
            (Packed53.rangeOne case8NBound_376_ok))
          (Packed53.rangeSplit 378
            (Packed53.rangeOne case8NBound_377_ok)
            (Packed53.rangeOne case8NBound_378_ok)))
        (Packed53.rangeSplit 381
          (Packed53.rangeSplit 380
            (Packed53.rangeOne case8NBound_379_ok)
            (Packed53.rangeOne case8NBound_380_ok))
          (Packed53.rangeSplit 382
            (Packed53.rangeOne case8NBound_381_ok)
            (Packed53.rangeSplit 383
              (Packed53.rangeOne case8NBound_382_ok)
              (Packed53.rangeOne case8NBound_383_ok)))))))

theorem case8MRow_bind_c7 (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 384) :
    case8MRows_7.getD (i - 350) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 367
    (Packed53.rangeSplit 358
      (Packed53.rangeSplit 354
        (Packed53.rangeSplit 352
          (Packed53.rangeSplit 351
            (Packed53.rangeOne case8MRow_350_bind)
            (Packed53.rangeOne case8MRow_351_bind))
          (Packed53.rangeSplit 353
            (Packed53.rangeOne case8MRow_352_bind)
            (Packed53.rangeOne case8MRow_353_bind)))
        (Packed53.rangeSplit 356
          (Packed53.rangeSplit 355
            (Packed53.rangeOne case8MRow_354_bind)
            (Packed53.rangeOne case8MRow_355_bind))
          (Packed53.rangeSplit 357
            (Packed53.rangeOne case8MRow_356_bind)
            (Packed53.rangeOne case8MRow_357_bind))))
      (Packed53.rangeSplit 362
        (Packed53.rangeSplit 360
          (Packed53.rangeSplit 359
            (Packed53.rangeOne case8MRow_358_bind)
            (Packed53.rangeOne case8MRow_359_bind))
          (Packed53.rangeSplit 361
            (Packed53.rangeOne case8MRow_360_bind)
            (Packed53.rangeOne case8MRow_361_bind)))
        (Packed53.rangeSplit 364
          (Packed53.rangeSplit 363
            (Packed53.rangeOne case8MRow_362_bind)
            (Packed53.rangeOne case8MRow_363_bind))
          (Packed53.rangeSplit 365
            (Packed53.rangeOne case8MRow_364_bind)
            (Packed53.rangeSplit 366
              (Packed53.rangeOne case8MRow_365_bind)
              (Packed53.rangeOne case8MRow_366_bind))))))
    (Packed53.rangeSplit 375
      (Packed53.rangeSplit 371
        (Packed53.rangeSplit 369
          (Packed53.rangeSplit 368
            (Packed53.rangeOne case8MRow_367_bind)
            (Packed53.rangeOne case8MRow_368_bind))
          (Packed53.rangeSplit 370
            (Packed53.rangeOne case8MRow_369_bind)
            (Packed53.rangeOne case8MRow_370_bind)))
        (Packed53.rangeSplit 373
          (Packed53.rangeSplit 372
            (Packed53.rangeOne case8MRow_371_bind)
            (Packed53.rangeOne case8MRow_372_bind))
          (Packed53.rangeSplit 374
            (Packed53.rangeOne case8MRow_373_bind)
            (Packed53.rangeOne case8MRow_374_bind))))
      (Packed53.rangeSplit 379
        (Packed53.rangeSplit 377
          (Packed53.rangeSplit 376
            (Packed53.rangeOne case8MRow_375_bind)
            (Packed53.rangeOne case8MRow_376_bind))
          (Packed53.rangeSplit 378
            (Packed53.rangeOne case8MRow_377_bind)
            (Packed53.rangeOne case8MRow_378_bind)))
        (Packed53.rangeSplit 381
          (Packed53.rangeSplit 380
            (Packed53.rangeOne case8MRow_379_bind)
            (Packed53.rangeOne case8MRow_380_bind))
          (Packed53.rangeSplit 382
            (Packed53.rangeOne case8MRow_381_bind)
            (Packed53.rangeSplit 383
              (Packed53.rangeOne case8MRow_382_bind)
              (Packed53.rangeOne case8MRow_383_bind)))))))

theorem case8Row_ok_c7 (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 384) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MRows_7.getD (i - 350) []) case8NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 367
    (Packed53.rangeSplit 358
      (Packed53.rangeSplit 354
        (Packed53.rangeSplit 352
          (Packed53.rangeSplit 351
            (Packed53.rangeOne case8Row_350_ok)
            (Packed53.rangeOne case8Row_351_ok))
          (Packed53.rangeSplit 353
            (Packed53.rangeOne case8Row_352_ok)
            (Packed53.rangeOne case8Row_353_ok)))
        (Packed53.rangeSplit 356
          (Packed53.rangeSplit 355
            (Packed53.rangeOne case8Row_354_ok)
            (Packed53.rangeOne case8Row_355_ok))
          (Packed53.rangeSplit 357
            (Packed53.rangeOne case8Row_356_ok)
            (Packed53.rangeOne case8Row_357_ok))))
      (Packed53.rangeSplit 362
        (Packed53.rangeSplit 360
          (Packed53.rangeSplit 359
            (Packed53.rangeOne case8Row_358_ok)
            (Packed53.rangeOne case8Row_359_ok))
          (Packed53.rangeSplit 361
            (Packed53.rangeOne case8Row_360_ok)
            (Packed53.rangeOne case8Row_361_ok)))
        (Packed53.rangeSplit 364
          (Packed53.rangeSplit 363
            (Packed53.rangeOne case8Row_362_ok)
            (Packed53.rangeOne case8Row_363_ok))
          (Packed53.rangeSplit 365
            (Packed53.rangeOne case8Row_364_ok)
            (Packed53.rangeSplit 366
              (Packed53.rangeOne case8Row_365_ok)
              (Packed53.rangeOne case8Row_366_ok))))))
    (Packed53.rangeSplit 375
      (Packed53.rangeSplit 371
        (Packed53.rangeSplit 369
          (Packed53.rangeSplit 368
            (Packed53.rangeOne case8Row_367_ok)
            (Packed53.rangeOne case8Row_368_ok))
          (Packed53.rangeSplit 370
            (Packed53.rangeOne case8Row_369_ok)
            (Packed53.rangeOne case8Row_370_ok)))
        (Packed53.rangeSplit 373
          (Packed53.rangeSplit 372
            (Packed53.rangeOne case8Row_371_ok)
            (Packed53.rangeOne case8Row_372_ok))
          (Packed53.rangeSplit 374
            (Packed53.rangeOne case8Row_373_ok)
            (Packed53.rangeOne case8Row_374_ok))))
      (Packed53.rangeSplit 379
        (Packed53.rangeSplit 377
          (Packed53.rangeSplit 376
            (Packed53.rangeOne case8Row_375_ok)
            (Packed53.rangeOne case8Row_376_ok))
          (Packed53.rangeSplit 378
            (Packed53.rangeOne case8Row_377_ok)
            (Packed53.rangeOne case8Row_378_ok)))
        (Packed53.rangeSplit 381
          (Packed53.rangeSplit 380
            (Packed53.rangeOne case8Row_379_ok)
            (Packed53.rangeOne case8Row_380_ok))
          (Packed53.rangeSplit 382
            (Packed53.rangeOne case8Row_381_ok)
            (Packed53.rangeSplit 383
              (Packed53.rangeOne case8Row_382_ok)
              (Packed53.rangeOne case8Row_383_ok)))))))

end Conjectures.Erdos.P931
