module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_350 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_350_bind : case5MRow_350 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_350_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 350 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_350_ok : checkLimbsB 32 4294967296 1009 1397 350 0 (spComb 0 case5MRow_350 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_351 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_351_bind : case5MRow_351 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_351_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 351 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_351_ok : checkLimbsB 32 4294967296 1009 1397 351 0 (spComb 0 case5MRow_351 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_352 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_352_bind : case5MRow_352 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_352_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 352 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_352_ok : checkLimbsB 32 4294967296 1009 1397 352 0 (spComb 0 case5MRow_352 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_353 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_353_bind : case5MRow_353 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_353_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 353 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_353_ok : checkLimbsB 32 4294967296 1009 1397 353 0 (spComb 0 case5MRow_353 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_354 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_354_bind : case5MRow_354 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_354_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 354 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_354_ok : checkLimbsB 32 4294967296 1009 1397 354 0 (spComb 0 case5MRow_354 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_355 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_355_bind : case5MRow_355 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_355_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 355 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_355_ok : checkLimbsB 32 4294967296 1009 1397 355 0 (spComb 0 case5MRow_355 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_356 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_356_bind : case5MRow_356 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_356_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 356 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_356_ok : checkLimbsB 32 4294967296 1009 1397 356 0 (spComb 0 case5MRow_356 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_357 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_357_bind : case5MRow_357 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_357_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 357 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_357_ok : checkLimbsB 32 4294967296 1009 1397 357 0 (spComb 0 case5MRow_357 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_358 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_358_bind : case5MRow_358 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_358_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 358 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_358_ok : checkLimbsB 32 4294967296 1009 1397 358 0 (spComb 0 case5MRow_358 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_359 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_359_bind : case5MRow_359 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_359_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 359 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_359_ok : checkLimbsB 32 4294967296 1009 1397 359 0 (spComb 0 case5MRow_359 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_360 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_360_bind : case5MRow_360 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_360_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 360 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_360_ok : checkLimbsB 32 4294967296 1009 1397 360 0 (spComb 0 case5MRow_360 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_361 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_361_bind : case5MRow_361 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_361_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 361 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_361_ok : checkLimbsB 32 4294967296 1009 1397 361 0 (spComb 0 case5MRow_361 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_362 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_362_bind : case5MRow_362 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_362_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 362 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_362_ok : checkLimbsB 32 4294967296 1009 1397 362 0 (spComb 0 case5MRow_362 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_363 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_363_bind : case5MRow_363 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_363_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 363 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_363_ok : checkLimbsB 32 4294967296 1009 1397 363 0 (spComb 0 case5MRow_363 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_364 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_364_bind : case5MRow_364 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_364_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 364 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_364_ok : checkLimbsB 32 4294967296 1009 1397 364 0 (spComb 0 case5MRow_364 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_365 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_365_bind : case5MRow_365 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_365_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 365 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_365_ok : checkLimbsB 32 4294967296 1009 1397 365 0 (spComb 0 case5MRow_365 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_366 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_366_bind : case5MRow_366 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_366_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 366 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_366_ok : checkLimbsB 32 4294967296 1009 1397 366 0 (spComb 0 case5MRow_366 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_367 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_367_bind : case5MRow_367 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_367_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 367 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_367_ok : checkLimbsB 32 4294967296 1009 1397 367 0 (spComb 0 case5MRow_367 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_368 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_368_bind : case5MRow_368 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_368_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 368 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_368_ok : checkLimbsB 32 4294967296 1009 1397 368 0 (spComb 0 case5MRow_368 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_369 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_369_bind : case5MRow_369 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_369_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 369 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_369_ok : checkLimbsB 32 4294967296 1009 1397 369 0 (spComb 0 case5MRow_369 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_370 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_370_bind : case5MRow_370 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_370_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 370 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_370_ok : checkLimbsB 32 4294967296 1009 1397 370 0 (spComb 0 case5MRow_370 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_371 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_371_bind : case5MRow_371 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_371_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 371 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_371_ok : checkLimbsB 32 4294967296 1009 1397 371 0 (spComb 0 case5MRow_371 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_372 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_372_bind : case5MRow_372 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_372_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 372 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_372_ok : checkLimbsB 32 4294967296 1009 1397 372 0 (spComb 0 case5MRow_372 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_373 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_373_bind : case5MRow_373 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_373_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 373 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_373_ok : checkLimbsB 32 4294967296 1009 1397 373 0 (spComb 0 case5MRow_373 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_374 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_374_bind : case5MRow_374 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_374_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 374 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_374_ok : checkLimbsB 32 4294967296 1009 1397 374 0 (spComb 0 case5MRow_374 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_375 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_375_bind : case5MRow_375 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_375_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 375 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_375_ok : checkLimbsB 32 4294967296 1009 1397 375 0 (spComb 0 case5MRow_375 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_376 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_376_bind : case5MRow_376 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_376_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 376 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_376_ok : checkLimbsB 32 4294967296 1009 1397 376 0 (spComb 0 case5MRow_376 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_377 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_377_bind : case5MRow_377 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_377_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 377 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_377_ok : checkLimbsB 32 4294967296 1009 1397 377 0 (spComb 0 case5MRow_377 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_378 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_378_bind : case5MRow_378 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_378_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 378 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_378_ok : checkLimbsB 32 4294967296 1009 1397 378 0 (spComb 0 case5MRow_378 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_379 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_379_bind : case5MRow_379 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_379_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 379 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_379_ok : checkLimbsB 32 4294967296 1009 1397 379 0 (spComb 0 case5MRow_379 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_380 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_380_bind : case5MRow_380 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_380_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 380 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_380_ok : checkLimbsB 32 4294967296 1009 1397 380 0 (spComb 0 case5MRow_380 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_381 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_381_bind : case5MRow_381 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_381_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 381 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_381_ok : checkLimbsB 32 4294967296 1009 1397 381 0 (spComb 0 case5MRow_381 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_382 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_382_bind : case5MRow_382 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_382_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 382 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_382_ok : checkLimbsB 32 4294967296 1009 1397 382 0 (spComb 0 case5MRow_382 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_383 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_383_bind : case5MRow_383 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_383_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 383 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_383_ok : checkLimbsB 32 4294967296 1009 1397 383 0 (spComb 0 case5MRow_383 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_384 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_384_bind : case5MRow_384 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_384_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 384 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_384_ok : checkLimbsB 32 4294967296 1009 1397 384 0 (spComb 0 case5MRow_384 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_385 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_385_bind : case5MRow_385 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_385_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 385 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_385_ok : checkLimbsB 32 4294967296 1009 1397 385 0 (spComb 0 case5MRow_385 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_386 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_386_bind : case5MRow_386 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_386_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 386 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_386_ok : checkLimbsB 32 4294967296 1009 1397 386 0 (spComb 0 case5MRow_386 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_387 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_387_bind : case5MRow_387 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_387_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 387 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_387_ok : checkLimbsB 32 4294967296 1009 1397 387 0 (spComb 0 case5MRow_387 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_388 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_388_bind : case5MRow_388 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_388_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 388 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_388_ok : checkLimbsB 32 4294967296 1009 1397 388 0 (spComb 0 case5MRow_388 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_7 : List (List ℕ) := [
  case5MRow_350, case5MRow_351, case5MRow_352, case5MRow_353, case5MRow_354, case5MRow_355, case5MRow_356, case5MRow_357,
  case5MRow_358, case5MRow_359, case5MRow_360, case5MRow_361, case5MRow_362, case5MRow_363, case5MRow_364, case5MRow_365,
  case5MRow_366, case5MRow_367, case5MRow_368, case5MRow_369, case5MRow_370, case5MRow_371, case5MRow_372, case5MRow_373,
  case5MRow_374, case5MRow_375, case5MRow_376, case5MRow_377, case5MRow_378, case5MRow_379, case5MRow_380, case5MRow_381,
  case5MRow_382, case5MRow_383, case5MRow_384, case5MRow_385, case5MRow_386, case5MRow_387, case5MRow_388
]
theorem case5MRows_7_len : case5MRows_7.length = 39 := by simp only [case5MRows_7, List.length_cons, List.length_nil]

theorem case5NBound_c7 (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 389) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 369
    (Packed53.rangeSplit 359
      (Packed53.rangeSplit 354
        (Packed53.rangeSplit 352
          (Packed53.rangeSplit 351
            (Packed53.rangeOne case5NBound_350_ok)
            (Packed53.rangeOne case5NBound_351_ok))
          (Packed53.rangeSplit 353
            (Packed53.rangeOne case5NBound_352_ok)
            (Packed53.rangeOne case5NBound_353_ok)))
        (Packed53.rangeSplit 356
          (Packed53.rangeSplit 355
            (Packed53.rangeOne case5NBound_354_ok)
            (Packed53.rangeOne case5NBound_355_ok))
          (Packed53.rangeSplit 357
            (Packed53.rangeOne case5NBound_356_ok)
            (Packed53.rangeSplit 358
              (Packed53.rangeOne case5NBound_357_ok)
              (Packed53.rangeOne case5NBound_358_ok)))))
      (Packed53.rangeSplit 364
        (Packed53.rangeSplit 361
          (Packed53.rangeSplit 360
            (Packed53.rangeOne case5NBound_359_ok)
            (Packed53.rangeOne case5NBound_360_ok))
          (Packed53.rangeSplit 362
            (Packed53.rangeOne case5NBound_361_ok)
            (Packed53.rangeSplit 363
              (Packed53.rangeOne case5NBound_362_ok)
              (Packed53.rangeOne case5NBound_363_ok))))
        (Packed53.rangeSplit 366
          (Packed53.rangeSplit 365
            (Packed53.rangeOne case5NBound_364_ok)
            (Packed53.rangeOne case5NBound_365_ok))
          (Packed53.rangeSplit 367
            (Packed53.rangeOne case5NBound_366_ok)
            (Packed53.rangeSplit 368
              (Packed53.rangeOne case5NBound_367_ok)
              (Packed53.rangeOne case5NBound_368_ok))))))
    (Packed53.rangeSplit 379
      (Packed53.rangeSplit 374
        (Packed53.rangeSplit 371
          (Packed53.rangeSplit 370
            (Packed53.rangeOne case5NBound_369_ok)
            (Packed53.rangeOne case5NBound_370_ok))
          (Packed53.rangeSplit 372
            (Packed53.rangeOne case5NBound_371_ok)
            (Packed53.rangeSplit 373
              (Packed53.rangeOne case5NBound_372_ok)
              (Packed53.rangeOne case5NBound_373_ok))))
        (Packed53.rangeSplit 376
          (Packed53.rangeSplit 375
            (Packed53.rangeOne case5NBound_374_ok)
            (Packed53.rangeOne case5NBound_375_ok))
          (Packed53.rangeSplit 377
            (Packed53.rangeOne case5NBound_376_ok)
            (Packed53.rangeSplit 378
              (Packed53.rangeOne case5NBound_377_ok)
              (Packed53.rangeOne case5NBound_378_ok)))))
      (Packed53.rangeSplit 384
        (Packed53.rangeSplit 381
          (Packed53.rangeSplit 380
            (Packed53.rangeOne case5NBound_379_ok)
            (Packed53.rangeOne case5NBound_380_ok))
          (Packed53.rangeSplit 382
            (Packed53.rangeOne case5NBound_381_ok)
            (Packed53.rangeSplit 383
              (Packed53.rangeOne case5NBound_382_ok)
              (Packed53.rangeOne case5NBound_383_ok))))
        (Packed53.rangeSplit 386
          (Packed53.rangeSplit 385
            (Packed53.rangeOne case5NBound_384_ok)
            (Packed53.rangeOne case5NBound_385_ok))
          (Packed53.rangeSplit 387
            (Packed53.rangeOne case5NBound_386_ok)
            (Packed53.rangeSplit 388
              (Packed53.rangeOne case5NBound_387_ok)
              (Packed53.rangeOne case5NBound_388_ok)))))))

theorem case5MRow_bind_c7 (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 389) :
    case5MRows_7.getD (i - 350) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 369
    (Packed53.rangeSplit 359
      (Packed53.rangeSplit 354
        (Packed53.rangeSplit 352
          (Packed53.rangeSplit 351
            (Packed53.rangeOne case5MRow_350_bind)
            (Packed53.rangeOne case5MRow_351_bind))
          (Packed53.rangeSplit 353
            (Packed53.rangeOne case5MRow_352_bind)
            (Packed53.rangeOne case5MRow_353_bind)))
        (Packed53.rangeSplit 356
          (Packed53.rangeSplit 355
            (Packed53.rangeOne case5MRow_354_bind)
            (Packed53.rangeOne case5MRow_355_bind))
          (Packed53.rangeSplit 357
            (Packed53.rangeOne case5MRow_356_bind)
            (Packed53.rangeSplit 358
              (Packed53.rangeOne case5MRow_357_bind)
              (Packed53.rangeOne case5MRow_358_bind)))))
      (Packed53.rangeSplit 364
        (Packed53.rangeSplit 361
          (Packed53.rangeSplit 360
            (Packed53.rangeOne case5MRow_359_bind)
            (Packed53.rangeOne case5MRow_360_bind))
          (Packed53.rangeSplit 362
            (Packed53.rangeOne case5MRow_361_bind)
            (Packed53.rangeSplit 363
              (Packed53.rangeOne case5MRow_362_bind)
              (Packed53.rangeOne case5MRow_363_bind))))
        (Packed53.rangeSplit 366
          (Packed53.rangeSplit 365
            (Packed53.rangeOne case5MRow_364_bind)
            (Packed53.rangeOne case5MRow_365_bind))
          (Packed53.rangeSplit 367
            (Packed53.rangeOne case5MRow_366_bind)
            (Packed53.rangeSplit 368
              (Packed53.rangeOne case5MRow_367_bind)
              (Packed53.rangeOne case5MRow_368_bind))))))
    (Packed53.rangeSplit 379
      (Packed53.rangeSplit 374
        (Packed53.rangeSplit 371
          (Packed53.rangeSplit 370
            (Packed53.rangeOne case5MRow_369_bind)
            (Packed53.rangeOne case5MRow_370_bind))
          (Packed53.rangeSplit 372
            (Packed53.rangeOne case5MRow_371_bind)
            (Packed53.rangeSplit 373
              (Packed53.rangeOne case5MRow_372_bind)
              (Packed53.rangeOne case5MRow_373_bind))))
        (Packed53.rangeSplit 376
          (Packed53.rangeSplit 375
            (Packed53.rangeOne case5MRow_374_bind)
            (Packed53.rangeOne case5MRow_375_bind))
          (Packed53.rangeSplit 377
            (Packed53.rangeOne case5MRow_376_bind)
            (Packed53.rangeSplit 378
              (Packed53.rangeOne case5MRow_377_bind)
              (Packed53.rangeOne case5MRow_378_bind)))))
      (Packed53.rangeSplit 384
        (Packed53.rangeSplit 381
          (Packed53.rangeSplit 380
            (Packed53.rangeOne case5MRow_379_bind)
            (Packed53.rangeOne case5MRow_380_bind))
          (Packed53.rangeSplit 382
            (Packed53.rangeOne case5MRow_381_bind)
            (Packed53.rangeSplit 383
              (Packed53.rangeOne case5MRow_382_bind)
              (Packed53.rangeOne case5MRow_383_bind))))
        (Packed53.rangeSplit 386
          (Packed53.rangeSplit 385
            (Packed53.rangeOne case5MRow_384_bind)
            (Packed53.rangeOne case5MRow_385_bind))
          (Packed53.rangeSplit 387
            (Packed53.rangeOne case5MRow_386_bind)
            (Packed53.rangeSplit 388
              (Packed53.rangeOne case5MRow_387_bind)
              (Packed53.rangeOne case5MRow_388_bind)))))))

theorem case5Row_ok_c7 (i : ℕ) (h1 : 350 ≤ i) (h2 : i < 389) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_7.getD (i - 350) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 369
    (Packed53.rangeSplit 359
      (Packed53.rangeSplit 354
        (Packed53.rangeSplit 352
          (Packed53.rangeSplit 351
            (Packed53.rangeOne case5Row_350_ok)
            (Packed53.rangeOne case5Row_351_ok))
          (Packed53.rangeSplit 353
            (Packed53.rangeOne case5Row_352_ok)
            (Packed53.rangeOne case5Row_353_ok)))
        (Packed53.rangeSplit 356
          (Packed53.rangeSplit 355
            (Packed53.rangeOne case5Row_354_ok)
            (Packed53.rangeOne case5Row_355_ok))
          (Packed53.rangeSplit 357
            (Packed53.rangeOne case5Row_356_ok)
            (Packed53.rangeSplit 358
              (Packed53.rangeOne case5Row_357_ok)
              (Packed53.rangeOne case5Row_358_ok)))))
      (Packed53.rangeSplit 364
        (Packed53.rangeSplit 361
          (Packed53.rangeSplit 360
            (Packed53.rangeOne case5Row_359_ok)
            (Packed53.rangeOne case5Row_360_ok))
          (Packed53.rangeSplit 362
            (Packed53.rangeOne case5Row_361_ok)
            (Packed53.rangeSplit 363
              (Packed53.rangeOne case5Row_362_ok)
              (Packed53.rangeOne case5Row_363_ok))))
        (Packed53.rangeSplit 366
          (Packed53.rangeSplit 365
            (Packed53.rangeOne case5Row_364_ok)
            (Packed53.rangeOne case5Row_365_ok))
          (Packed53.rangeSplit 367
            (Packed53.rangeOne case5Row_366_ok)
            (Packed53.rangeSplit 368
              (Packed53.rangeOne case5Row_367_ok)
              (Packed53.rangeOne case5Row_368_ok))))))
    (Packed53.rangeSplit 379
      (Packed53.rangeSplit 374
        (Packed53.rangeSplit 371
          (Packed53.rangeSplit 370
            (Packed53.rangeOne case5Row_369_ok)
            (Packed53.rangeOne case5Row_370_ok))
          (Packed53.rangeSplit 372
            (Packed53.rangeOne case5Row_371_ok)
            (Packed53.rangeSplit 373
              (Packed53.rangeOne case5Row_372_ok)
              (Packed53.rangeOne case5Row_373_ok))))
        (Packed53.rangeSplit 376
          (Packed53.rangeSplit 375
            (Packed53.rangeOne case5Row_374_ok)
            (Packed53.rangeOne case5Row_375_ok))
          (Packed53.rangeSplit 377
            (Packed53.rangeOne case5Row_376_ok)
            (Packed53.rangeSplit 378
              (Packed53.rangeOne case5Row_377_ok)
              (Packed53.rangeOne case5Row_378_ok)))))
      (Packed53.rangeSplit 384
        (Packed53.rangeSplit 381
          (Packed53.rangeSplit 380
            (Packed53.rangeOne case5Row_379_ok)
            (Packed53.rangeOne case5Row_380_ok))
          (Packed53.rangeSplit 382
            (Packed53.rangeOne case5Row_381_ok)
            (Packed53.rangeSplit 383
              (Packed53.rangeOne case5Row_382_ok)
              (Packed53.rangeOne case5Row_383_ok))))
        (Packed53.rangeSplit 386
          (Packed53.rangeSplit 385
            (Packed53.rangeOne case5Row_384_ok)
            (Packed53.rangeOne case5Row_385_ok))
          (Packed53.rangeSplit 387
            (Packed53.rangeOne case5Row_386_ok)
            (Packed53.rangeSplit 388
              (Packed53.rangeOne case5Row_387_ok)
              (Packed53.rangeOne case5Row_388_ok)))))))

end Conjectures.Erdos.P931
