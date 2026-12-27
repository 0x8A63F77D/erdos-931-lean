module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case2.FiveThreeCase2NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case2MRow_350 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_350_bind : case2MRow_350 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_350_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 350 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_350_ok : checkLimbsB 32 4294967296 1009 1050 350 0 (spComb 0 case2MRow_350 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_351 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_351_bind : case2MRow_351 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_351_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 351 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_351_ok : checkLimbsB 32 4294967296 1009 1050 351 0 (spComb 0 case2MRow_351 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_352 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_352_bind : case2MRow_352 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_352_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 352 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_352_ok : checkLimbsB 32 4294967296 1009 1050 352 0 (spComb 0 case2MRow_352 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_353 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_353_bind : case2MRow_353 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_353_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 353 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_353_ok : checkLimbsB 32 4294967296 1009 1050 353 0 (spComb 0 case2MRow_353 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_354 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_354_bind : case2MRow_354 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_354_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 354 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_354_ok : checkLimbsB 32 4294967296 1009 1050 354 0 (spComb 0 case2MRow_354 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_355 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_355_bind : case2MRow_355 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_355_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 355 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_355_ok : checkLimbsB 32 4294967296 1009 1050 355 0 (spComb 0 case2MRow_355 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_356 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_356_bind : case2MRow_356 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_356_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 356 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_356_ok : checkLimbsB 32 4294967296 1009 1050 356 0 (spComb 0 case2MRow_356 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_357 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_357_bind : case2MRow_357 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_357_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 357 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_357_ok : checkLimbsB 32 4294967296 1009 1050 357 0 (spComb 0 case2MRow_357 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_358 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_358_bind : case2MRow_358 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_358_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 358 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_358_ok : checkLimbsB 32 4294967296 1009 1050 358 0 (spComb 0 case2MRow_358 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_359 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_359_bind : case2MRow_359 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_359_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 359 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_359_ok : checkLimbsB 32 4294967296 1009 1050 359 0 (spComb 0 case2MRow_359 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_360 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_360_bind : case2MRow_360 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_360_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 360 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_360_ok : checkLimbsB 32 4294967296 1009 1050 360 0 (spComb 0 case2MRow_360 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_361 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_361_bind : case2MRow_361 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_361_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 361 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_361_ok : checkLimbsB 32 4294967296 1009 1050 361 0 (spComb 0 case2MRow_361 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_362 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_362_bind : case2MRow_362 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_362_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 362 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_362_ok : checkLimbsB 32 4294967296 1009 1050 362 0 (spComb 0 case2MRow_362 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_363 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_363_bind : case2MRow_363 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_363_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 363 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_363_ok : checkLimbsB 32 4294967296 1009 1050 363 0 (spComb 0 case2MRow_363 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_364 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_364_bind : case2MRow_364 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_364_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 364 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_364_ok : checkLimbsB 32 4294967296 1009 1050 364 0 (spComb 0 case2MRow_364 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_365 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_365_bind : case2MRow_365 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_365_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 365 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_365_ok : checkLimbsB 32 4294967296 1009 1050 365 0 (spComb 0 case2MRow_365 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_366 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_366_bind : case2MRow_366 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_366_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 366 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_366_ok : checkLimbsB 32 4294967296 1009 1050 366 0 (spComb 0 case2MRow_366 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_367 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_367_bind : case2MRow_367 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_367_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 367 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_367_ok : checkLimbsB 32 4294967296 1009 1050 367 0 (spComb 0 case2MRow_367 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_368 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_368_bind : case2MRow_368 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_368_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 368 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_368_ok : checkLimbsB 32 4294967296 1009 1050 368 0 (spComb 0 case2MRow_368 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_369 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_369_bind : case2MRow_369 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_369_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 369 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_369_ok : checkLimbsB 32 4294967296 1009 1050 369 0 (spComb 0 case2MRow_369 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_370 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_370_bind : case2MRow_370 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_370_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 370 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_370_ok : checkLimbsB 32 4294967296 1009 1050 370 0 (spComb 0 case2MRow_370 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_371 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_371_bind : case2MRow_371 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_371_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 371 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_371_ok : checkLimbsB 32 4294967296 1009 1050 371 0 (spComb 0 case2MRow_371 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_372 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_372_bind : case2MRow_372 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_372_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 372 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_372_ok : checkLimbsB 32 4294967296 1009 1050 372 0 (spComb 0 case2MRow_372 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_373 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_373_bind : case2MRow_373 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_373_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 373 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_373_ok : checkLimbsB 32 4294967296 1009 1050 373 0 (spComb 0 case2MRow_373 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_374 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_374_bind : case2MRow_374 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_374_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 374 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_374_ok : checkLimbsB 32 4294967296 1009 1050 374 0 (spComb 0 case2MRow_374 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_375 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_375_bind : case2MRow_375 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_375_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 375 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_375_ok : checkLimbsB 32 4294967296 1009 1050 375 0 (spComb 0 case2MRow_375 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_376 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_376_bind : case2MRow_376 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_376_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 376 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_376_ok : checkLimbsB 32 4294967296 1009 1050 376 0 (spComb 0 case2MRow_376 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_377 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_377_bind : case2MRow_377 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_377_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 377 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_377_ok : checkLimbsB 32 4294967296 1009 1050 377 0 (spComb 0 case2MRow_377 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_378 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_378_bind : case2MRow_378 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_378_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 378 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_378_ok : checkLimbsB 32 4294967296 1009 1050 378 0 (spComb 0 case2MRow_378 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_379 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_379_bind : case2MRow_379 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_379_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 379 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_379_ok : checkLimbsB 32 4294967296 1009 1050 379 0 (spComb 0 case2MRow_379 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_380 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_380_bind : case2MRow_380 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_380_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 380 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_380_ok : checkLimbsB 32 4294967296 1009 1050 380 0 (spComb 0 case2MRow_380 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_381 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_381_bind : case2MRow_381 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_381_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 381 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_381_ok : checkLimbsB 32 4294967296 1009 1050 381 0 (spComb 0 case2MRow_381 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_382 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_382_bind : case2MRow_382 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_382_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 382 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_382_ok : checkLimbsB 32 4294967296 1009 1050 382 0 (spComb 0 case2MRow_382 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_383 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_383_bind : case2MRow_383 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_383_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 383 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_383_ok : checkLimbsB 32 4294967296 1009 1050 383 0 (spComb 0 case2MRow_383 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_384 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_384_bind : case2MRow_384 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_384_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 384 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_384_ok : checkLimbsB 32 4294967296 1009 1050 384 0 (spComb 0 case2MRow_384 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_385 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_385_bind : case2MRow_385 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_385_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 385 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_385_ok : checkLimbsB 32 4294967296 1009 1050 385 0 (spComb 0 case2MRow_385 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_386 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_386_bind : case2MRow_386 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_386_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 386 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_386_ok : checkLimbsB 32 4294967296 1009 1050 386 0 (spComb 0 case2MRow_386 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_387 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_387_bind : case2MRow_387 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_387_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 387 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_387_ok : checkLimbsB 32 4294967296 1009 1050 387 0 (spComb 0 case2MRow_387 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_388 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_388_bind : case2MRow_388 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_388_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 388 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_388_ok : checkLimbsB 32 4294967296 1009 1050 388 0 (spComb 0 case2MRow_388 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_389 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_389_bind : case2MRow_389 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_389_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 389 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_389_ok : checkLimbsB 32 4294967296 1009 1050 389 0 (spComb 0 case2MRow_389 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_390 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_390_bind : case2MRow_390 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_390_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 390 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_390_ok : checkLimbsB 32 4294967296 1009 1050 390 0 (spComb 0 case2MRow_390 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_391 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_391_bind : case2MRow_391 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_391_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 391 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_391_ok : checkLimbsB 32 4294967296 1009 1050 391 0 (spComb 0 case2MRow_391 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_392 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_392_bind : case2MRow_392 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_392_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 392 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_392_ok : checkLimbsB 32 4294967296 1009 1050 392 0 (spComb 0 case2MRow_392 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_393 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_393_bind : case2MRow_393 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_393_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 393 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_393_ok : checkLimbsB 32 4294967296 1009 1050 393 0 (spComb 0 case2MRow_393 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_394 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_394_bind : case2MRow_394 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_394_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 394 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_394_ok : checkLimbsB 32 4294967296 1009 1050 394 0 (spComb 0 case2MRow_394 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_395 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_395_bind : case2MRow_395 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_395_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 395 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_395_ok : checkLimbsB 32 4294967296 1009 1050 395 0 (spComb 0 case2MRow_395 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_396 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_396_bind : case2MRow_396 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_396_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 396 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_396_ok : checkLimbsB 32 4294967296 1009 1050 396 0 (spComb 0 case2MRow_396 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_397 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_397_bind : case2MRow_397 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_397_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 397 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_397_ok : checkLimbsB 32 4294967296 1009 1050 397 0 (spComb 0 case2MRow_397 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_398 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_398_bind : case2MRow_398 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_398_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 398 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_398_ok : checkLimbsB 32 4294967296 1009 1050 398 0 (spComb 0 case2MRow_398 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_399 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_399_bind : case2MRow_399 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_399_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 399 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_399_ok : checkLimbsB 32 4294967296 1009 1050 399 0 (spComb 0 case2MRow_399 case2NPacked) = true := case2Product (by decide +kernel)

end Conjectures.Erdos.P931
