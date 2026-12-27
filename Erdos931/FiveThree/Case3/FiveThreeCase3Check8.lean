module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_353 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_353_bind : case3MRow_353 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_353_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 353 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_353_ok : checkLimbsB 32 4294967296 1009 1649 353 0 (spComb 0 case3MRow_353 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_354 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_354_bind : case3MRow_354 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_354_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 354 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_354_ok : checkLimbsB 32 4294967296 1009 1649 354 0 (spComb 0 case3MRow_354 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_355 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_355_bind : case3MRow_355 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_355_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 355 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_355_ok : checkLimbsB 32 4294967296 1009 1649 355 0 (spComb 0 case3MRow_355 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_356 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_356_bind : case3MRow_356 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_356_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 356 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_356_ok : checkLimbsB 32 4294967296 1009 1649 356 0 (spComb 0 case3MRow_356 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_357 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_357_bind : case3MRow_357 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_357_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 357 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_357_ok : checkLimbsB 32 4294967296 1009 1649 357 0 (spComb 0 case3MRow_357 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_358 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_358_bind : case3MRow_358 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_358_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 358 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_358_ok : checkLimbsB 32 4294967296 1009 1649 358 0 (spComb 0 case3MRow_358 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_359 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_359_bind : case3MRow_359 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_359_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 359 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_359_ok : checkLimbsB 32 4294967296 1009 1649 359 0 (spComb 0 case3MRow_359 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_360 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_360_bind : case3MRow_360 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_360_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 360 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_360_ok : checkLimbsB 32 4294967296 1009 1649 360 0 (spComb 0 case3MRow_360 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_361 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_361_bind : case3MRow_361 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_361_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 361 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_361_ok : checkLimbsB 32 4294967296 1009 1649 361 0 (spComb 0 case3MRow_361 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_362 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_362_bind : case3MRow_362 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_362_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 362 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_362_ok : checkLimbsB 32 4294967296 1009 1649 362 0 (spComb 0 case3MRow_362 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_363 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_363_bind : case3MRow_363 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_363_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 363 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_363_ok : checkLimbsB 32 4294967296 1009 1649 363 0 (spComb 0 case3MRow_363 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_364 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_364_bind : case3MRow_364 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_364_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 364 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_364_ok : checkLimbsB 32 4294967296 1009 1649 364 0 (spComb 0 case3MRow_364 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_365 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_365_bind : case3MRow_365 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_365_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 365 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_365_ok : checkLimbsB 32 4294967296 1009 1649 365 0 (spComb 0 case3MRow_365 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_366 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_366_bind : case3MRow_366 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_366_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 366 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_366_ok : checkLimbsB 32 4294967296 1009 1649 366 0 (spComb 0 case3MRow_366 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_367 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_367_bind : case3MRow_367 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_367_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 367 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_367_ok : checkLimbsB 32 4294967296 1009 1649 367 0 (spComb 0 case3MRow_367 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_368 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_368_bind : case3MRow_368 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_368_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 368 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_368_ok : checkLimbsB 32 4294967296 1009 1649 368 0 (spComb 0 case3MRow_368 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_369 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_369_bind : case3MRow_369 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_369_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 369 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_369_ok : checkLimbsB 32 4294967296 1009 1649 369 0 (spComb 0 case3MRow_369 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_370 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_370_bind : case3MRow_370 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_370_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 370 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_370_ok : checkLimbsB 32 4294967296 1009 1649 370 0 (spComb 0 case3MRow_370 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_371 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_371_bind : case3MRow_371 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_371_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 371 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_371_ok : checkLimbsB 32 4294967296 1009 1649 371 0 (spComb 0 case3MRow_371 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_372 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_372_bind : case3MRow_372 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_372_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 372 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_372_ok : checkLimbsB 32 4294967296 1009 1649 372 0 (spComb 0 case3MRow_372 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_373 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_373_bind : case3MRow_373 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_373_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 373 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_373_ok : checkLimbsB 32 4294967296 1009 1649 373 0 (spComb 0 case3MRow_373 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_374 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_374_bind : case3MRow_374 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_374_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 374 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_374_ok : checkLimbsB 32 4294967296 1009 1649 374 0 (spComb 0 case3MRow_374 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_375 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_375_bind : case3MRow_375 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_375_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 375 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_375_ok : checkLimbsB 32 4294967296 1009 1649 375 0 (spComb 0 case3MRow_375 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_376 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_376_bind : case3MRow_376 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_376_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 376 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_376_ok : checkLimbsB 32 4294967296 1009 1649 376 0 (spComb 0 case3MRow_376 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_8 : List (List ℕ) := [
  case3MRow_353, case3MRow_354, case3MRow_355, case3MRow_356, case3MRow_357, case3MRow_358, case3MRow_359, case3MRow_360,
  case3MRow_361, case3MRow_362, case3MRow_363, case3MRow_364, case3MRow_365, case3MRow_366, case3MRow_367, case3MRow_368,
  case3MRow_369, case3MRow_370, case3MRow_371, case3MRow_372, case3MRow_373, case3MRow_374, case3MRow_375, case3MRow_376
]
theorem case3MRows_8_len : case3MRows_8.length = 24 := by simp only [case3MRows_8, List.length_cons, List.length_nil]

theorem case3NBound_c8 (i : ℕ) (h1 : 353 ≤ i) (h2 : i < 377) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 365
    (Packed53.rangeSplit 359
      (Packed53.rangeSplit 356
        (Packed53.rangeSplit 354
          (Packed53.rangeOne case3NBound_353_ok)
          (Packed53.rangeSplit 355
            (Packed53.rangeOne case3NBound_354_ok)
            (Packed53.rangeOne case3NBound_355_ok)))
        (Packed53.rangeSplit 357
          (Packed53.rangeOne case3NBound_356_ok)
          (Packed53.rangeSplit 358
            (Packed53.rangeOne case3NBound_357_ok)
            (Packed53.rangeOne case3NBound_358_ok))))
      (Packed53.rangeSplit 362
        (Packed53.rangeSplit 360
          (Packed53.rangeOne case3NBound_359_ok)
          (Packed53.rangeSplit 361
            (Packed53.rangeOne case3NBound_360_ok)
            (Packed53.rangeOne case3NBound_361_ok)))
        (Packed53.rangeSplit 363
          (Packed53.rangeOne case3NBound_362_ok)
          (Packed53.rangeSplit 364
            (Packed53.rangeOne case3NBound_363_ok)
            (Packed53.rangeOne case3NBound_364_ok)))))
    (Packed53.rangeSplit 371
      (Packed53.rangeSplit 368
        (Packed53.rangeSplit 366
          (Packed53.rangeOne case3NBound_365_ok)
          (Packed53.rangeSplit 367
            (Packed53.rangeOne case3NBound_366_ok)
            (Packed53.rangeOne case3NBound_367_ok)))
        (Packed53.rangeSplit 369
          (Packed53.rangeOne case3NBound_368_ok)
          (Packed53.rangeSplit 370
            (Packed53.rangeOne case3NBound_369_ok)
            (Packed53.rangeOne case3NBound_370_ok))))
      (Packed53.rangeSplit 374
        (Packed53.rangeSplit 372
          (Packed53.rangeOne case3NBound_371_ok)
          (Packed53.rangeSplit 373
            (Packed53.rangeOne case3NBound_372_ok)
            (Packed53.rangeOne case3NBound_373_ok)))
        (Packed53.rangeSplit 375
          (Packed53.rangeOne case3NBound_374_ok)
          (Packed53.rangeSplit 376
            (Packed53.rangeOne case3NBound_375_ok)
            (Packed53.rangeOne case3NBound_376_ok))))))

theorem case3MRow_bind_c8 (i : ℕ) (h1 : 353 ≤ i) (h2 : i < 377) :
    case3MRows_8.getD (i - 353) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 365
    (Packed53.rangeSplit 359
      (Packed53.rangeSplit 356
        (Packed53.rangeSplit 354
          (Packed53.rangeOne case3MRow_353_bind)
          (Packed53.rangeSplit 355
            (Packed53.rangeOne case3MRow_354_bind)
            (Packed53.rangeOne case3MRow_355_bind)))
        (Packed53.rangeSplit 357
          (Packed53.rangeOne case3MRow_356_bind)
          (Packed53.rangeSplit 358
            (Packed53.rangeOne case3MRow_357_bind)
            (Packed53.rangeOne case3MRow_358_bind))))
      (Packed53.rangeSplit 362
        (Packed53.rangeSplit 360
          (Packed53.rangeOne case3MRow_359_bind)
          (Packed53.rangeSplit 361
            (Packed53.rangeOne case3MRow_360_bind)
            (Packed53.rangeOne case3MRow_361_bind)))
        (Packed53.rangeSplit 363
          (Packed53.rangeOne case3MRow_362_bind)
          (Packed53.rangeSplit 364
            (Packed53.rangeOne case3MRow_363_bind)
            (Packed53.rangeOne case3MRow_364_bind)))))
    (Packed53.rangeSplit 371
      (Packed53.rangeSplit 368
        (Packed53.rangeSplit 366
          (Packed53.rangeOne case3MRow_365_bind)
          (Packed53.rangeSplit 367
            (Packed53.rangeOne case3MRow_366_bind)
            (Packed53.rangeOne case3MRow_367_bind)))
        (Packed53.rangeSplit 369
          (Packed53.rangeOne case3MRow_368_bind)
          (Packed53.rangeSplit 370
            (Packed53.rangeOne case3MRow_369_bind)
            (Packed53.rangeOne case3MRow_370_bind))))
      (Packed53.rangeSplit 374
        (Packed53.rangeSplit 372
          (Packed53.rangeOne case3MRow_371_bind)
          (Packed53.rangeSplit 373
            (Packed53.rangeOne case3MRow_372_bind)
            (Packed53.rangeOne case3MRow_373_bind)))
        (Packed53.rangeSplit 375
          (Packed53.rangeOne case3MRow_374_bind)
          (Packed53.rangeSplit 376
            (Packed53.rangeOne case3MRow_375_bind)
            (Packed53.rangeOne case3MRow_376_bind))))))

theorem case3Row_ok_c8 (i : ℕ) (h1 : 353 ≤ i) (h2 : i < 377) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_8.getD (i - 353) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 365
    (Packed53.rangeSplit 359
      (Packed53.rangeSplit 356
        (Packed53.rangeSplit 354
          (Packed53.rangeOne case3Row_353_ok)
          (Packed53.rangeSplit 355
            (Packed53.rangeOne case3Row_354_ok)
            (Packed53.rangeOne case3Row_355_ok)))
        (Packed53.rangeSplit 357
          (Packed53.rangeOne case3Row_356_ok)
          (Packed53.rangeSplit 358
            (Packed53.rangeOne case3Row_357_ok)
            (Packed53.rangeOne case3Row_358_ok))))
      (Packed53.rangeSplit 362
        (Packed53.rangeSplit 360
          (Packed53.rangeOne case3Row_359_ok)
          (Packed53.rangeSplit 361
            (Packed53.rangeOne case3Row_360_ok)
            (Packed53.rangeOne case3Row_361_ok)))
        (Packed53.rangeSplit 363
          (Packed53.rangeOne case3Row_362_ok)
          (Packed53.rangeSplit 364
            (Packed53.rangeOne case3Row_363_ok)
            (Packed53.rangeOne case3Row_364_ok)))))
    (Packed53.rangeSplit 371
      (Packed53.rangeSplit 368
        (Packed53.rangeSplit 366
          (Packed53.rangeOne case3Row_365_ok)
          (Packed53.rangeSplit 367
            (Packed53.rangeOne case3Row_366_ok)
            (Packed53.rangeOne case3Row_367_ok)))
        (Packed53.rangeSplit 369
          (Packed53.rangeOne case3Row_368_ok)
          (Packed53.rangeSplit 370
            (Packed53.rangeOne case3Row_369_ok)
            (Packed53.rangeOne case3Row_370_ok))))
      (Packed53.rangeSplit 374
        (Packed53.rangeSplit 372
          (Packed53.rangeOne case3Row_371_ok)
          (Packed53.rangeSplit 373
            (Packed53.rangeOne case3Row_372_ok)
            (Packed53.rangeOne case3Row_373_ok)))
        (Packed53.rangeSplit 375
          (Packed53.rangeOne case3Row_374_ok)
          (Packed53.rangeSplit 376
            (Packed53.rangeOne case3Row_375_ok)
            (Packed53.rangeOne case3Row_376_ok))))))

end Conjectures.Erdos.P931
