module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_358 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_358_bind : case7MRow_358 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_358_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 358 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_358_ok : checkLimbsB 32 4294967296 1009 1601 358 0 (spComb 0 case7MRow_358 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_359 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_359_bind : case7MRow_359 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_359_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 359 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_359_ok : checkLimbsB 32 4294967296 1009 1601 359 0 (spComb 0 case7MRow_359 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_360 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_360_bind : case7MRow_360 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_360_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 360 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_360_ok : checkLimbsB 32 4294967296 1009 1601 360 0 (spComb 0 case7MRow_360 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_361 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_361_bind : case7MRow_361 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_361_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 361 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_361_ok : checkLimbsB 32 4294967296 1009 1601 361 0 (spComb 0 case7MRow_361 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_362 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_362_bind : case7MRow_362 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_362_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 362 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_362_ok : checkLimbsB 32 4294967296 1009 1601 362 0 (spComb 0 case7MRow_362 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_363 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_363_bind : case7MRow_363 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_363_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 363 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_363_ok : checkLimbsB 32 4294967296 1009 1601 363 0 (spComb 0 case7MRow_363 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_364 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_364_bind : case7MRow_364 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_364_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 364 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_364_ok : checkLimbsB 32 4294967296 1009 1601 364 0 (spComb 0 case7MRow_364 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_365 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_365_bind : case7MRow_365 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_365_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 365 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_365_ok : checkLimbsB 32 4294967296 1009 1601 365 0 (spComb 0 case7MRow_365 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_366 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_366_bind : case7MRow_366 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_366_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 366 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_366_ok : checkLimbsB 32 4294967296 1009 1601 366 0 (spComb 0 case7MRow_366 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_367 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_367_bind : case7MRow_367 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_367_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 367 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_367_ok : checkLimbsB 32 4294967296 1009 1601 367 0 (spComb 0 case7MRow_367 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_368 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_368_bind : case7MRow_368 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_368_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 368 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_368_ok : checkLimbsB 32 4294967296 1009 1601 368 0 (spComb 0 case7MRow_368 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_369 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_369_bind : case7MRow_369 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_369_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 369 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_369_ok : checkLimbsB 32 4294967296 1009 1601 369 0 (spComb 0 case7MRow_369 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_370 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_370_bind : case7MRow_370 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_370_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 370 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_370_ok : checkLimbsB 32 4294967296 1009 1601 370 0 (spComb 0 case7MRow_370 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_371 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_371_bind : case7MRow_371 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_371_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 371 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_371_ok : checkLimbsB 32 4294967296 1009 1601 371 0 (spComb 0 case7MRow_371 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_372 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_372_bind : case7MRow_372 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_372_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 372 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_372_ok : checkLimbsB 32 4294967296 1009 1601 372 0 (spComb 0 case7MRow_372 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_373 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_373_bind : case7MRow_373 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_373_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 373 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_373_ok : checkLimbsB 32 4294967296 1009 1601 373 0 (spComb 0 case7MRow_373 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_374 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_374_bind : case7MRow_374 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_374_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 374 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_374_ok : checkLimbsB 32 4294967296 1009 1601 374 0 (spComb 0 case7MRow_374 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_375 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_375_bind : case7MRow_375 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_375_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 375 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_375_ok : checkLimbsB 32 4294967296 1009 1601 375 0 (spComb 0 case7MRow_375 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_376 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_376_bind : case7MRow_376 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_376_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 376 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_376_ok : checkLimbsB 32 4294967296 1009 1601 376 0 (spComb 0 case7MRow_376 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_377 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_377_bind : case7MRow_377 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_377_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 377 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_377_ok : checkLimbsB 32 4294967296 1009 1601 377 0 (spComb 0 case7MRow_377 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_378 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_378_bind : case7MRow_378 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_378_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 378 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_378_ok : checkLimbsB 32 4294967296 1009 1601 378 0 (spComb 0 case7MRow_378 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_379 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_379_bind : case7MRow_379 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_379_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 379 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_379_ok : checkLimbsB 32 4294967296 1009 1601 379 0 (spComb 0 case7MRow_379 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_380 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_380_bind : case7MRow_380 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_380_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 380 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_380_ok : checkLimbsB 32 4294967296 1009 1601 380 0 (spComb 0 case7MRow_380 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_8 : List (List ℕ) := [
  case7MRow_358, case7MRow_359, case7MRow_360, case7MRow_361, case7MRow_362, case7MRow_363, case7MRow_364, case7MRow_365,
  case7MRow_366, case7MRow_367, case7MRow_368, case7MRow_369, case7MRow_370, case7MRow_371, case7MRow_372, case7MRow_373,
  case7MRow_374, case7MRow_375, case7MRow_376, case7MRow_377, case7MRow_378, case7MRow_379, case7MRow_380
]
theorem case7MRows_8_len : case7MRows_8.length = 23 := by simp only [case7MRows_8, List.length_cons, List.length_nil]

theorem case7NBound_c8 (i : ℕ) (h1 : 358 ≤ i) (h2 : i < 381) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 369
    (Packed53.rangeSplit 363
      (Packed53.rangeSplit 360
        (Packed53.rangeSplit 359
          (Packed53.rangeOne case7NBound_358_ok)
          (Packed53.rangeOne case7NBound_359_ok))
        (Packed53.rangeSplit 361
          (Packed53.rangeOne case7NBound_360_ok)
          (Packed53.rangeSplit 362
            (Packed53.rangeOne case7NBound_361_ok)
            (Packed53.rangeOne case7NBound_362_ok))))
      (Packed53.rangeSplit 366
        (Packed53.rangeSplit 364
          (Packed53.rangeOne case7NBound_363_ok)
          (Packed53.rangeSplit 365
            (Packed53.rangeOne case7NBound_364_ok)
            (Packed53.rangeOne case7NBound_365_ok)))
        (Packed53.rangeSplit 367
          (Packed53.rangeOne case7NBound_366_ok)
          (Packed53.rangeSplit 368
            (Packed53.rangeOne case7NBound_367_ok)
            (Packed53.rangeOne case7NBound_368_ok)))))
    (Packed53.rangeSplit 375
      (Packed53.rangeSplit 372
        (Packed53.rangeSplit 370
          (Packed53.rangeOne case7NBound_369_ok)
          (Packed53.rangeSplit 371
            (Packed53.rangeOne case7NBound_370_ok)
            (Packed53.rangeOne case7NBound_371_ok)))
        (Packed53.rangeSplit 373
          (Packed53.rangeOne case7NBound_372_ok)
          (Packed53.rangeSplit 374
            (Packed53.rangeOne case7NBound_373_ok)
            (Packed53.rangeOne case7NBound_374_ok))))
      (Packed53.rangeSplit 378
        (Packed53.rangeSplit 376
          (Packed53.rangeOne case7NBound_375_ok)
          (Packed53.rangeSplit 377
            (Packed53.rangeOne case7NBound_376_ok)
            (Packed53.rangeOne case7NBound_377_ok)))
        (Packed53.rangeSplit 379
          (Packed53.rangeOne case7NBound_378_ok)
          (Packed53.rangeSplit 380
            (Packed53.rangeOne case7NBound_379_ok)
            (Packed53.rangeOne case7NBound_380_ok))))))

theorem case7MRow_bind_c8 (i : ℕ) (h1 : 358 ≤ i) (h2 : i < 381) :
    case7MRows_8.getD (i - 358) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 369
    (Packed53.rangeSplit 363
      (Packed53.rangeSplit 360
        (Packed53.rangeSplit 359
          (Packed53.rangeOne case7MRow_358_bind)
          (Packed53.rangeOne case7MRow_359_bind))
        (Packed53.rangeSplit 361
          (Packed53.rangeOne case7MRow_360_bind)
          (Packed53.rangeSplit 362
            (Packed53.rangeOne case7MRow_361_bind)
            (Packed53.rangeOne case7MRow_362_bind))))
      (Packed53.rangeSplit 366
        (Packed53.rangeSplit 364
          (Packed53.rangeOne case7MRow_363_bind)
          (Packed53.rangeSplit 365
            (Packed53.rangeOne case7MRow_364_bind)
            (Packed53.rangeOne case7MRow_365_bind)))
        (Packed53.rangeSplit 367
          (Packed53.rangeOne case7MRow_366_bind)
          (Packed53.rangeSplit 368
            (Packed53.rangeOne case7MRow_367_bind)
            (Packed53.rangeOne case7MRow_368_bind)))))
    (Packed53.rangeSplit 375
      (Packed53.rangeSplit 372
        (Packed53.rangeSplit 370
          (Packed53.rangeOne case7MRow_369_bind)
          (Packed53.rangeSplit 371
            (Packed53.rangeOne case7MRow_370_bind)
            (Packed53.rangeOne case7MRow_371_bind)))
        (Packed53.rangeSplit 373
          (Packed53.rangeOne case7MRow_372_bind)
          (Packed53.rangeSplit 374
            (Packed53.rangeOne case7MRow_373_bind)
            (Packed53.rangeOne case7MRow_374_bind))))
      (Packed53.rangeSplit 378
        (Packed53.rangeSplit 376
          (Packed53.rangeOne case7MRow_375_bind)
          (Packed53.rangeSplit 377
            (Packed53.rangeOne case7MRow_376_bind)
            (Packed53.rangeOne case7MRow_377_bind)))
        (Packed53.rangeSplit 379
          (Packed53.rangeOne case7MRow_378_bind)
          (Packed53.rangeSplit 380
            (Packed53.rangeOne case7MRow_379_bind)
            (Packed53.rangeOne case7MRow_380_bind))))))

theorem case7Row_ok_c8 (i : ℕ) (h1 : 358 ≤ i) (h2 : i < 381) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_8.getD (i - 358) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 369
    (Packed53.rangeSplit 363
      (Packed53.rangeSplit 360
        (Packed53.rangeSplit 359
          (Packed53.rangeOne case7Row_358_ok)
          (Packed53.rangeOne case7Row_359_ok))
        (Packed53.rangeSplit 361
          (Packed53.rangeOne case7Row_360_ok)
          (Packed53.rangeSplit 362
            (Packed53.rangeOne case7Row_361_ok)
            (Packed53.rangeOne case7Row_362_ok))))
      (Packed53.rangeSplit 366
        (Packed53.rangeSplit 364
          (Packed53.rangeOne case7Row_363_ok)
          (Packed53.rangeSplit 365
            (Packed53.rangeOne case7Row_364_ok)
            (Packed53.rangeOne case7Row_365_ok)))
        (Packed53.rangeSplit 367
          (Packed53.rangeOne case7Row_366_ok)
          (Packed53.rangeSplit 368
            (Packed53.rangeOne case7Row_367_ok)
            (Packed53.rangeOne case7Row_368_ok)))))
    (Packed53.rangeSplit 375
      (Packed53.rangeSplit 372
        (Packed53.rangeSplit 370
          (Packed53.rangeOne case7Row_369_ok)
          (Packed53.rangeSplit 371
            (Packed53.rangeOne case7Row_370_ok)
            (Packed53.rangeOne case7Row_371_ok)))
        (Packed53.rangeSplit 373
          (Packed53.rangeOne case7Row_372_ok)
          (Packed53.rangeSplit 374
            (Packed53.rangeOne case7Row_373_ok)
            (Packed53.rangeOne case7Row_374_ok))))
      (Packed53.rangeSplit 378
        (Packed53.rangeSplit 376
          (Packed53.rangeOne case7Row_375_ok)
          (Packed53.rangeSplit 377
            (Packed53.rangeOne case7Row_376_ok)
            (Packed53.rangeOne case7Row_377_ok)))
        (Packed53.rangeSplit 379
          (Packed53.rangeOne case7Row_378_ok)
          (Packed53.rangeSplit 380
            (Packed53.rangeOne case7Row_379_ok)
            (Packed53.rangeOne case7Row_380_ok))))))

end Conjectures.Erdos.P931
