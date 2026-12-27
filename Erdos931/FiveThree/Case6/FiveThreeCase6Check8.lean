module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_359 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_359_bind : case6MRow_359 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_359_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 359 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_359_ok : checkLimbsB 32 4294967296 1009 1601 359 0 (spComb 0 case6MRow_359 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_360 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_360_bind : case6MRow_360 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_360_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 360 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_360_ok : checkLimbsB 32 4294967296 1009 1601 360 0 (spComb 0 case6MRow_360 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_361 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_361_bind : case6MRow_361 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_361_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 361 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_361_ok : checkLimbsB 32 4294967296 1009 1601 361 0 (spComb 0 case6MRow_361 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_362 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_362_bind : case6MRow_362 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_362_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 362 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_362_ok : checkLimbsB 32 4294967296 1009 1601 362 0 (spComb 0 case6MRow_362 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_363 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_363_bind : case6MRow_363 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_363_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 363 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_363_ok : checkLimbsB 32 4294967296 1009 1601 363 0 (spComb 0 case6MRow_363 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_364 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_364_bind : case6MRow_364 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_364_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 364 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_364_ok : checkLimbsB 32 4294967296 1009 1601 364 0 (spComb 0 case6MRow_364 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_365 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_365_bind : case6MRow_365 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_365_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 365 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_365_ok : checkLimbsB 32 4294967296 1009 1601 365 0 (spComb 0 case6MRow_365 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_366 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_366_bind : case6MRow_366 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_366_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 366 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_366_ok : checkLimbsB 32 4294967296 1009 1601 366 0 (spComb 0 case6MRow_366 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_367 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_367_bind : case6MRow_367 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_367_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 367 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_367_ok : checkLimbsB 32 4294967296 1009 1601 367 0 (spComb 0 case6MRow_367 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_368 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_368_bind : case6MRow_368 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_368_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 368 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_368_ok : checkLimbsB 32 4294967296 1009 1601 368 0 (spComb 0 case6MRow_368 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_369 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_369_bind : case6MRow_369 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_369_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 369 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_369_ok : checkLimbsB 32 4294967296 1009 1601 369 0 (spComb 0 case6MRow_369 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_370 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_370_bind : case6MRow_370 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_370_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 370 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_370_ok : checkLimbsB 32 4294967296 1009 1601 370 0 (spComb 0 case6MRow_370 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_371 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_371_bind : case6MRow_371 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_371_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 371 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_371_ok : checkLimbsB 32 4294967296 1009 1601 371 0 (spComb 0 case6MRow_371 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_372 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_372_bind : case6MRow_372 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_372_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 372 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_372_ok : checkLimbsB 32 4294967296 1009 1601 372 0 (spComb 0 case6MRow_372 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_373 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_373_bind : case6MRow_373 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_373_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 373 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_373_ok : checkLimbsB 32 4294967296 1009 1601 373 0 (spComb 0 case6MRow_373 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_374 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_374_bind : case6MRow_374 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_374_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 374 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_374_ok : checkLimbsB 32 4294967296 1009 1601 374 0 (spComb 0 case6MRow_374 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_375 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_375_bind : case6MRow_375 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_375_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 375 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_375_ok : checkLimbsB 32 4294967296 1009 1601 375 0 (spComb 0 case6MRow_375 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_376 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_376_bind : case6MRow_376 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_376_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 376 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_376_ok : checkLimbsB 32 4294967296 1009 1601 376 0 (spComb 0 case6MRow_376 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_377 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_377_bind : case6MRow_377 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_377_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 377 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_377_ok : checkLimbsB 32 4294967296 1009 1601 377 0 (spComb 0 case6MRow_377 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_378 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_378_bind : case6MRow_378 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_378_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 378 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_378_ok : checkLimbsB 32 4294967296 1009 1601 378 0 (spComb 0 case6MRow_378 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_379 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_379_bind : case6MRow_379 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_379_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 379 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_379_ok : checkLimbsB 32 4294967296 1009 1601 379 0 (spComb 0 case6MRow_379 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_380 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_380_bind : case6MRow_380 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_380_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 380 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_380_ok : checkLimbsB 32 4294967296 1009 1601 380 0 (spComb 0 case6MRow_380 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_381 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_381_bind : case6MRow_381 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_381_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 381 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_381_ok : checkLimbsB 32 4294967296 1009 1601 381 0 (spComb 0 case6MRow_381 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_8 : List (List ℕ) := [
  case6MRow_359, case6MRow_360, case6MRow_361, case6MRow_362, case6MRow_363, case6MRow_364, case6MRow_365, case6MRow_366,
  case6MRow_367, case6MRow_368, case6MRow_369, case6MRow_370, case6MRow_371, case6MRow_372, case6MRow_373, case6MRow_374,
  case6MRow_375, case6MRow_376, case6MRow_377, case6MRow_378, case6MRow_379, case6MRow_380, case6MRow_381
]
theorem case6MRows_8_len : case6MRows_8.length = 23 := by simp only [case6MRows_8, List.length_cons, List.length_nil]

theorem case6NBound_c8 (i : ℕ) (h1 : 359 ≤ i) (h2 : i < 382) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 370
    (Packed53.rangeSplit 364
      (Packed53.rangeSplit 361
        (Packed53.rangeSplit 360
          (Packed53.rangeOne case6NBound_359_ok)
          (Packed53.rangeOne case6NBound_360_ok))
        (Packed53.rangeSplit 362
          (Packed53.rangeOne case6NBound_361_ok)
          (Packed53.rangeSplit 363
            (Packed53.rangeOne case6NBound_362_ok)
            (Packed53.rangeOne case6NBound_363_ok))))
      (Packed53.rangeSplit 367
        (Packed53.rangeSplit 365
          (Packed53.rangeOne case6NBound_364_ok)
          (Packed53.rangeSplit 366
            (Packed53.rangeOne case6NBound_365_ok)
            (Packed53.rangeOne case6NBound_366_ok)))
        (Packed53.rangeSplit 368
          (Packed53.rangeOne case6NBound_367_ok)
          (Packed53.rangeSplit 369
            (Packed53.rangeOne case6NBound_368_ok)
            (Packed53.rangeOne case6NBound_369_ok)))))
    (Packed53.rangeSplit 376
      (Packed53.rangeSplit 373
        (Packed53.rangeSplit 371
          (Packed53.rangeOne case6NBound_370_ok)
          (Packed53.rangeSplit 372
            (Packed53.rangeOne case6NBound_371_ok)
            (Packed53.rangeOne case6NBound_372_ok)))
        (Packed53.rangeSplit 374
          (Packed53.rangeOne case6NBound_373_ok)
          (Packed53.rangeSplit 375
            (Packed53.rangeOne case6NBound_374_ok)
            (Packed53.rangeOne case6NBound_375_ok))))
      (Packed53.rangeSplit 379
        (Packed53.rangeSplit 377
          (Packed53.rangeOne case6NBound_376_ok)
          (Packed53.rangeSplit 378
            (Packed53.rangeOne case6NBound_377_ok)
            (Packed53.rangeOne case6NBound_378_ok)))
        (Packed53.rangeSplit 380
          (Packed53.rangeOne case6NBound_379_ok)
          (Packed53.rangeSplit 381
            (Packed53.rangeOne case6NBound_380_ok)
            (Packed53.rangeOne case6NBound_381_ok))))))

theorem case6MRow_bind_c8 (i : ℕ) (h1 : 359 ≤ i) (h2 : i < 382) :
    case6MRows_8.getD (i - 359) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 370
    (Packed53.rangeSplit 364
      (Packed53.rangeSplit 361
        (Packed53.rangeSplit 360
          (Packed53.rangeOne case6MRow_359_bind)
          (Packed53.rangeOne case6MRow_360_bind))
        (Packed53.rangeSplit 362
          (Packed53.rangeOne case6MRow_361_bind)
          (Packed53.rangeSplit 363
            (Packed53.rangeOne case6MRow_362_bind)
            (Packed53.rangeOne case6MRow_363_bind))))
      (Packed53.rangeSplit 367
        (Packed53.rangeSplit 365
          (Packed53.rangeOne case6MRow_364_bind)
          (Packed53.rangeSplit 366
            (Packed53.rangeOne case6MRow_365_bind)
            (Packed53.rangeOne case6MRow_366_bind)))
        (Packed53.rangeSplit 368
          (Packed53.rangeOne case6MRow_367_bind)
          (Packed53.rangeSplit 369
            (Packed53.rangeOne case6MRow_368_bind)
            (Packed53.rangeOne case6MRow_369_bind)))))
    (Packed53.rangeSplit 376
      (Packed53.rangeSplit 373
        (Packed53.rangeSplit 371
          (Packed53.rangeOne case6MRow_370_bind)
          (Packed53.rangeSplit 372
            (Packed53.rangeOne case6MRow_371_bind)
            (Packed53.rangeOne case6MRow_372_bind)))
        (Packed53.rangeSplit 374
          (Packed53.rangeOne case6MRow_373_bind)
          (Packed53.rangeSplit 375
            (Packed53.rangeOne case6MRow_374_bind)
            (Packed53.rangeOne case6MRow_375_bind))))
      (Packed53.rangeSplit 379
        (Packed53.rangeSplit 377
          (Packed53.rangeOne case6MRow_376_bind)
          (Packed53.rangeSplit 378
            (Packed53.rangeOne case6MRow_377_bind)
            (Packed53.rangeOne case6MRow_378_bind)))
        (Packed53.rangeSplit 380
          (Packed53.rangeOne case6MRow_379_bind)
          (Packed53.rangeSplit 381
            (Packed53.rangeOne case6MRow_380_bind)
            (Packed53.rangeOne case6MRow_381_bind))))))

theorem case6Row_ok_c8 (i : ℕ) (h1 : 359 ≤ i) (h2 : i < 382) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_8.getD (i - 359) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 370
    (Packed53.rangeSplit 364
      (Packed53.rangeSplit 361
        (Packed53.rangeSplit 360
          (Packed53.rangeOne case6Row_359_ok)
          (Packed53.rangeOne case6Row_360_ok))
        (Packed53.rangeSplit 362
          (Packed53.rangeOne case6Row_361_ok)
          (Packed53.rangeSplit 363
            (Packed53.rangeOne case6Row_362_ok)
            (Packed53.rangeOne case6Row_363_ok))))
      (Packed53.rangeSplit 367
        (Packed53.rangeSplit 365
          (Packed53.rangeOne case6Row_364_ok)
          (Packed53.rangeSplit 366
            (Packed53.rangeOne case6Row_365_ok)
            (Packed53.rangeOne case6Row_366_ok)))
        (Packed53.rangeSplit 368
          (Packed53.rangeOne case6Row_367_ok)
          (Packed53.rangeSplit 369
            (Packed53.rangeOne case6Row_368_ok)
            (Packed53.rangeOne case6Row_369_ok)))))
    (Packed53.rangeSplit 376
      (Packed53.rangeSplit 373
        (Packed53.rangeSplit 371
          (Packed53.rangeOne case6Row_370_ok)
          (Packed53.rangeSplit 372
            (Packed53.rangeOne case6Row_371_ok)
            (Packed53.rangeOne case6Row_372_ok)))
        (Packed53.rangeSplit 374
          (Packed53.rangeOne case6Row_373_ok)
          (Packed53.rangeSplit 375
            (Packed53.rangeOne case6Row_374_ok)
            (Packed53.rangeOne case6Row_375_ok))))
      (Packed53.rangeSplit 379
        (Packed53.rangeSplit 377
          (Packed53.rangeOne case6Row_376_ok)
          (Packed53.rangeSplit 378
            (Packed53.rangeOne case6Row_377_ok)
            (Packed53.rangeOne case6Row_378_ok)))
        (Packed53.rangeSplit 380
          (Packed53.rangeOne case6Row_379_ok)
          (Packed53.rangeSplit 381
            (Packed53.rangeOne case6Row_380_ok)
            (Packed53.rangeOne case6Row_381_ok))))))

end Conjectures.Erdos.P931
