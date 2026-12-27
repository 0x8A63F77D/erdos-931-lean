module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_377 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_377_bind : case3MRow_377 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_377_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 377 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_377_ok : checkLimbsB 32 4294967296 1009 1649 377 0 (spComb 0 case3MRow_377 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_378 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_378_bind : case3MRow_378 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_378_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 378 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_378_ok : checkLimbsB 32 4294967296 1009 1649 378 0 (spComb 0 case3MRow_378 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_379 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_379_bind : case3MRow_379 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_379_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 379 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_379_ok : checkLimbsB 32 4294967296 1009 1649 379 0 (spComb 0 case3MRow_379 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_380 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_380_bind : case3MRow_380 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_380_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 380 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_380_ok : checkLimbsB 32 4294967296 1009 1649 380 0 (spComb 0 case3MRow_380 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_381 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_381_bind : case3MRow_381 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_381_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 381 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_381_ok : checkLimbsB 32 4294967296 1009 1649 381 0 (spComb 0 case3MRow_381 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_382 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_382_bind : case3MRow_382 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_382_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 382 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_382_ok : checkLimbsB 32 4294967296 1009 1649 382 0 (spComb 0 case3MRow_382 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_383 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_383_bind : case3MRow_383 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_383_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 383 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_383_ok : checkLimbsB 32 4294967296 1009 1649 383 0 (spComb 0 case3MRow_383 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_384 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_384_bind : case3MRow_384 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_384_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 384 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_384_ok : checkLimbsB 32 4294967296 1009 1649 384 0 (spComb 0 case3MRow_384 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_385 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_385_bind : case3MRow_385 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_385_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 385 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_385_ok : checkLimbsB 32 4294967296 1009 1649 385 0 (spComb 0 case3MRow_385 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_386 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_386_bind : case3MRow_386 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_386_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 386 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_386_ok : checkLimbsB 32 4294967296 1009 1649 386 0 (spComb 0 case3MRow_386 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_387 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_387_bind : case3MRow_387 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_387_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 387 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_387_ok : checkLimbsB 32 4294967296 1009 1649 387 0 (spComb 0 case3MRow_387 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_388 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_388_bind : case3MRow_388 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_388_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 388 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_388_ok : checkLimbsB 32 4294967296 1009 1649 388 0 (spComb 0 case3MRow_388 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_389 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_389_bind : case3MRow_389 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_389_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 389 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_389_ok : checkLimbsB 32 4294967296 1009 1649 389 0 (spComb 0 case3MRow_389 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_390 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_390_bind : case3MRow_390 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_390_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 390 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_390_ok : checkLimbsB 32 4294967296 1009 1649 390 0 (spComb 0 case3MRow_390 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_391 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_391_bind : case3MRow_391 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_391_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 391 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_391_ok : checkLimbsB 32 4294967296 1009 1649 391 0 (spComb 0 case3MRow_391 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_392 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_392_bind : case3MRow_392 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_392_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 392 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_392_ok : checkLimbsB 32 4294967296 1009 1649 392 0 (spComb 0 case3MRow_392 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_393 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_393_bind : case3MRow_393 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_393_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 393 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_393_ok : checkLimbsB 32 4294967296 1009 1649 393 0 (spComb 0 case3MRow_393 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_394 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_394_bind : case3MRow_394 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_394_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 394 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_394_ok : checkLimbsB 32 4294967296 1009 1649 394 0 (spComb 0 case3MRow_394 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_395 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_395_bind : case3MRow_395 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_395_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 395 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_395_ok : checkLimbsB 32 4294967296 1009 1649 395 0 (spComb 0 case3MRow_395 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_396 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_396_bind : case3MRow_396 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_396_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 396 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_396_ok : checkLimbsB 32 4294967296 1009 1649 396 0 (spComb 0 case3MRow_396 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_397 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_397_bind : case3MRow_397 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_397_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 397 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_397_ok : checkLimbsB 32 4294967296 1009 1649 397 0 (spComb 0 case3MRow_397 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_398 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_398_bind : case3MRow_398 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_398_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 398 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_398_ok : checkLimbsB 32 4294967296 1009 1649 398 0 (spComb 0 case3MRow_398 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_9 : List (List ℕ) := [
  case3MRow_377, case3MRow_378, case3MRow_379, case3MRow_380, case3MRow_381, case3MRow_382, case3MRow_383, case3MRow_384,
  case3MRow_385, case3MRow_386, case3MRow_387, case3MRow_388, case3MRow_389, case3MRow_390, case3MRow_391, case3MRow_392,
  case3MRow_393, case3MRow_394, case3MRow_395, case3MRow_396, case3MRow_397, case3MRow_398
]
theorem case3MRows_9_len : case3MRows_9.length = 22 := by simp only [case3MRows_9, List.length_cons, List.length_nil]

theorem case3NBound_c9 (i : ℕ) (h1 : 377 ≤ i) (h2 : i < 399) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 388
    (Packed53.rangeSplit 382
      (Packed53.rangeSplit 379
        (Packed53.rangeSplit 378
          (Packed53.rangeOne case3NBound_377_ok)
          (Packed53.rangeOne case3NBound_378_ok))
        (Packed53.rangeSplit 380
          (Packed53.rangeOne case3NBound_379_ok)
          (Packed53.rangeSplit 381
            (Packed53.rangeOne case3NBound_380_ok)
            (Packed53.rangeOne case3NBound_381_ok))))
      (Packed53.rangeSplit 385
        (Packed53.rangeSplit 383
          (Packed53.rangeOne case3NBound_382_ok)
          (Packed53.rangeSplit 384
            (Packed53.rangeOne case3NBound_383_ok)
            (Packed53.rangeOne case3NBound_384_ok)))
        (Packed53.rangeSplit 386
          (Packed53.rangeOne case3NBound_385_ok)
          (Packed53.rangeSplit 387
            (Packed53.rangeOne case3NBound_386_ok)
            (Packed53.rangeOne case3NBound_387_ok)))))
    (Packed53.rangeSplit 393
      (Packed53.rangeSplit 390
        (Packed53.rangeSplit 389
          (Packed53.rangeOne case3NBound_388_ok)
          (Packed53.rangeOne case3NBound_389_ok))
        (Packed53.rangeSplit 391
          (Packed53.rangeOne case3NBound_390_ok)
          (Packed53.rangeSplit 392
            (Packed53.rangeOne case3NBound_391_ok)
            (Packed53.rangeOne case3NBound_392_ok))))
      (Packed53.rangeSplit 396
        (Packed53.rangeSplit 394
          (Packed53.rangeOne case3NBound_393_ok)
          (Packed53.rangeSplit 395
            (Packed53.rangeOne case3NBound_394_ok)
            (Packed53.rangeOne case3NBound_395_ok)))
        (Packed53.rangeSplit 397
          (Packed53.rangeOne case3NBound_396_ok)
          (Packed53.rangeSplit 398
            (Packed53.rangeOne case3NBound_397_ok)
            (Packed53.rangeOne case3NBound_398_ok))))))

theorem case3MRow_bind_c9 (i : ℕ) (h1 : 377 ≤ i) (h2 : i < 399) :
    case3MRows_9.getD (i - 377) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 388
    (Packed53.rangeSplit 382
      (Packed53.rangeSplit 379
        (Packed53.rangeSplit 378
          (Packed53.rangeOne case3MRow_377_bind)
          (Packed53.rangeOne case3MRow_378_bind))
        (Packed53.rangeSplit 380
          (Packed53.rangeOne case3MRow_379_bind)
          (Packed53.rangeSplit 381
            (Packed53.rangeOne case3MRow_380_bind)
            (Packed53.rangeOne case3MRow_381_bind))))
      (Packed53.rangeSplit 385
        (Packed53.rangeSplit 383
          (Packed53.rangeOne case3MRow_382_bind)
          (Packed53.rangeSplit 384
            (Packed53.rangeOne case3MRow_383_bind)
            (Packed53.rangeOne case3MRow_384_bind)))
        (Packed53.rangeSplit 386
          (Packed53.rangeOne case3MRow_385_bind)
          (Packed53.rangeSplit 387
            (Packed53.rangeOne case3MRow_386_bind)
            (Packed53.rangeOne case3MRow_387_bind)))))
    (Packed53.rangeSplit 393
      (Packed53.rangeSplit 390
        (Packed53.rangeSplit 389
          (Packed53.rangeOne case3MRow_388_bind)
          (Packed53.rangeOne case3MRow_389_bind))
        (Packed53.rangeSplit 391
          (Packed53.rangeOne case3MRow_390_bind)
          (Packed53.rangeSplit 392
            (Packed53.rangeOne case3MRow_391_bind)
            (Packed53.rangeOne case3MRow_392_bind))))
      (Packed53.rangeSplit 396
        (Packed53.rangeSplit 394
          (Packed53.rangeOne case3MRow_393_bind)
          (Packed53.rangeSplit 395
            (Packed53.rangeOne case3MRow_394_bind)
            (Packed53.rangeOne case3MRow_395_bind)))
        (Packed53.rangeSplit 397
          (Packed53.rangeOne case3MRow_396_bind)
          (Packed53.rangeSplit 398
            (Packed53.rangeOne case3MRow_397_bind)
            (Packed53.rangeOne case3MRow_398_bind))))))

theorem case3Row_ok_c9 (i : ℕ) (h1 : 377 ≤ i) (h2 : i < 399) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_9.getD (i - 377) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 388
    (Packed53.rangeSplit 382
      (Packed53.rangeSplit 379
        (Packed53.rangeSplit 378
          (Packed53.rangeOne case3Row_377_ok)
          (Packed53.rangeOne case3Row_378_ok))
        (Packed53.rangeSplit 380
          (Packed53.rangeOne case3Row_379_ok)
          (Packed53.rangeSplit 381
            (Packed53.rangeOne case3Row_380_ok)
            (Packed53.rangeOne case3Row_381_ok))))
      (Packed53.rangeSplit 385
        (Packed53.rangeSplit 383
          (Packed53.rangeOne case3Row_382_ok)
          (Packed53.rangeSplit 384
            (Packed53.rangeOne case3Row_383_ok)
            (Packed53.rangeOne case3Row_384_ok)))
        (Packed53.rangeSplit 386
          (Packed53.rangeOne case3Row_385_ok)
          (Packed53.rangeSplit 387
            (Packed53.rangeOne case3Row_386_ok)
            (Packed53.rangeOne case3Row_387_ok)))))
    (Packed53.rangeSplit 393
      (Packed53.rangeSplit 390
        (Packed53.rangeSplit 389
          (Packed53.rangeOne case3Row_388_ok)
          (Packed53.rangeOne case3Row_389_ok))
        (Packed53.rangeSplit 391
          (Packed53.rangeOne case3Row_390_ok)
          (Packed53.rangeSplit 392
            (Packed53.rangeOne case3Row_391_ok)
            (Packed53.rangeOne case3Row_392_ok))))
      (Packed53.rangeSplit 396
        (Packed53.rangeSplit 394
          (Packed53.rangeOne case3Row_393_ok)
          (Packed53.rangeSplit 395
            (Packed53.rangeOne case3Row_394_ok)
            (Packed53.rangeOne case3Row_395_ok)))
        (Packed53.rangeSplit 397
          (Packed53.rangeOne case3Row_396_ok)
          (Packed53.rangeSplit 398
            (Packed53.rangeOne case3Row_397_ok)
            (Packed53.rangeOne case3Row_398_ok))))))

end Conjectures.Erdos.P931
