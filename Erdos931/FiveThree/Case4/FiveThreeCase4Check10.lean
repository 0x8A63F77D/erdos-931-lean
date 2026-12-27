module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_437 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 437 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_437_bind : case4MRow_437 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 437 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_437_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 437 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_437_ok : checkLimbsB 32 4294967296 1009 1664 437 0 (spComb 0 case4MRow_437 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_438 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 438 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_438_bind : case4MRow_438 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 438 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_438_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 438 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_438_ok : checkLimbsB 32 4294967296 1009 1664 438 0 (spComb 0 case4MRow_438 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_439 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 439 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_439_bind : case4MRow_439 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 439 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_439_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 439 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_439_ok : checkLimbsB 32 4294967296 1009 1664 439 0 (spComb 0 case4MRow_439 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_440 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 440 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_440_bind : case4MRow_440 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 440 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_440_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 440 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_440_ok : checkLimbsB 32 4294967296 1009 1664 440 0 (spComb 0 case4MRow_440 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_441 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 441 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_441_bind : case4MRow_441 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 441 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_441_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 441 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_441_ok : checkLimbsB 32 4294967296 1009 1664 441 0 (spComb 0 case4MRow_441 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_442 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 442 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_442_bind : case4MRow_442 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 442 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_442_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 442 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_442_ok : checkLimbsB 32 4294967296 1009 1664 442 0 (spComb 0 case4MRow_442 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_443 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 443 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_443_bind : case4MRow_443 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 443 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_443_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 443 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_443_ok : checkLimbsB 32 4294967296 1009 1664 443 0 (spComb 0 case4MRow_443 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_444 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 444 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_444_bind : case4MRow_444 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 444 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_444_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 444 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_444_ok : checkLimbsB 32 4294967296 1009 1664 444 0 (spComb 0 case4MRow_444 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_445 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 445 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_445_bind : case4MRow_445 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 445 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_445_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 445 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_445_ok : checkLimbsB 32 4294967296 1009 1664 445 0 (spComb 0 case4MRow_445 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_446 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 446 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_446_bind : case4MRow_446 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 446 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_446_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 446 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_446_ok : checkLimbsB 32 4294967296 1009 1664 446 0 (spComb 0 case4MRow_446 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_447 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 447 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_447_bind : case4MRow_447 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 447 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_447_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 447 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_447_ok : checkLimbsB 32 4294967296 1009 1664 447 0 (spComb 0 case4MRow_447 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_448 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 448 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_448_bind : case4MRow_448 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 448 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_448_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 448 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_448_ok : checkLimbsB 32 4294967296 1009 1664 448 0 (spComb 0 case4MRow_448 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_449 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 449 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_449_bind : case4MRow_449 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 449 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_449_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 449 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_449_ok : checkLimbsB 32 4294967296 1009 1664 449 0 (spComb 0 case4MRow_449 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_450 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 450 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_450_bind : case4MRow_450 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 450 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_450_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 450 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_450_ok : checkLimbsB 32 4294967296 1009 1664 450 0 (spComb 0 case4MRow_450 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_451 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 451 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_451_bind : case4MRow_451 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 451 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_451_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 451 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_451_ok : checkLimbsB 32 4294967296 1009 1664 451 0 (spComb 0 case4MRow_451 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_452 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 452 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_452_bind : case4MRow_452 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 452 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_452_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 452 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_452_ok : checkLimbsB 32 4294967296 1009 1664 452 0 (spComb 0 case4MRow_452 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_453 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 453 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_453_bind : case4MRow_453 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 453 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_453_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 453 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_453_ok : checkLimbsB 32 4294967296 1009 1664 453 0 (spComb 0 case4MRow_453 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_454 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 454 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_454_bind : case4MRow_454 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 454 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_454_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 454 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_454_ok : checkLimbsB 32 4294967296 1009 1664 454 0 (spComb 0 case4MRow_454 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_455 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 455 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_455_bind : case4MRow_455 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 455 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_455_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 455 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_455_ok : checkLimbsB 32 4294967296 1009 1664 455 0 (spComb 0 case4MRow_455 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_456 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 456 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_456_bind : case4MRow_456 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 456 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_456_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 456 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_456_ok : checkLimbsB 32 4294967296 1009 1664 456 0 (spComb 0 case4MRow_456 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_457 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 457 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_457_bind : case4MRow_457 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 457 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_457_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 457 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_457_ok : checkLimbsB 32 4294967296 1009 1664 457 0 (spComb 0 case4MRow_457 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_458 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 458 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_458_bind : case4MRow_458 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 458 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_458_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 458 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_458_ok : checkLimbsB 32 4294967296 1009 1664 458 0 (spComb 0 case4MRow_458 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_459 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 459 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_459_bind : case4MRow_459 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 459 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_459_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 459 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_459_ok : checkLimbsB 32 4294967296 1009 1664 459 0 (spComb 0 case4MRow_459 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_10 : List (List ℕ) := [
  case4MRow_437, case4MRow_438, case4MRow_439, case4MRow_440, case4MRow_441, case4MRow_442, case4MRow_443, case4MRow_444,
  case4MRow_445, case4MRow_446, case4MRow_447, case4MRow_448, case4MRow_449, case4MRow_450, case4MRow_451, case4MRow_452,
  case4MRow_453, case4MRow_454, case4MRow_455, case4MRow_456, case4MRow_457, case4MRow_458, case4MRow_459
]
theorem case4MRows_10_len : case4MRows_10.length = 23 := by simp only [case4MRows_10, List.length_cons, List.length_nil]

theorem case4NBound_c10 (i : ℕ) (h1 : 437 ≤ i) (h2 : i < 460) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 448
    (Packed53.rangeSplit 442
      (Packed53.rangeSplit 439
        (Packed53.rangeSplit 438
          (Packed53.rangeOne case4NBound_437_ok)
          (Packed53.rangeOne case4NBound_438_ok))
        (Packed53.rangeSplit 440
          (Packed53.rangeOne case4NBound_439_ok)
          (Packed53.rangeSplit 441
            (Packed53.rangeOne case4NBound_440_ok)
            (Packed53.rangeOne case4NBound_441_ok))))
      (Packed53.rangeSplit 445
        (Packed53.rangeSplit 443
          (Packed53.rangeOne case4NBound_442_ok)
          (Packed53.rangeSplit 444
            (Packed53.rangeOne case4NBound_443_ok)
            (Packed53.rangeOne case4NBound_444_ok)))
        (Packed53.rangeSplit 446
          (Packed53.rangeOne case4NBound_445_ok)
          (Packed53.rangeSplit 447
            (Packed53.rangeOne case4NBound_446_ok)
            (Packed53.rangeOne case4NBound_447_ok)))))
    (Packed53.rangeSplit 454
      (Packed53.rangeSplit 451
        (Packed53.rangeSplit 449
          (Packed53.rangeOne case4NBound_448_ok)
          (Packed53.rangeSplit 450
            (Packed53.rangeOne case4NBound_449_ok)
            (Packed53.rangeOne case4NBound_450_ok)))
        (Packed53.rangeSplit 452
          (Packed53.rangeOne case4NBound_451_ok)
          (Packed53.rangeSplit 453
            (Packed53.rangeOne case4NBound_452_ok)
            (Packed53.rangeOne case4NBound_453_ok))))
      (Packed53.rangeSplit 457
        (Packed53.rangeSplit 455
          (Packed53.rangeOne case4NBound_454_ok)
          (Packed53.rangeSplit 456
            (Packed53.rangeOne case4NBound_455_ok)
            (Packed53.rangeOne case4NBound_456_ok)))
        (Packed53.rangeSplit 458
          (Packed53.rangeOne case4NBound_457_ok)
          (Packed53.rangeSplit 459
            (Packed53.rangeOne case4NBound_458_ok)
            (Packed53.rangeOne case4NBound_459_ok))))))

theorem case4MRow_bind_c10 (i : ℕ) (h1 : 437 ≤ i) (h2 : i < 460) :
    case4MRows_10.getD (i - 437) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 448
    (Packed53.rangeSplit 442
      (Packed53.rangeSplit 439
        (Packed53.rangeSplit 438
          (Packed53.rangeOne case4MRow_437_bind)
          (Packed53.rangeOne case4MRow_438_bind))
        (Packed53.rangeSplit 440
          (Packed53.rangeOne case4MRow_439_bind)
          (Packed53.rangeSplit 441
            (Packed53.rangeOne case4MRow_440_bind)
            (Packed53.rangeOne case4MRow_441_bind))))
      (Packed53.rangeSplit 445
        (Packed53.rangeSplit 443
          (Packed53.rangeOne case4MRow_442_bind)
          (Packed53.rangeSplit 444
            (Packed53.rangeOne case4MRow_443_bind)
            (Packed53.rangeOne case4MRow_444_bind)))
        (Packed53.rangeSplit 446
          (Packed53.rangeOne case4MRow_445_bind)
          (Packed53.rangeSplit 447
            (Packed53.rangeOne case4MRow_446_bind)
            (Packed53.rangeOne case4MRow_447_bind)))))
    (Packed53.rangeSplit 454
      (Packed53.rangeSplit 451
        (Packed53.rangeSplit 449
          (Packed53.rangeOne case4MRow_448_bind)
          (Packed53.rangeSplit 450
            (Packed53.rangeOne case4MRow_449_bind)
            (Packed53.rangeOne case4MRow_450_bind)))
        (Packed53.rangeSplit 452
          (Packed53.rangeOne case4MRow_451_bind)
          (Packed53.rangeSplit 453
            (Packed53.rangeOne case4MRow_452_bind)
            (Packed53.rangeOne case4MRow_453_bind))))
      (Packed53.rangeSplit 457
        (Packed53.rangeSplit 455
          (Packed53.rangeOne case4MRow_454_bind)
          (Packed53.rangeSplit 456
            (Packed53.rangeOne case4MRow_455_bind)
            (Packed53.rangeOne case4MRow_456_bind)))
        (Packed53.rangeSplit 458
          (Packed53.rangeOne case4MRow_457_bind)
          (Packed53.rangeSplit 459
            (Packed53.rangeOne case4MRow_458_bind)
            (Packed53.rangeOne case4MRow_459_bind))))))

theorem case4Row_ok_c10 (i : ℕ) (h1 : 437 ≤ i) (h2 : i < 460) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_10.getD (i - 437) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 448
    (Packed53.rangeSplit 442
      (Packed53.rangeSplit 439
        (Packed53.rangeSplit 438
          (Packed53.rangeOne case4Row_437_ok)
          (Packed53.rangeOne case4Row_438_ok))
        (Packed53.rangeSplit 440
          (Packed53.rangeOne case4Row_439_ok)
          (Packed53.rangeSplit 441
            (Packed53.rangeOne case4Row_440_ok)
            (Packed53.rangeOne case4Row_441_ok))))
      (Packed53.rangeSplit 445
        (Packed53.rangeSplit 443
          (Packed53.rangeOne case4Row_442_ok)
          (Packed53.rangeSplit 444
            (Packed53.rangeOne case4Row_443_ok)
            (Packed53.rangeOne case4Row_444_ok)))
        (Packed53.rangeSplit 446
          (Packed53.rangeOne case4Row_445_ok)
          (Packed53.rangeSplit 447
            (Packed53.rangeOne case4Row_446_ok)
            (Packed53.rangeOne case4Row_447_ok)))))
    (Packed53.rangeSplit 454
      (Packed53.rangeSplit 451
        (Packed53.rangeSplit 449
          (Packed53.rangeOne case4Row_448_ok)
          (Packed53.rangeSplit 450
            (Packed53.rangeOne case4Row_449_ok)
            (Packed53.rangeOne case4Row_450_ok)))
        (Packed53.rangeSplit 452
          (Packed53.rangeOne case4Row_451_ok)
          (Packed53.rangeSplit 453
            (Packed53.rangeOne case4Row_452_ok)
            (Packed53.rangeOne case4Row_453_ok))))
      (Packed53.rangeSplit 457
        (Packed53.rangeSplit 455
          (Packed53.rangeOne case4Row_454_ok)
          (Packed53.rangeSplit 456
            (Packed53.rangeOne case4Row_455_ok)
            (Packed53.rangeOne case4Row_456_ok)))
        (Packed53.rangeSplit 458
          (Packed53.rangeOne case4Row_457_ok)
          (Packed53.rangeSplit 459
            (Packed53.rangeOne case4Row_458_ok)
            (Packed53.rangeOne case4Row_459_ok))))))

end Conjectures.Erdos.P931
