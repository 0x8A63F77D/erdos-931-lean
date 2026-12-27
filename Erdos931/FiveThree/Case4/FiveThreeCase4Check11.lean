module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_460 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 460 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_460_bind : case4MRow_460 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 460 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_460_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 460 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_460_ok : checkLimbsB 32 4294967296 1009 1664 460 0 (spComb 0 case4MRow_460 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_461 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 461 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_461_bind : case4MRow_461 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 461 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_461_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 461 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_461_ok : checkLimbsB 32 4294967296 1009 1664 461 0 (spComb 0 case4MRow_461 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_462 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 462 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_462_bind : case4MRow_462 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 462 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_462_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 462 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_462_ok : checkLimbsB 32 4294967296 1009 1664 462 0 (spComb 0 case4MRow_462 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_463 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 463 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_463_bind : case4MRow_463 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 463 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_463_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 463 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_463_ok : checkLimbsB 32 4294967296 1009 1664 463 0 (spComb 0 case4MRow_463 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_464 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_464_bind : case4MRow_464 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_464_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 464 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_464_ok : checkLimbsB 32 4294967296 1009 1664 464 0 (spComb 0 case4MRow_464 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_465 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_465_bind : case4MRow_465 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_465_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 465 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_465_ok : checkLimbsB 32 4294967296 1009 1664 465 0 (spComb 0 case4MRow_465 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_466 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_466_bind : case4MRow_466 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_466_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 466 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_466_ok : checkLimbsB 32 4294967296 1009 1664 466 0 (spComb 0 case4MRow_466 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_467 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_467_bind : case4MRow_467 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_467_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 467 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_467_ok : checkLimbsB 32 4294967296 1009 1664 467 0 (spComb 0 case4MRow_467 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_468 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_468_bind : case4MRow_468 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_468_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 468 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_468_ok : checkLimbsB 32 4294967296 1009 1664 468 0 (spComb 0 case4MRow_468 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_469 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_469_bind : case4MRow_469 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_469_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 469 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_469_ok : checkLimbsB 32 4294967296 1009 1664 469 0 (spComb 0 case4MRow_469 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_470 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_470_bind : case4MRow_470 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_470_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 470 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_470_ok : checkLimbsB 32 4294967296 1009 1664 470 0 (spComb 0 case4MRow_470 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_471 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_471_bind : case4MRow_471 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_471_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 471 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_471_ok : checkLimbsB 32 4294967296 1009 1664 471 0 (spComb 0 case4MRow_471 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_472 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_472_bind : case4MRow_472 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_472_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 472 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_472_ok : checkLimbsB 32 4294967296 1009 1664 472 0 (spComb 0 case4MRow_472 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_473 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_473_bind : case4MRow_473 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_473_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 473 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_473_ok : checkLimbsB 32 4294967296 1009 1664 473 0 (spComb 0 case4MRow_473 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_474 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_474_bind : case4MRow_474 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_474_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 474 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_474_ok : checkLimbsB 32 4294967296 1009 1664 474 0 (spComb 0 case4MRow_474 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_475 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_475_bind : case4MRow_475 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_475_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 475 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_475_ok : checkLimbsB 32 4294967296 1009 1664 475 0 (spComb 0 case4MRow_475 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_476 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_476_bind : case4MRow_476 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_476_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 476 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_476_ok : checkLimbsB 32 4294967296 1009 1664 476 0 (spComb 0 case4MRow_476 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_477 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_477_bind : case4MRow_477 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_477_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 477 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_477_ok : checkLimbsB 32 4294967296 1009 1664 477 0 (spComb 0 case4MRow_477 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_478 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_478_bind : case4MRow_478 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_478_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 478 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_478_ok : checkLimbsB 32 4294967296 1009 1664 478 0 (spComb 0 case4MRow_478 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_479 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_479_bind : case4MRow_479 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_479_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 479 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_479_ok : checkLimbsB 32 4294967296 1009 1664 479 0 (spComb 0 case4MRow_479 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_480 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_480_bind : case4MRow_480 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_480_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 480 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_480_ok : checkLimbsB 32 4294967296 1009 1664 480 0 (spComb 0 case4MRow_480 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_481 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_481_bind : case4MRow_481 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_481_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 481 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_481_ok : checkLimbsB 32 4294967296 1009 1664 481 0 (spComb 0 case4MRow_481 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_11 : List (List ℕ) := [
  case4MRow_460, case4MRow_461, case4MRow_462, case4MRow_463, case4MRow_464, case4MRow_465, case4MRow_466, case4MRow_467,
  case4MRow_468, case4MRow_469, case4MRow_470, case4MRow_471, case4MRow_472, case4MRow_473, case4MRow_474, case4MRow_475,
  case4MRow_476, case4MRow_477, case4MRow_478, case4MRow_479, case4MRow_480, case4MRow_481
]
theorem case4MRows_11_len : case4MRows_11.length = 22 := by simp only [case4MRows_11, List.length_cons, List.length_nil]

theorem case4NBound_c11 (i : ℕ) (h1 : 460 ≤ i) (h2 : i < 482) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 471
    (Packed53.rangeSplit 465
      (Packed53.rangeSplit 462
        (Packed53.rangeSplit 461
          (Packed53.rangeOne case4NBound_460_ok)
          (Packed53.rangeOne case4NBound_461_ok))
        (Packed53.rangeSplit 463
          (Packed53.rangeOne case4NBound_462_ok)
          (Packed53.rangeSplit 464
            (Packed53.rangeOne case4NBound_463_ok)
            (Packed53.rangeOne case4NBound_464_ok))))
      (Packed53.rangeSplit 468
        (Packed53.rangeSplit 466
          (Packed53.rangeOne case4NBound_465_ok)
          (Packed53.rangeSplit 467
            (Packed53.rangeOne case4NBound_466_ok)
            (Packed53.rangeOne case4NBound_467_ok)))
        (Packed53.rangeSplit 469
          (Packed53.rangeOne case4NBound_468_ok)
          (Packed53.rangeSplit 470
            (Packed53.rangeOne case4NBound_469_ok)
            (Packed53.rangeOne case4NBound_470_ok)))))
    (Packed53.rangeSplit 476
      (Packed53.rangeSplit 473
        (Packed53.rangeSplit 472
          (Packed53.rangeOne case4NBound_471_ok)
          (Packed53.rangeOne case4NBound_472_ok))
        (Packed53.rangeSplit 474
          (Packed53.rangeOne case4NBound_473_ok)
          (Packed53.rangeSplit 475
            (Packed53.rangeOne case4NBound_474_ok)
            (Packed53.rangeOne case4NBound_475_ok))))
      (Packed53.rangeSplit 479
        (Packed53.rangeSplit 477
          (Packed53.rangeOne case4NBound_476_ok)
          (Packed53.rangeSplit 478
            (Packed53.rangeOne case4NBound_477_ok)
            (Packed53.rangeOne case4NBound_478_ok)))
        (Packed53.rangeSplit 480
          (Packed53.rangeOne case4NBound_479_ok)
          (Packed53.rangeSplit 481
            (Packed53.rangeOne case4NBound_480_ok)
            (Packed53.rangeOne case4NBound_481_ok))))))

theorem case4MRow_bind_c11 (i : ℕ) (h1 : 460 ≤ i) (h2 : i < 482) :
    case4MRows_11.getD (i - 460) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 471
    (Packed53.rangeSplit 465
      (Packed53.rangeSplit 462
        (Packed53.rangeSplit 461
          (Packed53.rangeOne case4MRow_460_bind)
          (Packed53.rangeOne case4MRow_461_bind))
        (Packed53.rangeSplit 463
          (Packed53.rangeOne case4MRow_462_bind)
          (Packed53.rangeSplit 464
            (Packed53.rangeOne case4MRow_463_bind)
            (Packed53.rangeOne case4MRow_464_bind))))
      (Packed53.rangeSplit 468
        (Packed53.rangeSplit 466
          (Packed53.rangeOne case4MRow_465_bind)
          (Packed53.rangeSplit 467
            (Packed53.rangeOne case4MRow_466_bind)
            (Packed53.rangeOne case4MRow_467_bind)))
        (Packed53.rangeSplit 469
          (Packed53.rangeOne case4MRow_468_bind)
          (Packed53.rangeSplit 470
            (Packed53.rangeOne case4MRow_469_bind)
            (Packed53.rangeOne case4MRow_470_bind)))))
    (Packed53.rangeSplit 476
      (Packed53.rangeSplit 473
        (Packed53.rangeSplit 472
          (Packed53.rangeOne case4MRow_471_bind)
          (Packed53.rangeOne case4MRow_472_bind))
        (Packed53.rangeSplit 474
          (Packed53.rangeOne case4MRow_473_bind)
          (Packed53.rangeSplit 475
            (Packed53.rangeOne case4MRow_474_bind)
            (Packed53.rangeOne case4MRow_475_bind))))
      (Packed53.rangeSplit 479
        (Packed53.rangeSplit 477
          (Packed53.rangeOne case4MRow_476_bind)
          (Packed53.rangeSplit 478
            (Packed53.rangeOne case4MRow_477_bind)
            (Packed53.rangeOne case4MRow_478_bind)))
        (Packed53.rangeSplit 480
          (Packed53.rangeOne case4MRow_479_bind)
          (Packed53.rangeSplit 481
            (Packed53.rangeOne case4MRow_480_bind)
            (Packed53.rangeOne case4MRow_481_bind))))))

theorem case4Row_ok_c11 (i : ℕ) (h1 : 460 ≤ i) (h2 : i < 482) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_11.getD (i - 460) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 471
    (Packed53.rangeSplit 465
      (Packed53.rangeSplit 462
        (Packed53.rangeSplit 461
          (Packed53.rangeOne case4Row_460_ok)
          (Packed53.rangeOne case4Row_461_ok))
        (Packed53.rangeSplit 463
          (Packed53.rangeOne case4Row_462_ok)
          (Packed53.rangeSplit 464
            (Packed53.rangeOne case4Row_463_ok)
            (Packed53.rangeOne case4Row_464_ok))))
      (Packed53.rangeSplit 468
        (Packed53.rangeSplit 466
          (Packed53.rangeOne case4Row_465_ok)
          (Packed53.rangeSplit 467
            (Packed53.rangeOne case4Row_466_ok)
            (Packed53.rangeOne case4Row_467_ok)))
        (Packed53.rangeSplit 469
          (Packed53.rangeOne case4Row_468_ok)
          (Packed53.rangeSplit 470
            (Packed53.rangeOne case4Row_469_ok)
            (Packed53.rangeOne case4Row_470_ok)))))
    (Packed53.rangeSplit 476
      (Packed53.rangeSplit 473
        (Packed53.rangeSplit 472
          (Packed53.rangeOne case4Row_471_ok)
          (Packed53.rangeOne case4Row_472_ok))
        (Packed53.rangeSplit 474
          (Packed53.rangeOne case4Row_473_ok)
          (Packed53.rangeSplit 475
            (Packed53.rangeOne case4Row_474_ok)
            (Packed53.rangeOne case4Row_475_ok))))
      (Packed53.rangeSplit 479
        (Packed53.rangeSplit 477
          (Packed53.rangeOne case4Row_476_ok)
          (Packed53.rangeSplit 478
            (Packed53.rangeOne case4Row_477_ok)
            (Packed53.rangeOne case4Row_478_ok)))
        (Packed53.rangeSplit 480
          (Packed53.rangeOne case4Row_479_ok)
          (Packed53.rangeSplit 481
            (Packed53.rangeOne case4Row_480_ok)
            (Packed53.rangeOne case4Row_481_ok))))))

end Conjectures.Erdos.P931
