module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_506 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_506_bind : case6MRow_506 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_506_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 506 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_506_ok : checkLimbsB 32 4294967296 1009 1601 506 0 (spComb 0 case6MRow_506 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_507 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_507_bind : case6MRow_507 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_507_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 507 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_507_ok : checkLimbsB 32 4294967296 1009 1601 507 0 (spComb 0 case6MRow_507 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_508 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_508_bind : case6MRow_508 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_508_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 508 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_508_ok : checkLimbsB 32 4294967296 1009 1601 508 0 (spComb 0 case6MRow_508 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_509 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_509_bind : case6MRow_509 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_509_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 509 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_509_ok : checkLimbsB 32 4294967296 1009 1601 509 0 (spComb 0 case6MRow_509 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_510 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_510_bind : case6MRow_510 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_510_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 510 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_510_ok : checkLimbsB 32 4294967296 1009 1601 510 0 (spComb 0 case6MRow_510 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_511 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_511_bind : case6MRow_511 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_511_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 511 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_511_ok : checkLimbsB 32 4294967296 1009 1601 511 0 (spComb 0 case6MRow_511 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_512 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_512_bind : case6MRow_512 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_512_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 512 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_512_ok : checkLimbsB 32 4294967296 1009 1601 512 0 (spComb 0 case6MRow_512 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_513 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_513_bind : case6MRow_513 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_513_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 513 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_513_ok : checkLimbsB 32 4294967296 1009 1601 513 0 (spComb 0 case6MRow_513 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_514 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_514_bind : case6MRow_514 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_514_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 514 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_514_ok : checkLimbsB 32 4294967296 1009 1601 514 0 (spComb 0 case6MRow_514 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_515 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_515_bind : case6MRow_515 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_515_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 515 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_515_ok : checkLimbsB 32 4294967296 1009 1601 515 0 (spComb 0 case6MRow_515 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_516 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_516_bind : case6MRow_516 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_516_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 516 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_516_ok : checkLimbsB 32 4294967296 1009 1601 516 0 (spComb 0 case6MRow_516 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_517 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_517_bind : case6MRow_517 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_517_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 517 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_517_ok : checkLimbsB 32 4294967296 1009 1601 517 0 (spComb 0 case6MRow_517 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_518 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_518_bind : case6MRow_518 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_518_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 518 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_518_ok : checkLimbsB 32 4294967296 1009 1601 518 0 (spComb 0 case6MRow_518 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_519 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_519_bind : case6MRow_519 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_519_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 519 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_519_ok : checkLimbsB 32 4294967296 1009 1601 519 0 (spComb 0 case6MRow_519 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_520 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_520_bind : case6MRow_520 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_520_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 520 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_520_ok : checkLimbsB 32 4294967296 1009 1601 520 0 (spComb 0 case6MRow_520 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_521 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_521_bind : case6MRow_521 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_521_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 521 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_521_ok : checkLimbsB 32 4294967296 1009 1601 521 0 (spComb 0 case6MRow_521 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_522 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_522_bind : case6MRow_522 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_522_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 522 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_522_ok : checkLimbsB 32 4294967296 1009 1601 522 0 (spComb 0 case6MRow_522 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_523 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_523_bind : case6MRow_523 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_523_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 523 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_523_ok : checkLimbsB 32 4294967296 1009 1601 523 0 (spComb 0 case6MRow_523 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_524 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_524_bind : case6MRow_524 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_524_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 524 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_524_ok : checkLimbsB 32 4294967296 1009 1601 524 0 (spComb 0 case6MRow_524 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_525 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_525_bind : case6MRow_525 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_525_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 525 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_525_ok : checkLimbsB 32 4294967296 1009 1601 525 0 (spComb 0 case6MRow_525 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_526 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_526_bind : case6MRow_526 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_526_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 526 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_526_ok : checkLimbsB 32 4294967296 1009 1601 526 0 (spComb 0 case6MRow_526 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_527 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_527_bind : case6MRow_527 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_527_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 527 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_527_ok : checkLimbsB 32 4294967296 1009 1601 527 0 (spComb 0 case6MRow_527 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_528 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_528_bind : case6MRow_528 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_528_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 528 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_528_ok : checkLimbsB 32 4294967296 1009 1601 528 0 (spComb 0 case6MRow_528 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_12 : List (List ℕ) := [
  case6MRow_506, case6MRow_507, case6MRow_508, case6MRow_509, case6MRow_510, case6MRow_511, case6MRow_512, case6MRow_513,
  case6MRow_514, case6MRow_515, case6MRow_516, case6MRow_517, case6MRow_518, case6MRow_519, case6MRow_520, case6MRow_521,
  case6MRow_522, case6MRow_523, case6MRow_524, case6MRow_525, case6MRow_526, case6MRow_527, case6MRow_528
]
theorem case6MRows_12_len : case6MRows_12.length = 23 := by simp only [case6MRows_12, List.length_cons, List.length_nil]

theorem case6NBound_c12 (i : ℕ) (h1 : 506 ≤ i) (h2 : i < 529) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 517
    (Packed53.rangeSplit 511
      (Packed53.rangeSplit 508
        (Packed53.rangeSplit 507
          (Packed53.rangeOne case6NBound_506_ok)
          (Packed53.rangeOne case6NBound_507_ok))
        (Packed53.rangeSplit 509
          (Packed53.rangeOne case6NBound_508_ok)
          (Packed53.rangeSplit 510
            (Packed53.rangeOne case6NBound_509_ok)
            (Packed53.rangeOne case6NBound_510_ok))))
      (Packed53.rangeSplit 514
        (Packed53.rangeSplit 512
          (Packed53.rangeOne case6NBound_511_ok)
          (Packed53.rangeSplit 513
            (Packed53.rangeOne case6NBound_512_ok)
            (Packed53.rangeOne case6NBound_513_ok)))
        (Packed53.rangeSplit 515
          (Packed53.rangeOne case6NBound_514_ok)
          (Packed53.rangeSplit 516
            (Packed53.rangeOne case6NBound_515_ok)
            (Packed53.rangeOne case6NBound_516_ok)))))
    (Packed53.rangeSplit 523
      (Packed53.rangeSplit 520
        (Packed53.rangeSplit 518
          (Packed53.rangeOne case6NBound_517_ok)
          (Packed53.rangeSplit 519
            (Packed53.rangeOne case6NBound_518_ok)
            (Packed53.rangeOne case6NBound_519_ok)))
        (Packed53.rangeSplit 521
          (Packed53.rangeOne case6NBound_520_ok)
          (Packed53.rangeSplit 522
            (Packed53.rangeOne case6NBound_521_ok)
            (Packed53.rangeOne case6NBound_522_ok))))
      (Packed53.rangeSplit 526
        (Packed53.rangeSplit 524
          (Packed53.rangeOne case6NBound_523_ok)
          (Packed53.rangeSplit 525
            (Packed53.rangeOne case6NBound_524_ok)
            (Packed53.rangeOne case6NBound_525_ok)))
        (Packed53.rangeSplit 527
          (Packed53.rangeOne case6NBound_526_ok)
          (Packed53.rangeSplit 528
            (Packed53.rangeOne case6NBound_527_ok)
            (Packed53.rangeOne case6NBound_528_ok))))))

theorem case6MRow_bind_c12 (i : ℕ) (h1 : 506 ≤ i) (h2 : i < 529) :
    case6MRows_12.getD (i - 506) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 517
    (Packed53.rangeSplit 511
      (Packed53.rangeSplit 508
        (Packed53.rangeSplit 507
          (Packed53.rangeOne case6MRow_506_bind)
          (Packed53.rangeOne case6MRow_507_bind))
        (Packed53.rangeSplit 509
          (Packed53.rangeOne case6MRow_508_bind)
          (Packed53.rangeSplit 510
            (Packed53.rangeOne case6MRow_509_bind)
            (Packed53.rangeOne case6MRow_510_bind))))
      (Packed53.rangeSplit 514
        (Packed53.rangeSplit 512
          (Packed53.rangeOne case6MRow_511_bind)
          (Packed53.rangeSplit 513
            (Packed53.rangeOne case6MRow_512_bind)
            (Packed53.rangeOne case6MRow_513_bind)))
        (Packed53.rangeSplit 515
          (Packed53.rangeOne case6MRow_514_bind)
          (Packed53.rangeSplit 516
            (Packed53.rangeOne case6MRow_515_bind)
            (Packed53.rangeOne case6MRow_516_bind)))))
    (Packed53.rangeSplit 523
      (Packed53.rangeSplit 520
        (Packed53.rangeSplit 518
          (Packed53.rangeOne case6MRow_517_bind)
          (Packed53.rangeSplit 519
            (Packed53.rangeOne case6MRow_518_bind)
            (Packed53.rangeOne case6MRow_519_bind)))
        (Packed53.rangeSplit 521
          (Packed53.rangeOne case6MRow_520_bind)
          (Packed53.rangeSplit 522
            (Packed53.rangeOne case6MRow_521_bind)
            (Packed53.rangeOne case6MRow_522_bind))))
      (Packed53.rangeSplit 526
        (Packed53.rangeSplit 524
          (Packed53.rangeOne case6MRow_523_bind)
          (Packed53.rangeSplit 525
            (Packed53.rangeOne case6MRow_524_bind)
            (Packed53.rangeOne case6MRow_525_bind)))
        (Packed53.rangeSplit 527
          (Packed53.rangeOne case6MRow_526_bind)
          (Packed53.rangeSplit 528
            (Packed53.rangeOne case6MRow_527_bind)
            (Packed53.rangeOne case6MRow_528_bind))))))

theorem case6Row_ok_c12 (i : ℕ) (h1 : 506 ≤ i) (h2 : i < 529) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_12.getD (i - 506) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 517
    (Packed53.rangeSplit 511
      (Packed53.rangeSplit 508
        (Packed53.rangeSplit 507
          (Packed53.rangeOne case6Row_506_ok)
          (Packed53.rangeOne case6Row_507_ok))
        (Packed53.rangeSplit 509
          (Packed53.rangeOne case6Row_508_ok)
          (Packed53.rangeSplit 510
            (Packed53.rangeOne case6Row_509_ok)
            (Packed53.rangeOne case6Row_510_ok))))
      (Packed53.rangeSplit 514
        (Packed53.rangeSplit 512
          (Packed53.rangeOne case6Row_511_ok)
          (Packed53.rangeSplit 513
            (Packed53.rangeOne case6Row_512_ok)
            (Packed53.rangeOne case6Row_513_ok)))
        (Packed53.rangeSplit 515
          (Packed53.rangeOne case6Row_514_ok)
          (Packed53.rangeSplit 516
            (Packed53.rangeOne case6Row_515_ok)
            (Packed53.rangeOne case6Row_516_ok)))))
    (Packed53.rangeSplit 523
      (Packed53.rangeSplit 520
        (Packed53.rangeSplit 518
          (Packed53.rangeOne case6Row_517_ok)
          (Packed53.rangeSplit 519
            (Packed53.rangeOne case6Row_518_ok)
            (Packed53.rangeOne case6Row_519_ok)))
        (Packed53.rangeSplit 521
          (Packed53.rangeOne case6Row_520_ok)
          (Packed53.rangeSplit 522
            (Packed53.rangeOne case6Row_521_ok)
            (Packed53.rangeOne case6Row_522_ok))))
      (Packed53.rangeSplit 526
        (Packed53.rangeSplit 524
          (Packed53.rangeOne case6Row_523_ok)
          (Packed53.rangeSplit 525
            (Packed53.rangeOne case6Row_524_ok)
            (Packed53.rangeOne case6Row_525_ok)))
        (Packed53.rangeSplit 527
          (Packed53.rangeOne case6Row_526_ok)
          (Packed53.rangeSplit 528
            (Packed53.rangeOne case6Row_527_ok)
            (Packed53.rangeOne case6Row_528_ok))))))

end Conjectures.Erdos.P931
