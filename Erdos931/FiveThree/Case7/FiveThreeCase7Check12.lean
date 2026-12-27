module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_505 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_505_bind : case7MRow_505 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_505_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 505 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_505_ok : checkLimbsB 32 4294967296 1009 1601 505 0 (spComb 0 case7MRow_505 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_506 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_506_bind : case7MRow_506 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_506_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 506 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_506_ok : checkLimbsB 32 4294967296 1009 1601 506 0 (spComb 0 case7MRow_506 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_507 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_507_bind : case7MRow_507 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_507_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 507 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_507_ok : checkLimbsB 32 4294967296 1009 1601 507 0 (spComb 0 case7MRow_507 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_508 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_508_bind : case7MRow_508 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_508_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 508 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_508_ok : checkLimbsB 32 4294967296 1009 1601 508 0 (spComb 0 case7MRow_508 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_509 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_509_bind : case7MRow_509 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_509_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 509 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_509_ok : checkLimbsB 32 4294967296 1009 1601 509 0 (spComb 0 case7MRow_509 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_510 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_510_bind : case7MRow_510 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_510_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 510 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_510_ok : checkLimbsB 32 4294967296 1009 1601 510 0 (spComb 0 case7MRow_510 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_511 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_511_bind : case7MRow_511 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_511_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 511 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_511_ok : checkLimbsB 32 4294967296 1009 1601 511 0 (spComb 0 case7MRow_511 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_512 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_512_bind : case7MRow_512 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_512_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 512 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_512_ok : checkLimbsB 32 4294967296 1009 1601 512 0 (spComb 0 case7MRow_512 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_513 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_513_bind : case7MRow_513 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_513_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 513 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_513_ok : checkLimbsB 32 4294967296 1009 1601 513 0 (spComb 0 case7MRow_513 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_514 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_514_bind : case7MRow_514 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_514_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 514 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_514_ok : checkLimbsB 32 4294967296 1009 1601 514 0 (spComb 0 case7MRow_514 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_515 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_515_bind : case7MRow_515 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_515_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 515 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_515_ok : checkLimbsB 32 4294967296 1009 1601 515 0 (spComb 0 case7MRow_515 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_516 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_516_bind : case7MRow_516 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_516_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 516 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_516_ok : checkLimbsB 32 4294967296 1009 1601 516 0 (spComb 0 case7MRow_516 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_517 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_517_bind : case7MRow_517 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_517_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 517 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_517_ok : checkLimbsB 32 4294967296 1009 1601 517 0 (spComb 0 case7MRow_517 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_518 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_518_bind : case7MRow_518 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_518_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 518 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_518_ok : checkLimbsB 32 4294967296 1009 1601 518 0 (spComb 0 case7MRow_518 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_519 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_519_bind : case7MRow_519 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_519_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 519 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_519_ok : checkLimbsB 32 4294967296 1009 1601 519 0 (spComb 0 case7MRow_519 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_520 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_520_bind : case7MRow_520 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_520_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 520 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_520_ok : checkLimbsB 32 4294967296 1009 1601 520 0 (spComb 0 case7MRow_520 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_521 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_521_bind : case7MRow_521 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_521_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 521 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_521_ok : checkLimbsB 32 4294967296 1009 1601 521 0 (spComb 0 case7MRow_521 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_522 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_522_bind : case7MRow_522 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_522_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 522 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_522_ok : checkLimbsB 32 4294967296 1009 1601 522 0 (spComb 0 case7MRow_522 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_523 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_523_bind : case7MRow_523 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_523_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 523 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_523_ok : checkLimbsB 32 4294967296 1009 1601 523 0 (spComb 0 case7MRow_523 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_524 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_524_bind : case7MRow_524 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_524_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 524 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_524_ok : checkLimbsB 32 4294967296 1009 1601 524 0 (spComb 0 case7MRow_524 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_525 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_525_bind : case7MRow_525 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_525_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 525 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_525_ok : checkLimbsB 32 4294967296 1009 1601 525 0 (spComb 0 case7MRow_525 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_526 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_526_bind : case7MRow_526 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_526_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 526 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_526_ok : checkLimbsB 32 4294967296 1009 1601 526 0 (spComb 0 case7MRow_526 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_12 : List (List ℕ) := [
  case7MRow_505, case7MRow_506, case7MRow_507, case7MRow_508, case7MRow_509, case7MRow_510, case7MRow_511, case7MRow_512,
  case7MRow_513, case7MRow_514, case7MRow_515, case7MRow_516, case7MRow_517, case7MRow_518, case7MRow_519, case7MRow_520,
  case7MRow_521, case7MRow_522, case7MRow_523, case7MRow_524, case7MRow_525, case7MRow_526
]
theorem case7MRows_12_len : case7MRows_12.length = 22 := by simp only [case7MRows_12, List.length_cons, List.length_nil]

theorem case7NBound_c12 (i : ℕ) (h1 : 505 ≤ i) (h2 : i < 527) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 516
    (Packed53.rangeSplit 510
      (Packed53.rangeSplit 507
        (Packed53.rangeSplit 506
          (Packed53.rangeOne case7NBound_505_ok)
          (Packed53.rangeOne case7NBound_506_ok))
        (Packed53.rangeSplit 508
          (Packed53.rangeOne case7NBound_507_ok)
          (Packed53.rangeSplit 509
            (Packed53.rangeOne case7NBound_508_ok)
            (Packed53.rangeOne case7NBound_509_ok))))
      (Packed53.rangeSplit 513
        (Packed53.rangeSplit 511
          (Packed53.rangeOne case7NBound_510_ok)
          (Packed53.rangeSplit 512
            (Packed53.rangeOne case7NBound_511_ok)
            (Packed53.rangeOne case7NBound_512_ok)))
        (Packed53.rangeSplit 514
          (Packed53.rangeOne case7NBound_513_ok)
          (Packed53.rangeSplit 515
            (Packed53.rangeOne case7NBound_514_ok)
            (Packed53.rangeOne case7NBound_515_ok)))))
    (Packed53.rangeSplit 521
      (Packed53.rangeSplit 518
        (Packed53.rangeSplit 517
          (Packed53.rangeOne case7NBound_516_ok)
          (Packed53.rangeOne case7NBound_517_ok))
        (Packed53.rangeSplit 519
          (Packed53.rangeOne case7NBound_518_ok)
          (Packed53.rangeSplit 520
            (Packed53.rangeOne case7NBound_519_ok)
            (Packed53.rangeOne case7NBound_520_ok))))
      (Packed53.rangeSplit 524
        (Packed53.rangeSplit 522
          (Packed53.rangeOne case7NBound_521_ok)
          (Packed53.rangeSplit 523
            (Packed53.rangeOne case7NBound_522_ok)
            (Packed53.rangeOne case7NBound_523_ok)))
        (Packed53.rangeSplit 525
          (Packed53.rangeOne case7NBound_524_ok)
          (Packed53.rangeSplit 526
            (Packed53.rangeOne case7NBound_525_ok)
            (Packed53.rangeOne case7NBound_526_ok))))))

theorem case7MRow_bind_c12 (i : ℕ) (h1 : 505 ≤ i) (h2 : i < 527) :
    case7MRows_12.getD (i - 505) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 516
    (Packed53.rangeSplit 510
      (Packed53.rangeSplit 507
        (Packed53.rangeSplit 506
          (Packed53.rangeOne case7MRow_505_bind)
          (Packed53.rangeOne case7MRow_506_bind))
        (Packed53.rangeSplit 508
          (Packed53.rangeOne case7MRow_507_bind)
          (Packed53.rangeSplit 509
            (Packed53.rangeOne case7MRow_508_bind)
            (Packed53.rangeOne case7MRow_509_bind))))
      (Packed53.rangeSplit 513
        (Packed53.rangeSplit 511
          (Packed53.rangeOne case7MRow_510_bind)
          (Packed53.rangeSplit 512
            (Packed53.rangeOne case7MRow_511_bind)
            (Packed53.rangeOne case7MRow_512_bind)))
        (Packed53.rangeSplit 514
          (Packed53.rangeOne case7MRow_513_bind)
          (Packed53.rangeSplit 515
            (Packed53.rangeOne case7MRow_514_bind)
            (Packed53.rangeOne case7MRow_515_bind)))))
    (Packed53.rangeSplit 521
      (Packed53.rangeSplit 518
        (Packed53.rangeSplit 517
          (Packed53.rangeOne case7MRow_516_bind)
          (Packed53.rangeOne case7MRow_517_bind))
        (Packed53.rangeSplit 519
          (Packed53.rangeOne case7MRow_518_bind)
          (Packed53.rangeSplit 520
            (Packed53.rangeOne case7MRow_519_bind)
            (Packed53.rangeOne case7MRow_520_bind))))
      (Packed53.rangeSplit 524
        (Packed53.rangeSplit 522
          (Packed53.rangeOne case7MRow_521_bind)
          (Packed53.rangeSplit 523
            (Packed53.rangeOne case7MRow_522_bind)
            (Packed53.rangeOne case7MRow_523_bind)))
        (Packed53.rangeSplit 525
          (Packed53.rangeOne case7MRow_524_bind)
          (Packed53.rangeSplit 526
            (Packed53.rangeOne case7MRow_525_bind)
            (Packed53.rangeOne case7MRow_526_bind))))))

theorem case7Row_ok_c12 (i : ℕ) (h1 : 505 ≤ i) (h2 : i < 527) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_12.getD (i - 505) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 516
    (Packed53.rangeSplit 510
      (Packed53.rangeSplit 507
        (Packed53.rangeSplit 506
          (Packed53.rangeOne case7Row_505_ok)
          (Packed53.rangeOne case7Row_506_ok))
        (Packed53.rangeSplit 508
          (Packed53.rangeOne case7Row_507_ok)
          (Packed53.rangeSplit 509
            (Packed53.rangeOne case7Row_508_ok)
            (Packed53.rangeOne case7Row_509_ok))))
      (Packed53.rangeSplit 513
        (Packed53.rangeSplit 511
          (Packed53.rangeOne case7Row_510_ok)
          (Packed53.rangeSplit 512
            (Packed53.rangeOne case7Row_511_ok)
            (Packed53.rangeOne case7Row_512_ok)))
        (Packed53.rangeSplit 514
          (Packed53.rangeOne case7Row_513_ok)
          (Packed53.rangeSplit 515
            (Packed53.rangeOne case7Row_514_ok)
            (Packed53.rangeOne case7Row_515_ok)))))
    (Packed53.rangeSplit 521
      (Packed53.rangeSplit 518
        (Packed53.rangeSplit 517
          (Packed53.rangeOne case7Row_516_ok)
          (Packed53.rangeOne case7Row_517_ok))
        (Packed53.rangeSplit 519
          (Packed53.rangeOne case7Row_518_ok)
          (Packed53.rangeSplit 520
            (Packed53.rangeOne case7Row_519_ok)
            (Packed53.rangeOne case7Row_520_ok))))
      (Packed53.rangeSplit 524
        (Packed53.rangeSplit 522
          (Packed53.rangeOne case7Row_521_ok)
          (Packed53.rangeSplit 523
            (Packed53.rangeOne case7Row_522_ok)
            (Packed53.rangeOne case7Row_523_ok)))
        (Packed53.rangeSplit 525
          (Packed53.rangeOne case7Row_524_ok)
          (Packed53.rangeSplit 526
            (Packed53.rangeOne case7Row_525_ok)
            (Packed53.rangeOne case7Row_526_ok))))))

end Conjectures.Erdos.P931
