module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_509 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_509_bind : case3MRow_509 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_509_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 509 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_509_ok : checkLimbsB 32 4294967296 1009 1649 509 0 (spComb 0 case3MRow_509 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_510 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_510_bind : case3MRow_510 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_510_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 510 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_510_ok : checkLimbsB 32 4294967296 1009 1649 510 0 (spComb 0 case3MRow_510 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_511 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_511_bind : case3MRow_511 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_511_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 511 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_511_ok : checkLimbsB 32 4294967296 1009 1649 511 0 (spComb 0 case3MRow_511 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_512 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_512_bind : case3MRow_512 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_512_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 512 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_512_ok : checkLimbsB 32 4294967296 1009 1649 512 0 (spComb 0 case3MRow_512 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_513 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_513_bind : case3MRow_513 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_513_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 513 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_513_ok : checkLimbsB 32 4294967296 1009 1649 513 0 (spComb 0 case3MRow_513 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_514 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_514_bind : case3MRow_514 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_514_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 514 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_514_ok : checkLimbsB 32 4294967296 1009 1649 514 0 (spComb 0 case3MRow_514 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_515 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_515_bind : case3MRow_515 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_515_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 515 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_515_ok : checkLimbsB 32 4294967296 1009 1649 515 0 (spComb 0 case3MRow_515 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_516 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_516_bind : case3MRow_516 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_516_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 516 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_516_ok : checkLimbsB 32 4294967296 1009 1649 516 0 (spComb 0 case3MRow_516 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_517 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_517_bind : case3MRow_517 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_517_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 517 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_517_ok : checkLimbsB 32 4294967296 1009 1649 517 0 (spComb 0 case3MRow_517 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_518 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_518_bind : case3MRow_518 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_518_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 518 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_518_ok : checkLimbsB 32 4294967296 1009 1649 518 0 (spComb 0 case3MRow_518 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_519 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_519_bind : case3MRow_519 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_519_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 519 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_519_ok : checkLimbsB 32 4294967296 1009 1649 519 0 (spComb 0 case3MRow_519 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_520 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_520_bind : case3MRow_520 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_520_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 520 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_520_ok : checkLimbsB 32 4294967296 1009 1649 520 0 (spComb 0 case3MRow_520 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_521 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_521_bind : case3MRow_521 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_521_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 521 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_521_ok : checkLimbsB 32 4294967296 1009 1649 521 0 (spComb 0 case3MRow_521 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_522 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_522_bind : case3MRow_522 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_522_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 522 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_522_ok : checkLimbsB 32 4294967296 1009 1649 522 0 (spComb 0 case3MRow_522 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_523 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_523_bind : case3MRow_523 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_523_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 523 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_523_ok : checkLimbsB 32 4294967296 1009 1649 523 0 (spComb 0 case3MRow_523 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_524 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_524_bind : case3MRow_524 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_524_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 524 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_524_ok : checkLimbsB 32 4294967296 1009 1649 524 0 (spComb 0 case3MRow_524 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_525 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_525_bind : case3MRow_525 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_525_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 525 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_525_ok : checkLimbsB 32 4294967296 1009 1649 525 0 (spComb 0 case3MRow_525 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_526 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_526_bind : case3MRow_526 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_526_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 526 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_526_ok : checkLimbsB 32 4294967296 1009 1649 526 0 (spComb 0 case3MRow_526 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_527 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_527_bind : case3MRow_527 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_527_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 527 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_527_ok : checkLimbsB 32 4294967296 1009 1649 527 0 (spComb 0 case3MRow_527 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_528 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_528_bind : case3MRow_528 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_528_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 528 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_528_ok : checkLimbsB 32 4294967296 1009 1649 528 0 (spComb 0 case3MRow_528 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_529 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_529_bind : case3MRow_529 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_529_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 529 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_529_ok : checkLimbsB 32 4294967296 1009 1649 529 0 (spComb 0 case3MRow_529 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_530 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_530_bind : case3MRow_530 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_530_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 530 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_530_ok : checkLimbsB 32 4294967296 1009 1649 530 0 (spComb 0 case3MRow_530 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_531 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_531_bind : case3MRow_531 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_531_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 531 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_531_ok : checkLimbsB 32 4294967296 1009 1649 531 0 (spComb 0 case3MRow_531 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_532 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_532_bind : case3MRow_532 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_532_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 532 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_532_ok : checkLimbsB 32 4294967296 1009 1649 532 0 (spComb 0 case3MRow_532 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_533 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_533_bind : case3MRow_533 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_533_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 533 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_533_ok : checkLimbsB 32 4294967296 1009 1649 533 0 (spComb 0 case3MRow_533 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_13 : List (List ℕ) := [
  case3MRow_509, case3MRow_510, case3MRow_511, case3MRow_512, case3MRow_513, case3MRow_514, case3MRow_515, case3MRow_516,
  case3MRow_517, case3MRow_518, case3MRow_519, case3MRow_520, case3MRow_521, case3MRow_522, case3MRow_523, case3MRow_524,
  case3MRow_525, case3MRow_526, case3MRow_527, case3MRow_528, case3MRow_529, case3MRow_530, case3MRow_531, case3MRow_532,
  case3MRow_533
]
theorem case3MRows_13_len : case3MRows_13.length = 25 := by simp only [case3MRows_13, List.length_cons, List.length_nil]

theorem case3NBound_c13 (i : ℕ) (h1 : 509 ≤ i) (h2 : i < 534) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 521
    (Packed53.rangeSplit 515
      (Packed53.rangeSplit 512
        (Packed53.rangeSplit 510
          (Packed53.rangeOne case3NBound_509_ok)
          (Packed53.rangeSplit 511
            (Packed53.rangeOne case3NBound_510_ok)
            (Packed53.rangeOne case3NBound_511_ok)))
        (Packed53.rangeSplit 513
          (Packed53.rangeOne case3NBound_512_ok)
          (Packed53.rangeSplit 514
            (Packed53.rangeOne case3NBound_513_ok)
            (Packed53.rangeOne case3NBound_514_ok))))
      (Packed53.rangeSplit 518
        (Packed53.rangeSplit 516
          (Packed53.rangeOne case3NBound_515_ok)
          (Packed53.rangeSplit 517
            (Packed53.rangeOne case3NBound_516_ok)
            (Packed53.rangeOne case3NBound_517_ok)))
        (Packed53.rangeSplit 519
          (Packed53.rangeOne case3NBound_518_ok)
          (Packed53.rangeSplit 520
            (Packed53.rangeOne case3NBound_519_ok)
            (Packed53.rangeOne case3NBound_520_ok)))))
    (Packed53.rangeSplit 527
      (Packed53.rangeSplit 524
        (Packed53.rangeSplit 522
          (Packed53.rangeOne case3NBound_521_ok)
          (Packed53.rangeSplit 523
            (Packed53.rangeOne case3NBound_522_ok)
            (Packed53.rangeOne case3NBound_523_ok)))
        (Packed53.rangeSplit 525
          (Packed53.rangeOne case3NBound_524_ok)
          (Packed53.rangeSplit 526
            (Packed53.rangeOne case3NBound_525_ok)
            (Packed53.rangeOne case3NBound_526_ok))))
      (Packed53.rangeSplit 530
        (Packed53.rangeSplit 528
          (Packed53.rangeOne case3NBound_527_ok)
          (Packed53.rangeSplit 529
            (Packed53.rangeOne case3NBound_528_ok)
            (Packed53.rangeOne case3NBound_529_ok)))
        (Packed53.rangeSplit 532
          (Packed53.rangeSplit 531
            (Packed53.rangeOne case3NBound_530_ok)
            (Packed53.rangeOne case3NBound_531_ok))
          (Packed53.rangeSplit 533
            (Packed53.rangeOne case3NBound_532_ok)
            (Packed53.rangeOne case3NBound_533_ok))))))

theorem case3MRow_bind_c13 (i : ℕ) (h1 : 509 ≤ i) (h2 : i < 534) :
    case3MRows_13.getD (i - 509) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 521
    (Packed53.rangeSplit 515
      (Packed53.rangeSplit 512
        (Packed53.rangeSplit 510
          (Packed53.rangeOne case3MRow_509_bind)
          (Packed53.rangeSplit 511
            (Packed53.rangeOne case3MRow_510_bind)
            (Packed53.rangeOne case3MRow_511_bind)))
        (Packed53.rangeSplit 513
          (Packed53.rangeOne case3MRow_512_bind)
          (Packed53.rangeSplit 514
            (Packed53.rangeOne case3MRow_513_bind)
            (Packed53.rangeOne case3MRow_514_bind))))
      (Packed53.rangeSplit 518
        (Packed53.rangeSplit 516
          (Packed53.rangeOne case3MRow_515_bind)
          (Packed53.rangeSplit 517
            (Packed53.rangeOne case3MRow_516_bind)
            (Packed53.rangeOne case3MRow_517_bind)))
        (Packed53.rangeSplit 519
          (Packed53.rangeOne case3MRow_518_bind)
          (Packed53.rangeSplit 520
            (Packed53.rangeOne case3MRow_519_bind)
            (Packed53.rangeOne case3MRow_520_bind)))))
    (Packed53.rangeSplit 527
      (Packed53.rangeSplit 524
        (Packed53.rangeSplit 522
          (Packed53.rangeOne case3MRow_521_bind)
          (Packed53.rangeSplit 523
            (Packed53.rangeOne case3MRow_522_bind)
            (Packed53.rangeOne case3MRow_523_bind)))
        (Packed53.rangeSplit 525
          (Packed53.rangeOne case3MRow_524_bind)
          (Packed53.rangeSplit 526
            (Packed53.rangeOne case3MRow_525_bind)
            (Packed53.rangeOne case3MRow_526_bind))))
      (Packed53.rangeSplit 530
        (Packed53.rangeSplit 528
          (Packed53.rangeOne case3MRow_527_bind)
          (Packed53.rangeSplit 529
            (Packed53.rangeOne case3MRow_528_bind)
            (Packed53.rangeOne case3MRow_529_bind)))
        (Packed53.rangeSplit 532
          (Packed53.rangeSplit 531
            (Packed53.rangeOne case3MRow_530_bind)
            (Packed53.rangeOne case3MRow_531_bind))
          (Packed53.rangeSplit 533
            (Packed53.rangeOne case3MRow_532_bind)
            (Packed53.rangeOne case3MRow_533_bind))))))

theorem case3Row_ok_c13 (i : ℕ) (h1 : 509 ≤ i) (h2 : i < 534) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_13.getD (i - 509) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 521
    (Packed53.rangeSplit 515
      (Packed53.rangeSplit 512
        (Packed53.rangeSplit 510
          (Packed53.rangeOne case3Row_509_ok)
          (Packed53.rangeSplit 511
            (Packed53.rangeOne case3Row_510_ok)
            (Packed53.rangeOne case3Row_511_ok)))
        (Packed53.rangeSplit 513
          (Packed53.rangeOne case3Row_512_ok)
          (Packed53.rangeSplit 514
            (Packed53.rangeOne case3Row_513_ok)
            (Packed53.rangeOne case3Row_514_ok))))
      (Packed53.rangeSplit 518
        (Packed53.rangeSplit 516
          (Packed53.rangeOne case3Row_515_ok)
          (Packed53.rangeSplit 517
            (Packed53.rangeOne case3Row_516_ok)
            (Packed53.rangeOne case3Row_517_ok)))
        (Packed53.rangeSplit 519
          (Packed53.rangeOne case3Row_518_ok)
          (Packed53.rangeSplit 520
            (Packed53.rangeOne case3Row_519_ok)
            (Packed53.rangeOne case3Row_520_ok)))))
    (Packed53.rangeSplit 527
      (Packed53.rangeSplit 524
        (Packed53.rangeSplit 522
          (Packed53.rangeOne case3Row_521_ok)
          (Packed53.rangeSplit 523
            (Packed53.rangeOne case3Row_522_ok)
            (Packed53.rangeOne case3Row_523_ok)))
        (Packed53.rangeSplit 525
          (Packed53.rangeOne case3Row_524_ok)
          (Packed53.rangeSplit 526
            (Packed53.rangeOne case3Row_525_ok)
            (Packed53.rangeOne case3Row_526_ok))))
      (Packed53.rangeSplit 530
        (Packed53.rangeSplit 528
          (Packed53.rangeOne case3Row_527_ok)
          (Packed53.rangeSplit 529
            (Packed53.rangeOne case3Row_528_ok)
            (Packed53.rangeOne case3Row_529_ok)))
        (Packed53.rangeSplit 532
          (Packed53.rangeSplit 531
            (Packed53.rangeOne case3Row_530_ok)
            (Packed53.rangeOne case3Row_531_ok))
          (Packed53.rangeSplit 533
            (Packed53.rangeOne case3Row_532_ok)
            (Packed53.rangeOne case3Row_533_ok))))))

end Conjectures.Erdos.P931
