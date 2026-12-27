module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_529 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_529_bind : case6MRow_529 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_529_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 529 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_529_ok : checkLimbsB 32 4294967296 1009 1601 529 0 (spComb 0 case6MRow_529 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_530 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_530_bind : case6MRow_530 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_530_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 530 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_530_ok : checkLimbsB 32 4294967296 1009 1601 530 0 (spComb 0 case6MRow_530 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_531 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_531_bind : case6MRow_531 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_531_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 531 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_531_ok : checkLimbsB 32 4294967296 1009 1601 531 0 (spComb 0 case6MRow_531 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_532 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_532_bind : case6MRow_532 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_532_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 532 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_532_ok : checkLimbsB 32 4294967296 1009 1601 532 0 (spComb 0 case6MRow_532 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_533 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_533_bind : case6MRow_533 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_533_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 533 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_533_ok : checkLimbsB 32 4294967296 1009 1601 533 0 (spComb 0 case6MRow_533 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_534 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_534_bind : case6MRow_534 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_534_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 534 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_534_ok : checkLimbsB 32 4294967296 1009 1601 534 0 (spComb 0 case6MRow_534 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_535 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_535_bind : case6MRow_535 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_535_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 535 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_535_ok : checkLimbsB 32 4294967296 1009 1601 535 0 (spComb 0 case6MRow_535 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_536 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_536_bind : case6MRow_536 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_536_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 536 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_536_ok : checkLimbsB 32 4294967296 1009 1601 536 0 (spComb 0 case6MRow_536 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_537 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_537_bind : case6MRow_537 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_537_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 537 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_537_ok : checkLimbsB 32 4294967296 1009 1601 537 0 (spComb 0 case6MRow_537 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_538 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_538_bind : case6MRow_538 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_538_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 538 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_538_ok : checkLimbsB 32 4294967296 1009 1601 538 0 (spComb 0 case6MRow_538 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_539 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_539_bind : case6MRow_539 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_539_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 539 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_539_ok : checkLimbsB 32 4294967296 1009 1601 539 0 (spComb 0 case6MRow_539 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_540 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_540_bind : case6MRow_540 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_540_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 540 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_540_ok : checkLimbsB 32 4294967296 1009 1601 540 0 (spComb 0 case6MRow_540 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_541 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_541_bind : case6MRow_541 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_541_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 541 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_541_ok : checkLimbsB 32 4294967296 1009 1601 541 0 (spComb 0 case6MRow_541 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_542 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_542_bind : case6MRow_542 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_542_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 542 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_542_ok : checkLimbsB 32 4294967296 1009 1601 542 0 (spComb 0 case6MRow_542 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_543 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_543_bind : case6MRow_543 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_543_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 543 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_543_ok : checkLimbsB 32 4294967296 1009 1601 543 0 (spComb 0 case6MRow_543 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_544 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_544_bind : case6MRow_544 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_544_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 544 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_544_ok : checkLimbsB 32 4294967296 1009 1601 544 0 (spComb 0 case6MRow_544 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_545 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_545_bind : case6MRow_545 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_545_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 545 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_545_ok : checkLimbsB 32 4294967296 1009 1601 545 0 (spComb 0 case6MRow_545 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_546 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_546_bind : case6MRow_546 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_546_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 546 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_546_ok : checkLimbsB 32 4294967296 1009 1601 546 0 (spComb 0 case6MRow_546 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_547 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_547_bind : case6MRow_547 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_547_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 547 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_547_ok : checkLimbsB 32 4294967296 1009 1601 547 0 (spComb 0 case6MRow_547 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_548 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_548_bind : case6MRow_548 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_548_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 548 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_548_ok : checkLimbsB 32 4294967296 1009 1601 548 0 (spComb 0 case6MRow_548 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_13 : List (List ℕ) := [
  case6MRow_529, case6MRow_530, case6MRow_531, case6MRow_532, case6MRow_533, case6MRow_534, case6MRow_535, case6MRow_536,
  case6MRow_537, case6MRow_538, case6MRow_539, case6MRow_540, case6MRow_541, case6MRow_542, case6MRow_543, case6MRow_544,
  case6MRow_545, case6MRow_546, case6MRow_547, case6MRow_548
]
theorem case6MRows_13_len : case6MRows_13.length = 20 := by simp only [case6MRows_13, List.length_cons, List.length_nil]

theorem case6NBound_c13 (i : ℕ) (h1 : 529 ≤ i) (h2 : i < 549) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 539
    (Packed53.rangeSplit 534
      (Packed53.rangeSplit 531
        (Packed53.rangeSplit 530
          (Packed53.rangeOne case6NBound_529_ok)
          (Packed53.rangeOne case6NBound_530_ok))
        (Packed53.rangeSplit 532
          (Packed53.rangeOne case6NBound_531_ok)
          (Packed53.rangeSplit 533
            (Packed53.rangeOne case6NBound_532_ok)
            (Packed53.rangeOne case6NBound_533_ok))))
      (Packed53.rangeSplit 536
        (Packed53.rangeSplit 535
          (Packed53.rangeOne case6NBound_534_ok)
          (Packed53.rangeOne case6NBound_535_ok))
        (Packed53.rangeSplit 537
          (Packed53.rangeOne case6NBound_536_ok)
          (Packed53.rangeSplit 538
            (Packed53.rangeOne case6NBound_537_ok)
            (Packed53.rangeOne case6NBound_538_ok)))))
    (Packed53.rangeSplit 544
      (Packed53.rangeSplit 541
        (Packed53.rangeSplit 540
          (Packed53.rangeOne case6NBound_539_ok)
          (Packed53.rangeOne case6NBound_540_ok))
        (Packed53.rangeSplit 542
          (Packed53.rangeOne case6NBound_541_ok)
          (Packed53.rangeSplit 543
            (Packed53.rangeOne case6NBound_542_ok)
            (Packed53.rangeOne case6NBound_543_ok))))
      (Packed53.rangeSplit 546
        (Packed53.rangeSplit 545
          (Packed53.rangeOne case6NBound_544_ok)
          (Packed53.rangeOne case6NBound_545_ok))
        (Packed53.rangeSplit 547
          (Packed53.rangeOne case6NBound_546_ok)
          (Packed53.rangeSplit 548
            (Packed53.rangeOne case6NBound_547_ok)
            (Packed53.rangeOne case6NBound_548_ok))))))

theorem case6MRow_bind_c13 (i : ℕ) (h1 : 529 ≤ i) (h2 : i < 549) :
    case6MRows_13.getD (i - 529) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 539
    (Packed53.rangeSplit 534
      (Packed53.rangeSplit 531
        (Packed53.rangeSplit 530
          (Packed53.rangeOne case6MRow_529_bind)
          (Packed53.rangeOne case6MRow_530_bind))
        (Packed53.rangeSplit 532
          (Packed53.rangeOne case6MRow_531_bind)
          (Packed53.rangeSplit 533
            (Packed53.rangeOne case6MRow_532_bind)
            (Packed53.rangeOne case6MRow_533_bind))))
      (Packed53.rangeSplit 536
        (Packed53.rangeSplit 535
          (Packed53.rangeOne case6MRow_534_bind)
          (Packed53.rangeOne case6MRow_535_bind))
        (Packed53.rangeSplit 537
          (Packed53.rangeOne case6MRow_536_bind)
          (Packed53.rangeSplit 538
            (Packed53.rangeOne case6MRow_537_bind)
            (Packed53.rangeOne case6MRow_538_bind)))))
    (Packed53.rangeSplit 544
      (Packed53.rangeSplit 541
        (Packed53.rangeSplit 540
          (Packed53.rangeOne case6MRow_539_bind)
          (Packed53.rangeOne case6MRow_540_bind))
        (Packed53.rangeSplit 542
          (Packed53.rangeOne case6MRow_541_bind)
          (Packed53.rangeSplit 543
            (Packed53.rangeOne case6MRow_542_bind)
            (Packed53.rangeOne case6MRow_543_bind))))
      (Packed53.rangeSplit 546
        (Packed53.rangeSplit 545
          (Packed53.rangeOne case6MRow_544_bind)
          (Packed53.rangeOne case6MRow_545_bind))
        (Packed53.rangeSplit 547
          (Packed53.rangeOne case6MRow_546_bind)
          (Packed53.rangeSplit 548
            (Packed53.rangeOne case6MRow_547_bind)
            (Packed53.rangeOne case6MRow_548_bind))))))

theorem case6Row_ok_c13 (i : ℕ) (h1 : 529 ≤ i) (h2 : i < 549) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_13.getD (i - 529) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 539
    (Packed53.rangeSplit 534
      (Packed53.rangeSplit 531
        (Packed53.rangeSplit 530
          (Packed53.rangeOne case6Row_529_ok)
          (Packed53.rangeOne case6Row_530_ok))
        (Packed53.rangeSplit 532
          (Packed53.rangeOne case6Row_531_ok)
          (Packed53.rangeSplit 533
            (Packed53.rangeOne case6Row_532_ok)
            (Packed53.rangeOne case6Row_533_ok))))
      (Packed53.rangeSplit 536
        (Packed53.rangeSplit 535
          (Packed53.rangeOne case6Row_534_ok)
          (Packed53.rangeOne case6Row_535_ok))
        (Packed53.rangeSplit 537
          (Packed53.rangeOne case6Row_536_ok)
          (Packed53.rangeSplit 538
            (Packed53.rangeOne case6Row_537_ok)
            (Packed53.rangeOne case6Row_538_ok)))))
    (Packed53.rangeSplit 544
      (Packed53.rangeSplit 541
        (Packed53.rangeSplit 540
          (Packed53.rangeOne case6Row_539_ok)
          (Packed53.rangeOne case6Row_540_ok))
        (Packed53.rangeSplit 542
          (Packed53.rangeOne case6Row_541_ok)
          (Packed53.rangeSplit 543
            (Packed53.rangeOne case6Row_542_ok)
            (Packed53.rangeOne case6Row_543_ok))))
      (Packed53.rangeSplit 546
        (Packed53.rangeSplit 545
          (Packed53.rangeOne case6Row_544_ok)
          (Packed53.rangeOne case6Row_545_ok))
        (Packed53.rangeSplit 547
          (Packed53.rangeOne case6Row_546_ok)
          (Packed53.rangeSplit 548
            (Packed53.rangeOne case6Row_547_ok)
            (Packed53.rangeOne case6Row_548_ok))))))

end Conjectures.Erdos.P931
