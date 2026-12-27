module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_534 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_534_bind : case3MRow_534 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_534_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 534 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_534_ok : checkLimbsB 32 4294967296 1009 1649 534 0 (spComb 0 case3MRow_534 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_535 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_535_bind : case3MRow_535 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_535_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 535 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_535_ok : checkLimbsB 32 4294967296 1009 1649 535 0 (spComb 0 case3MRow_535 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_536 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_536_bind : case3MRow_536 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_536_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 536 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_536_ok : checkLimbsB 32 4294967296 1009 1649 536 0 (spComb 0 case3MRow_536 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_537 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_537_bind : case3MRow_537 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_537_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 537 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_537_ok : checkLimbsB 32 4294967296 1009 1649 537 0 (spComb 0 case3MRow_537 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_538 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_538_bind : case3MRow_538 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_538_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 538 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_538_ok : checkLimbsB 32 4294967296 1009 1649 538 0 (spComb 0 case3MRow_538 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_539 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_539_bind : case3MRow_539 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_539_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 539 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_539_ok : checkLimbsB 32 4294967296 1009 1649 539 0 (spComb 0 case3MRow_539 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_540 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_540_bind : case3MRow_540 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_540_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 540 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_540_ok : checkLimbsB 32 4294967296 1009 1649 540 0 (spComb 0 case3MRow_540 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_541 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_541_bind : case3MRow_541 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_541_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 541 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_541_ok : checkLimbsB 32 4294967296 1009 1649 541 0 (spComb 0 case3MRow_541 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_542 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_542_bind : case3MRow_542 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_542_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 542 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_542_ok : checkLimbsB 32 4294967296 1009 1649 542 0 (spComb 0 case3MRow_542 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_543 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_543_bind : case3MRow_543 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_543_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 543 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_543_ok : checkLimbsB 32 4294967296 1009 1649 543 0 (spComb 0 case3MRow_543 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_544 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_544_bind : case3MRow_544 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_544_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 544 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_544_ok : checkLimbsB 32 4294967296 1009 1649 544 0 (spComb 0 case3MRow_544 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_545 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_545_bind : case3MRow_545 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_545_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 545 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_545_ok : checkLimbsB 32 4294967296 1009 1649 545 0 (spComb 0 case3MRow_545 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_546 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_546_bind : case3MRow_546 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_546_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 546 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_546_ok : checkLimbsB 32 4294967296 1009 1649 546 0 (spComb 0 case3MRow_546 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_547 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_547_bind : case3MRow_547 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_547_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 547 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_547_ok : checkLimbsB 32 4294967296 1009 1649 547 0 (spComb 0 case3MRow_547 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_548 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_548_bind : case3MRow_548 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_548_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 548 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_548_ok : checkLimbsB 32 4294967296 1009 1649 548 0 (spComb 0 case3MRow_548 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_549 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_549_bind : case3MRow_549 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_549_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 549 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_549_ok : checkLimbsB 32 4294967296 1009 1649 549 0 (spComb 0 case3MRow_549 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_550 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_550_bind : case3MRow_550 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_550_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 550 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_550_ok : checkLimbsB 32 4294967296 1009 1649 550 0 (spComb 0 case3MRow_550 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_551 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 551 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_551_bind : case3MRow_551 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 551 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_551_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 551 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_551_ok : checkLimbsB 32 4294967296 1009 1649 551 0 (spComb 0 case3MRow_551 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_552 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 552 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_552_bind : case3MRow_552 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 552 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_552_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 552 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_552_ok : checkLimbsB 32 4294967296 1009 1649 552 0 (spComb 0 case3MRow_552 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_553 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 553 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_553_bind : case3MRow_553 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 553 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_553_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 553 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_553_ok : checkLimbsB 32 4294967296 1009 1649 553 0 (spComb 0 case3MRow_553 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_14 : List (List ℕ) := [
  case3MRow_534, case3MRow_535, case3MRow_536, case3MRow_537, case3MRow_538, case3MRow_539, case3MRow_540, case3MRow_541,
  case3MRow_542, case3MRow_543, case3MRow_544, case3MRow_545, case3MRow_546, case3MRow_547, case3MRow_548, case3MRow_549,
  case3MRow_550, case3MRow_551, case3MRow_552, case3MRow_553
]
theorem case3MRows_14_len : case3MRows_14.length = 20 := by simp only [case3MRows_14, List.length_cons, List.length_nil]

theorem case3NBound_c14 (i : ℕ) (h1 : 534 ≤ i) (h2 : i < 554) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 544
    (Packed53.rangeSplit 539
      (Packed53.rangeSplit 536
        (Packed53.rangeSplit 535
          (Packed53.rangeOne case3NBound_534_ok)
          (Packed53.rangeOne case3NBound_535_ok))
        (Packed53.rangeSplit 537
          (Packed53.rangeOne case3NBound_536_ok)
          (Packed53.rangeSplit 538
            (Packed53.rangeOne case3NBound_537_ok)
            (Packed53.rangeOne case3NBound_538_ok))))
      (Packed53.rangeSplit 541
        (Packed53.rangeSplit 540
          (Packed53.rangeOne case3NBound_539_ok)
          (Packed53.rangeOne case3NBound_540_ok))
        (Packed53.rangeSplit 542
          (Packed53.rangeOne case3NBound_541_ok)
          (Packed53.rangeSplit 543
            (Packed53.rangeOne case3NBound_542_ok)
            (Packed53.rangeOne case3NBound_543_ok)))))
    (Packed53.rangeSplit 549
      (Packed53.rangeSplit 546
        (Packed53.rangeSplit 545
          (Packed53.rangeOne case3NBound_544_ok)
          (Packed53.rangeOne case3NBound_545_ok))
        (Packed53.rangeSplit 547
          (Packed53.rangeOne case3NBound_546_ok)
          (Packed53.rangeSplit 548
            (Packed53.rangeOne case3NBound_547_ok)
            (Packed53.rangeOne case3NBound_548_ok))))
      (Packed53.rangeSplit 551
        (Packed53.rangeSplit 550
          (Packed53.rangeOne case3NBound_549_ok)
          (Packed53.rangeOne case3NBound_550_ok))
        (Packed53.rangeSplit 552
          (Packed53.rangeOne case3NBound_551_ok)
          (Packed53.rangeSplit 553
            (Packed53.rangeOne case3NBound_552_ok)
            (Packed53.rangeOne case3NBound_553_ok))))))

theorem case3MRow_bind_c14 (i : ℕ) (h1 : 534 ≤ i) (h2 : i < 554) :
    case3MRows_14.getD (i - 534) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 544
    (Packed53.rangeSplit 539
      (Packed53.rangeSplit 536
        (Packed53.rangeSplit 535
          (Packed53.rangeOne case3MRow_534_bind)
          (Packed53.rangeOne case3MRow_535_bind))
        (Packed53.rangeSplit 537
          (Packed53.rangeOne case3MRow_536_bind)
          (Packed53.rangeSplit 538
            (Packed53.rangeOne case3MRow_537_bind)
            (Packed53.rangeOne case3MRow_538_bind))))
      (Packed53.rangeSplit 541
        (Packed53.rangeSplit 540
          (Packed53.rangeOne case3MRow_539_bind)
          (Packed53.rangeOne case3MRow_540_bind))
        (Packed53.rangeSplit 542
          (Packed53.rangeOne case3MRow_541_bind)
          (Packed53.rangeSplit 543
            (Packed53.rangeOne case3MRow_542_bind)
            (Packed53.rangeOne case3MRow_543_bind)))))
    (Packed53.rangeSplit 549
      (Packed53.rangeSplit 546
        (Packed53.rangeSplit 545
          (Packed53.rangeOne case3MRow_544_bind)
          (Packed53.rangeOne case3MRow_545_bind))
        (Packed53.rangeSplit 547
          (Packed53.rangeOne case3MRow_546_bind)
          (Packed53.rangeSplit 548
            (Packed53.rangeOne case3MRow_547_bind)
            (Packed53.rangeOne case3MRow_548_bind))))
      (Packed53.rangeSplit 551
        (Packed53.rangeSplit 550
          (Packed53.rangeOne case3MRow_549_bind)
          (Packed53.rangeOne case3MRow_550_bind))
        (Packed53.rangeSplit 552
          (Packed53.rangeOne case3MRow_551_bind)
          (Packed53.rangeSplit 553
            (Packed53.rangeOne case3MRow_552_bind)
            (Packed53.rangeOne case3MRow_553_bind))))))

theorem case3Row_ok_c14 (i : ℕ) (h1 : 534 ≤ i) (h2 : i < 554) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_14.getD (i - 534) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 544
    (Packed53.rangeSplit 539
      (Packed53.rangeSplit 536
        (Packed53.rangeSplit 535
          (Packed53.rangeOne case3Row_534_ok)
          (Packed53.rangeOne case3Row_535_ok))
        (Packed53.rangeSplit 537
          (Packed53.rangeOne case3Row_536_ok)
          (Packed53.rangeSplit 538
            (Packed53.rangeOne case3Row_537_ok)
            (Packed53.rangeOne case3Row_538_ok))))
      (Packed53.rangeSplit 541
        (Packed53.rangeSplit 540
          (Packed53.rangeOne case3Row_539_ok)
          (Packed53.rangeOne case3Row_540_ok))
        (Packed53.rangeSplit 542
          (Packed53.rangeOne case3Row_541_ok)
          (Packed53.rangeSplit 543
            (Packed53.rangeOne case3Row_542_ok)
            (Packed53.rangeOne case3Row_543_ok)))))
    (Packed53.rangeSplit 549
      (Packed53.rangeSplit 546
        (Packed53.rangeSplit 545
          (Packed53.rangeOne case3Row_544_ok)
          (Packed53.rangeOne case3Row_545_ok))
        (Packed53.rangeSplit 547
          (Packed53.rangeOne case3Row_546_ok)
          (Packed53.rangeSplit 548
            (Packed53.rangeOne case3Row_547_ok)
            (Packed53.rangeOne case3Row_548_ok))))
      (Packed53.rangeSplit 551
        (Packed53.rangeSplit 550
          (Packed53.rangeOne case3Row_549_ok)
          (Packed53.rangeOne case3Row_550_ok))
        (Packed53.rangeSplit 552
          (Packed53.rangeOne case3Row_551_ok)
          (Packed53.rangeSplit 553
            (Packed53.rangeOne case3Row_552_ok)
            (Packed53.rangeOne case3Row_553_ok))))))

end Conjectures.Erdos.P931
