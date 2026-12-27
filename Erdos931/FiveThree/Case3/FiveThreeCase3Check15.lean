module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_554 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 554 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_554_bind : case3MRow_554 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 554 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_554_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 554 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_554_ok : checkLimbsB 32 4294967296 1009 1649 554 0 (spComb 0 case3MRow_554 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_555 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 555 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_555_bind : case3MRow_555 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 555 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_555_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 555 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_555_ok : checkLimbsB 32 4294967296 1009 1649 555 0 (spComb 0 case3MRow_555 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_556 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 556 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_556_bind : case3MRow_556 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 556 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_556_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 556 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_556_ok : checkLimbsB 32 4294967296 1009 1649 556 0 (spComb 0 case3MRow_556 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_557 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 557 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_557_bind : case3MRow_557 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 557 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_557_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 557 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_557_ok : checkLimbsB 32 4294967296 1009 1649 557 0 (spComb 0 case3MRow_557 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_558 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 558 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_558_bind : case3MRow_558 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 558 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_558_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 558 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_558_ok : checkLimbsB 32 4294967296 1009 1649 558 0 (spComb 0 case3MRow_558 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_559 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 559 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_559_bind : case3MRow_559 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 559 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_559_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 559 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_559_ok : checkLimbsB 32 4294967296 1009 1649 559 0 (spComb 0 case3MRow_559 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_560 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 560 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_560_bind : case3MRow_560 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 560 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_560_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 560 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_560_ok : checkLimbsB 32 4294967296 1009 1649 560 0 (spComb 0 case3MRow_560 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_561 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 561 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_561_bind : case3MRow_561 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 561 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_561_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 561 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_561_ok : checkLimbsB 32 4294967296 1009 1649 561 0 (spComb 0 case3MRow_561 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_562 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 562 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_562_bind : case3MRow_562 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 562 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_562_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 562 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_562_ok : checkLimbsB 32 4294967296 1009 1649 562 0 (spComb 0 case3MRow_562 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_563 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 563 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_563_bind : case3MRow_563 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 563 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_563_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 563 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_563_ok : checkLimbsB 32 4294967296 1009 1649 563 0 (spComb 0 case3MRow_563 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_564 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 564 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_564_bind : case3MRow_564 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 564 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_564_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 564 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_564_ok : checkLimbsB 32 4294967296 1009 1649 564 0 (spComb 0 case3MRow_564 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_565 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 565 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_565_bind : case3MRow_565 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 565 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_565_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 565 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_565_ok : checkLimbsB 32 4294967296 1009 1649 565 0 (spComb 0 case3MRow_565 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_566 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 566 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_566_bind : case3MRow_566 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 566 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_566_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 566 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_566_ok : checkLimbsB 32 4294967296 1009 1649 566 0 (spComb 0 case3MRow_566 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_567 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 567 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_567_bind : case3MRow_567 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 567 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_567_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 567 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_567_ok : checkLimbsB 32 4294967296 1009 1649 567 0 (spComb 0 case3MRow_567 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_568 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 568 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_568_bind : case3MRow_568 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 568 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_568_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 568 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_568_ok : checkLimbsB 32 4294967296 1009 1649 568 0 (spComb 0 case3MRow_568 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_569 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 569 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_569_bind : case3MRow_569 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 569 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_569_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 569 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_569_ok : checkLimbsB 32 4294967296 1009 1649 569 0 (spComb 0 case3MRow_569 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_570 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 570 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_570_bind : case3MRow_570 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 570 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_570_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 570 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_570_ok : checkLimbsB 32 4294967296 1009 1649 570 0 (spComb 0 case3MRow_570 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_571 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 571 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_571_bind : case3MRow_571 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 571 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_571_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 571 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_571_ok : checkLimbsB 32 4294967296 1009 1649 571 0 (spComb 0 case3MRow_571 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_572 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_572_bind : case3MRow_572 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_572_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 572 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_572_ok : checkLimbsB 32 4294967296 1009 1649 572 0 (spComb 0 case3MRow_572 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_573 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_573_bind : case3MRow_573 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_573_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 573 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_573_ok : checkLimbsB 32 4294967296 1009 1649 573 0 (spComb 0 case3MRow_573 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_15 : List (List ℕ) := [
  case3MRow_554, case3MRow_555, case3MRow_556, case3MRow_557, case3MRow_558, case3MRow_559, case3MRow_560, case3MRow_561,
  case3MRow_562, case3MRow_563, case3MRow_564, case3MRow_565, case3MRow_566, case3MRow_567, case3MRow_568, case3MRow_569,
  case3MRow_570, case3MRow_571, case3MRow_572, case3MRow_573
]
theorem case3MRows_15_len : case3MRows_15.length = 20 := by simp only [case3MRows_15, List.length_cons, List.length_nil]

theorem case3NBound_c15 (i : ℕ) (h1 : 554 ≤ i) (h2 : i < 574) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 564
    (Packed53.rangeSplit 559
      (Packed53.rangeSplit 556
        (Packed53.rangeSplit 555
          (Packed53.rangeOne case3NBound_554_ok)
          (Packed53.rangeOne case3NBound_555_ok))
        (Packed53.rangeSplit 557
          (Packed53.rangeOne case3NBound_556_ok)
          (Packed53.rangeSplit 558
            (Packed53.rangeOne case3NBound_557_ok)
            (Packed53.rangeOne case3NBound_558_ok))))
      (Packed53.rangeSplit 561
        (Packed53.rangeSplit 560
          (Packed53.rangeOne case3NBound_559_ok)
          (Packed53.rangeOne case3NBound_560_ok))
        (Packed53.rangeSplit 562
          (Packed53.rangeOne case3NBound_561_ok)
          (Packed53.rangeSplit 563
            (Packed53.rangeOne case3NBound_562_ok)
            (Packed53.rangeOne case3NBound_563_ok)))))
    (Packed53.rangeSplit 569
      (Packed53.rangeSplit 566
        (Packed53.rangeSplit 565
          (Packed53.rangeOne case3NBound_564_ok)
          (Packed53.rangeOne case3NBound_565_ok))
        (Packed53.rangeSplit 567
          (Packed53.rangeOne case3NBound_566_ok)
          (Packed53.rangeSplit 568
            (Packed53.rangeOne case3NBound_567_ok)
            (Packed53.rangeOne case3NBound_568_ok))))
      (Packed53.rangeSplit 571
        (Packed53.rangeSplit 570
          (Packed53.rangeOne case3NBound_569_ok)
          (Packed53.rangeOne case3NBound_570_ok))
        (Packed53.rangeSplit 572
          (Packed53.rangeOne case3NBound_571_ok)
          (Packed53.rangeSplit 573
            (Packed53.rangeOne case3NBound_572_ok)
            (Packed53.rangeOne case3NBound_573_ok))))))

theorem case3MRow_bind_c15 (i : ℕ) (h1 : 554 ≤ i) (h2 : i < 574) :
    case3MRows_15.getD (i - 554) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 564
    (Packed53.rangeSplit 559
      (Packed53.rangeSplit 556
        (Packed53.rangeSplit 555
          (Packed53.rangeOne case3MRow_554_bind)
          (Packed53.rangeOne case3MRow_555_bind))
        (Packed53.rangeSplit 557
          (Packed53.rangeOne case3MRow_556_bind)
          (Packed53.rangeSplit 558
            (Packed53.rangeOne case3MRow_557_bind)
            (Packed53.rangeOne case3MRow_558_bind))))
      (Packed53.rangeSplit 561
        (Packed53.rangeSplit 560
          (Packed53.rangeOne case3MRow_559_bind)
          (Packed53.rangeOne case3MRow_560_bind))
        (Packed53.rangeSplit 562
          (Packed53.rangeOne case3MRow_561_bind)
          (Packed53.rangeSplit 563
            (Packed53.rangeOne case3MRow_562_bind)
            (Packed53.rangeOne case3MRow_563_bind)))))
    (Packed53.rangeSplit 569
      (Packed53.rangeSplit 566
        (Packed53.rangeSplit 565
          (Packed53.rangeOne case3MRow_564_bind)
          (Packed53.rangeOne case3MRow_565_bind))
        (Packed53.rangeSplit 567
          (Packed53.rangeOne case3MRow_566_bind)
          (Packed53.rangeSplit 568
            (Packed53.rangeOne case3MRow_567_bind)
            (Packed53.rangeOne case3MRow_568_bind))))
      (Packed53.rangeSplit 571
        (Packed53.rangeSplit 570
          (Packed53.rangeOne case3MRow_569_bind)
          (Packed53.rangeOne case3MRow_570_bind))
        (Packed53.rangeSplit 572
          (Packed53.rangeOne case3MRow_571_bind)
          (Packed53.rangeSplit 573
            (Packed53.rangeOne case3MRow_572_bind)
            (Packed53.rangeOne case3MRow_573_bind))))))

theorem case3Row_ok_c15 (i : ℕ) (h1 : 554 ≤ i) (h2 : i < 574) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_15.getD (i - 554) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 564
    (Packed53.rangeSplit 559
      (Packed53.rangeSplit 556
        (Packed53.rangeSplit 555
          (Packed53.rangeOne case3Row_554_ok)
          (Packed53.rangeOne case3Row_555_ok))
        (Packed53.rangeSplit 557
          (Packed53.rangeOne case3Row_556_ok)
          (Packed53.rangeSplit 558
            (Packed53.rangeOne case3Row_557_ok)
            (Packed53.rangeOne case3Row_558_ok))))
      (Packed53.rangeSplit 561
        (Packed53.rangeSplit 560
          (Packed53.rangeOne case3Row_559_ok)
          (Packed53.rangeOne case3Row_560_ok))
        (Packed53.rangeSplit 562
          (Packed53.rangeOne case3Row_561_ok)
          (Packed53.rangeSplit 563
            (Packed53.rangeOne case3Row_562_ok)
            (Packed53.rangeOne case3Row_563_ok)))))
    (Packed53.rangeSplit 569
      (Packed53.rangeSplit 566
        (Packed53.rangeSplit 565
          (Packed53.rangeOne case3Row_564_ok)
          (Packed53.rangeOne case3Row_565_ok))
        (Packed53.rangeSplit 567
          (Packed53.rangeOne case3Row_566_ok)
          (Packed53.rangeSplit 568
            (Packed53.rangeOne case3Row_567_ok)
            (Packed53.rangeOne case3Row_568_ok))))
      (Packed53.rangeSplit 571
        (Packed53.rangeSplit 570
          (Packed53.rangeOne case3Row_569_ok)
          (Packed53.rangeOne case3Row_570_ok))
        (Packed53.rangeSplit 572
          (Packed53.rangeOne case3Row_571_ok)
          (Packed53.rangeSplit 573
            (Packed53.rangeOne case3Row_572_ok)
            (Packed53.rangeOne case3Row_573_ok))))))

end Conjectures.Erdos.P931
