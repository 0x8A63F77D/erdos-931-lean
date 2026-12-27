module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_679 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 679 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_679_bind : case3MRow_679 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 679 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_679_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 679 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_679_ok : checkLimbsB 32 4294967296 1009 1649 679 0 (spComb 0 case3MRow_679 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_680 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 680 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_680_bind : case3MRow_680 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 680 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_680_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 680 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_680_ok : checkLimbsB 32 4294967296 1009 1649 680 0 (spComb 0 case3MRow_680 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_681 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 681 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_681_bind : case3MRow_681 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 681 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_681_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 681 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_681_ok : checkLimbsB 32 4294967296 1009 1649 681 0 (spComb 0 case3MRow_681 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_682 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 682 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_682_bind : case3MRow_682 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 682 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_682_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 682 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_682_ok : checkLimbsB 32 4294967296 1009 1649 682 0 (spComb 0 case3MRow_682 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_683 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 683 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_683_bind : case3MRow_683 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 683 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_683_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 683 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_683_ok : checkLimbsB 32 4294967296 1009 1649 683 0 (spComb 0 case3MRow_683 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_684 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 684 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_684_bind : case3MRow_684 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 684 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_684_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 684 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_684_ok : checkLimbsB 32 4294967296 1009 1649 684 0 (spComb 0 case3MRow_684 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_685 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 685 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_685_bind : case3MRow_685 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 685 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_685_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 685 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_685_ok : checkLimbsB 32 4294967296 1009 1649 685 0 (spComb 0 case3MRow_685 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_686 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 686 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_686_bind : case3MRow_686 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 686 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_686_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 686 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_686_ok : checkLimbsB 32 4294967296 1009 1649 686 0 (spComb 0 case3MRow_686 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_687 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 687 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_687_bind : case3MRow_687 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 687 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_687_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 687 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_687_ok : checkLimbsB 32 4294967296 1009 1649 687 0 (spComb 0 case3MRow_687 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_688 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 688 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_688_bind : case3MRow_688 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 688 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_688_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 688 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_688_ok : checkLimbsB 32 4294967296 1009 1649 688 0 (spComb 0 case3MRow_688 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_689 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 689 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_689_bind : case3MRow_689 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 689 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_689_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 689 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_689_ok : checkLimbsB 32 4294967296 1009 1649 689 0 (spComb 0 case3MRow_689 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_690 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 690 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_690_bind : case3MRow_690 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 690 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_690_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 690 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_690_ok : checkLimbsB 32 4294967296 1009 1649 690 0 (spComb 0 case3MRow_690 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_691 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 691 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_691_bind : case3MRow_691 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 691 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_691_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 691 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_691_ok : checkLimbsB 32 4294967296 1009 1649 691 0 (spComb 0 case3MRow_691 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_692 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 692 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_692_bind : case3MRow_692 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 692 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_692_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 692 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_692_ok : checkLimbsB 32 4294967296 1009 1649 692 0 (spComb 0 case3MRow_692 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_693 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 693 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_693_bind : case3MRow_693 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 693 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_693_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 693 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_693_ok : checkLimbsB 32 4294967296 1009 1649 693 0 (spComb 0 case3MRow_693 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_694 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 694 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_694_bind : case3MRow_694 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 694 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_694_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 694 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_694_ok : checkLimbsB 32 4294967296 1009 1649 694 0 (spComb 0 case3MRow_694 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_695 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 695 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_695_bind : case3MRow_695 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 695 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_695_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 695 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_695_ok : checkLimbsB 32 4294967296 1009 1649 695 0 (spComb 0 case3MRow_695 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_696 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 696 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_696_bind : case3MRow_696 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 696 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_696_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 696 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_696_ok : checkLimbsB 32 4294967296 1009 1649 696 0 (spComb 0 case3MRow_696 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_697 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 697 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_697_bind : case3MRow_697 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 697 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_697_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 697 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_697_ok : checkLimbsB 32 4294967296 1009 1649 697 0 (spComb 0 case3MRow_697 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_698 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 698 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_698_bind : case3MRow_698 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 698 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_698_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 698 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_698_ok : checkLimbsB 32 4294967296 1009 1649 698 0 (spComb 0 case3MRow_698 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_699 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 699 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_699_bind : case3MRow_699 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 699 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_699_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 699 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_699_ok : checkLimbsB 32 4294967296 1009 1649 699 0 (spComb 0 case3MRow_699 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_19 : List (List ℕ) := [
  case3MRow_679, case3MRow_680, case3MRow_681, case3MRow_682, case3MRow_683, case3MRow_684, case3MRow_685, case3MRow_686,
  case3MRow_687, case3MRow_688, case3MRow_689, case3MRow_690, case3MRow_691, case3MRow_692, case3MRow_693, case3MRow_694,
  case3MRow_695, case3MRow_696, case3MRow_697, case3MRow_698, case3MRow_699
]
theorem case3MRows_19_len : case3MRows_19.length = 21 := by simp only [case3MRows_19, List.length_cons, List.length_nil]

theorem case3NBound_c19 (i : ℕ) (h1 : 679 ≤ i) (h2 : i < 700) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 689
    (Packed53.rangeSplit 684
      (Packed53.rangeSplit 681
        (Packed53.rangeSplit 680
          (Packed53.rangeOne case3NBound_679_ok)
          (Packed53.rangeOne case3NBound_680_ok))
        (Packed53.rangeSplit 682
          (Packed53.rangeOne case3NBound_681_ok)
          (Packed53.rangeSplit 683
            (Packed53.rangeOne case3NBound_682_ok)
            (Packed53.rangeOne case3NBound_683_ok))))
      (Packed53.rangeSplit 686
        (Packed53.rangeSplit 685
          (Packed53.rangeOne case3NBound_684_ok)
          (Packed53.rangeOne case3NBound_685_ok))
        (Packed53.rangeSplit 687
          (Packed53.rangeOne case3NBound_686_ok)
          (Packed53.rangeSplit 688
            (Packed53.rangeOne case3NBound_687_ok)
            (Packed53.rangeOne case3NBound_688_ok)))))
    (Packed53.rangeSplit 694
      (Packed53.rangeSplit 691
        (Packed53.rangeSplit 690
          (Packed53.rangeOne case3NBound_689_ok)
          (Packed53.rangeOne case3NBound_690_ok))
        (Packed53.rangeSplit 692
          (Packed53.rangeOne case3NBound_691_ok)
          (Packed53.rangeSplit 693
            (Packed53.rangeOne case3NBound_692_ok)
            (Packed53.rangeOne case3NBound_693_ok))))
      (Packed53.rangeSplit 697
        (Packed53.rangeSplit 695
          (Packed53.rangeOne case3NBound_694_ok)
          (Packed53.rangeSplit 696
            (Packed53.rangeOne case3NBound_695_ok)
            (Packed53.rangeOne case3NBound_696_ok)))
        (Packed53.rangeSplit 698
          (Packed53.rangeOne case3NBound_697_ok)
          (Packed53.rangeSplit 699
            (Packed53.rangeOne case3NBound_698_ok)
            (Packed53.rangeOne case3NBound_699_ok))))))

theorem case3MRow_bind_c19 (i : ℕ) (h1 : 679 ≤ i) (h2 : i < 700) :
    case3MRows_19.getD (i - 679) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 689
    (Packed53.rangeSplit 684
      (Packed53.rangeSplit 681
        (Packed53.rangeSplit 680
          (Packed53.rangeOne case3MRow_679_bind)
          (Packed53.rangeOne case3MRow_680_bind))
        (Packed53.rangeSplit 682
          (Packed53.rangeOne case3MRow_681_bind)
          (Packed53.rangeSplit 683
            (Packed53.rangeOne case3MRow_682_bind)
            (Packed53.rangeOne case3MRow_683_bind))))
      (Packed53.rangeSplit 686
        (Packed53.rangeSplit 685
          (Packed53.rangeOne case3MRow_684_bind)
          (Packed53.rangeOne case3MRow_685_bind))
        (Packed53.rangeSplit 687
          (Packed53.rangeOne case3MRow_686_bind)
          (Packed53.rangeSplit 688
            (Packed53.rangeOne case3MRow_687_bind)
            (Packed53.rangeOne case3MRow_688_bind)))))
    (Packed53.rangeSplit 694
      (Packed53.rangeSplit 691
        (Packed53.rangeSplit 690
          (Packed53.rangeOne case3MRow_689_bind)
          (Packed53.rangeOne case3MRow_690_bind))
        (Packed53.rangeSplit 692
          (Packed53.rangeOne case3MRow_691_bind)
          (Packed53.rangeSplit 693
            (Packed53.rangeOne case3MRow_692_bind)
            (Packed53.rangeOne case3MRow_693_bind))))
      (Packed53.rangeSplit 697
        (Packed53.rangeSplit 695
          (Packed53.rangeOne case3MRow_694_bind)
          (Packed53.rangeSplit 696
            (Packed53.rangeOne case3MRow_695_bind)
            (Packed53.rangeOne case3MRow_696_bind)))
        (Packed53.rangeSplit 698
          (Packed53.rangeOne case3MRow_697_bind)
          (Packed53.rangeSplit 699
            (Packed53.rangeOne case3MRow_698_bind)
            (Packed53.rangeOne case3MRow_699_bind))))))

theorem case3Row_ok_c19 (i : ℕ) (h1 : 679 ≤ i) (h2 : i < 700) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_19.getD (i - 679) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 689
    (Packed53.rangeSplit 684
      (Packed53.rangeSplit 681
        (Packed53.rangeSplit 680
          (Packed53.rangeOne case3Row_679_ok)
          (Packed53.rangeOne case3Row_680_ok))
        (Packed53.rangeSplit 682
          (Packed53.rangeOne case3Row_681_ok)
          (Packed53.rangeSplit 683
            (Packed53.rangeOne case3Row_682_ok)
            (Packed53.rangeOne case3Row_683_ok))))
      (Packed53.rangeSplit 686
        (Packed53.rangeSplit 685
          (Packed53.rangeOne case3Row_684_ok)
          (Packed53.rangeOne case3Row_685_ok))
        (Packed53.rangeSplit 687
          (Packed53.rangeOne case3Row_686_ok)
          (Packed53.rangeSplit 688
            (Packed53.rangeOne case3Row_687_ok)
            (Packed53.rangeOne case3Row_688_ok)))))
    (Packed53.rangeSplit 694
      (Packed53.rangeSplit 691
        (Packed53.rangeSplit 690
          (Packed53.rangeOne case3Row_689_ok)
          (Packed53.rangeOne case3Row_690_ok))
        (Packed53.rangeSplit 692
          (Packed53.rangeOne case3Row_691_ok)
          (Packed53.rangeSplit 693
            (Packed53.rangeOne case3Row_692_ok)
            (Packed53.rangeOne case3Row_693_ok))))
      (Packed53.rangeSplit 697
        (Packed53.rangeSplit 695
          (Packed53.rangeOne case3Row_694_ok)
          (Packed53.rangeSplit 696
            (Packed53.rangeOne case3Row_695_ok)
            (Packed53.rangeOne case3Row_696_ok)))
        (Packed53.rangeSplit 698
          (Packed53.rangeOne case3Row_697_ok)
          (Packed53.rangeSplit 699
            (Packed53.rangeOne case3Row_698_ok)
            (Packed53.rangeOne case3Row_699_ok))))))

end Conjectures.Erdos.P931
