module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_761 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 761 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_761_bind : case3MRow_761 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 761 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_761_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 761 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_761_ok : checkLimbsB 32 4294967296 1009 1649 761 0 (spComb 0 case3MRow_761 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_762 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 762 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_762_bind : case3MRow_762 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 762 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_762_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 762 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_762_ok : checkLimbsB 32 4294967296 1009 1649 762 0 (spComb 0 case3MRow_762 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_763 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 763 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_763_bind : case3MRow_763 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 763 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_763_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 763 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_763_ok : checkLimbsB 32 4294967296 1009 1649 763 0 (spComb 0 case3MRow_763 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_764 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 764 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_764_bind : case3MRow_764 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 764 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_764_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 764 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_764_ok : checkLimbsB 32 4294967296 1009 1649 764 0 (spComb 0 case3MRow_764 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_765 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 765 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_765_bind : case3MRow_765 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 765 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_765_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 765 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_765_ok : checkLimbsB 32 4294967296 1009 1649 765 0 (spComb 0 case3MRow_765 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_766 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 766 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_766_bind : case3MRow_766 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 766 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_766_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 766 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_766_ok : checkLimbsB 32 4294967296 1009 1649 766 0 (spComb 0 case3MRow_766 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_767 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 767 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_767_bind : case3MRow_767 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 767 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_767_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 767 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_767_ok : checkLimbsB 32 4294967296 1009 1649 767 0 (spComb 0 case3MRow_767 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_768 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 768 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_768_bind : case3MRow_768 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 768 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_768_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 768 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_768_ok : checkLimbsB 32 4294967296 1009 1649 768 0 (spComb 0 case3MRow_768 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_769 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 769 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_769_bind : case3MRow_769 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 769 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_769_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 769 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_769_ok : checkLimbsB 32 4294967296 1009 1649 769 0 (spComb 0 case3MRow_769 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_770 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 770 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_770_bind : case3MRow_770 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 770 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_770_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 770 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_770_ok : checkLimbsB 32 4294967296 1009 1649 770 0 (spComb 0 case3MRow_770 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_771 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 771 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_771_bind : case3MRow_771 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 771 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_771_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 771 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_771_ok : checkLimbsB 32 4294967296 1009 1649 771 0 (spComb 0 case3MRow_771 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_772 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 772 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_772_bind : case3MRow_772 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 772 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_772_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 772 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_772_ok : checkLimbsB 32 4294967296 1009 1649 772 0 (spComb 0 case3MRow_772 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_773 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 773 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_773_bind : case3MRow_773 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 773 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_773_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 773 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_773_ok : checkLimbsB 32 4294967296 1009 1649 773 0 (spComb 0 case3MRow_773 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_774 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 774 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_774_bind : case3MRow_774 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 774 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_774_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 774 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_774_ok : checkLimbsB 32 4294967296 1009 1649 774 0 (spComb 0 case3MRow_774 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_775 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 775 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_775_bind : case3MRow_775 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 775 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_775_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 775 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_775_ok : checkLimbsB 32 4294967296 1009 1649 775 0 (spComb 0 case3MRow_775 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_776 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 776 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_776_bind : case3MRow_776 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 776 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_776_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 776 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_776_ok : checkLimbsB 32 4294967296 1009 1649 776 0 (spComb 0 case3MRow_776 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_777 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 777 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_777_bind : case3MRow_777 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 777 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_777_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 777 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_777_ok : checkLimbsB 32 4294967296 1009 1649 777 0 (spComb 0 case3MRow_777 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_778 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 778 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_778_bind : case3MRow_778 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 778 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_778_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 778 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_778_ok : checkLimbsB 32 4294967296 1009 1649 778 0 (spComb 0 case3MRow_778 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_779 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 779 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_779_bind : case3MRow_779 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 779 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_779_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 779 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_779_ok : checkLimbsB 32 4294967296 1009 1649 779 0 (spComb 0 case3MRow_779 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_780 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 780 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_780_bind : case3MRow_780 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 780 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_780_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 780 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_780_ok : checkLimbsB 32 4294967296 1009 1649 780 0 (spComb 0 case3MRow_780 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_781 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 781 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_781_bind : case3MRow_781 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 781 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_781_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 781 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_781_ok : checkLimbsB 32 4294967296 1009 1649 781 0 (spComb 0 case3MRow_781 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_782 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 782 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_782_bind : case3MRow_782 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 782 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_782_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 782 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_782_ok : checkLimbsB 32 4294967296 1009 1649 782 0 (spComb 0 case3MRow_782 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_22 : List (List ℕ) := [
  case3MRow_761, case3MRow_762, case3MRow_763, case3MRow_764, case3MRow_765, case3MRow_766, case3MRow_767, case3MRow_768,
  case3MRow_769, case3MRow_770, case3MRow_771, case3MRow_772, case3MRow_773, case3MRow_774, case3MRow_775, case3MRow_776,
  case3MRow_777, case3MRow_778, case3MRow_779, case3MRow_780, case3MRow_781, case3MRow_782
]
theorem case3MRows_22_len : case3MRows_22.length = 22 := by simp only [case3MRows_22, List.length_cons, List.length_nil]

theorem case3NBound_c22 (i : ℕ) (h1 : 761 ≤ i) (h2 : i < 783) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 772
    (Packed53.rangeSplit 766
      (Packed53.rangeSplit 763
        (Packed53.rangeSplit 762
          (Packed53.rangeOne case3NBound_761_ok)
          (Packed53.rangeOne case3NBound_762_ok))
        (Packed53.rangeSplit 764
          (Packed53.rangeOne case3NBound_763_ok)
          (Packed53.rangeSplit 765
            (Packed53.rangeOne case3NBound_764_ok)
            (Packed53.rangeOne case3NBound_765_ok))))
      (Packed53.rangeSplit 769
        (Packed53.rangeSplit 767
          (Packed53.rangeOne case3NBound_766_ok)
          (Packed53.rangeSplit 768
            (Packed53.rangeOne case3NBound_767_ok)
            (Packed53.rangeOne case3NBound_768_ok)))
        (Packed53.rangeSplit 770
          (Packed53.rangeOne case3NBound_769_ok)
          (Packed53.rangeSplit 771
            (Packed53.rangeOne case3NBound_770_ok)
            (Packed53.rangeOne case3NBound_771_ok)))))
    (Packed53.rangeSplit 777
      (Packed53.rangeSplit 774
        (Packed53.rangeSplit 773
          (Packed53.rangeOne case3NBound_772_ok)
          (Packed53.rangeOne case3NBound_773_ok))
        (Packed53.rangeSplit 775
          (Packed53.rangeOne case3NBound_774_ok)
          (Packed53.rangeSplit 776
            (Packed53.rangeOne case3NBound_775_ok)
            (Packed53.rangeOne case3NBound_776_ok))))
      (Packed53.rangeSplit 780
        (Packed53.rangeSplit 778
          (Packed53.rangeOne case3NBound_777_ok)
          (Packed53.rangeSplit 779
            (Packed53.rangeOne case3NBound_778_ok)
            (Packed53.rangeOne case3NBound_779_ok)))
        (Packed53.rangeSplit 781
          (Packed53.rangeOne case3NBound_780_ok)
          (Packed53.rangeSplit 782
            (Packed53.rangeOne case3NBound_781_ok)
            (Packed53.rangeOne case3NBound_782_ok))))))

theorem case3MRow_bind_c22 (i : ℕ) (h1 : 761 ≤ i) (h2 : i < 783) :
    case3MRows_22.getD (i - 761) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 772
    (Packed53.rangeSplit 766
      (Packed53.rangeSplit 763
        (Packed53.rangeSplit 762
          (Packed53.rangeOne case3MRow_761_bind)
          (Packed53.rangeOne case3MRow_762_bind))
        (Packed53.rangeSplit 764
          (Packed53.rangeOne case3MRow_763_bind)
          (Packed53.rangeSplit 765
            (Packed53.rangeOne case3MRow_764_bind)
            (Packed53.rangeOne case3MRow_765_bind))))
      (Packed53.rangeSplit 769
        (Packed53.rangeSplit 767
          (Packed53.rangeOne case3MRow_766_bind)
          (Packed53.rangeSplit 768
            (Packed53.rangeOne case3MRow_767_bind)
            (Packed53.rangeOne case3MRow_768_bind)))
        (Packed53.rangeSplit 770
          (Packed53.rangeOne case3MRow_769_bind)
          (Packed53.rangeSplit 771
            (Packed53.rangeOne case3MRow_770_bind)
            (Packed53.rangeOne case3MRow_771_bind)))))
    (Packed53.rangeSplit 777
      (Packed53.rangeSplit 774
        (Packed53.rangeSplit 773
          (Packed53.rangeOne case3MRow_772_bind)
          (Packed53.rangeOne case3MRow_773_bind))
        (Packed53.rangeSplit 775
          (Packed53.rangeOne case3MRow_774_bind)
          (Packed53.rangeSplit 776
            (Packed53.rangeOne case3MRow_775_bind)
            (Packed53.rangeOne case3MRow_776_bind))))
      (Packed53.rangeSplit 780
        (Packed53.rangeSplit 778
          (Packed53.rangeOne case3MRow_777_bind)
          (Packed53.rangeSplit 779
            (Packed53.rangeOne case3MRow_778_bind)
            (Packed53.rangeOne case3MRow_779_bind)))
        (Packed53.rangeSplit 781
          (Packed53.rangeOne case3MRow_780_bind)
          (Packed53.rangeSplit 782
            (Packed53.rangeOne case3MRow_781_bind)
            (Packed53.rangeOne case3MRow_782_bind))))))

theorem case3Row_ok_c22 (i : ℕ) (h1 : 761 ≤ i) (h2 : i < 783) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_22.getD (i - 761) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 772
    (Packed53.rangeSplit 766
      (Packed53.rangeSplit 763
        (Packed53.rangeSplit 762
          (Packed53.rangeOne case3Row_761_ok)
          (Packed53.rangeOne case3Row_762_ok))
        (Packed53.rangeSplit 764
          (Packed53.rangeOne case3Row_763_ok)
          (Packed53.rangeSplit 765
            (Packed53.rangeOne case3Row_764_ok)
            (Packed53.rangeOne case3Row_765_ok))))
      (Packed53.rangeSplit 769
        (Packed53.rangeSplit 767
          (Packed53.rangeOne case3Row_766_ok)
          (Packed53.rangeSplit 768
            (Packed53.rangeOne case3Row_767_ok)
            (Packed53.rangeOne case3Row_768_ok)))
        (Packed53.rangeSplit 770
          (Packed53.rangeOne case3Row_769_ok)
          (Packed53.rangeSplit 771
            (Packed53.rangeOne case3Row_770_ok)
            (Packed53.rangeOne case3Row_771_ok)))))
    (Packed53.rangeSplit 777
      (Packed53.rangeSplit 774
        (Packed53.rangeSplit 773
          (Packed53.rangeOne case3Row_772_ok)
          (Packed53.rangeOne case3Row_773_ok))
        (Packed53.rangeSplit 775
          (Packed53.rangeOne case3Row_774_ok)
          (Packed53.rangeSplit 776
            (Packed53.rangeOne case3Row_775_ok)
            (Packed53.rangeOne case3Row_776_ok))))
      (Packed53.rangeSplit 780
        (Packed53.rangeSplit 778
          (Packed53.rangeOne case3Row_777_ok)
          (Packed53.rangeSplit 779
            (Packed53.rangeOne case3Row_778_ok)
            (Packed53.rangeOne case3Row_779_ok)))
        (Packed53.rangeSplit 781
          (Packed53.rangeOne case3Row_780_ok)
          (Packed53.rangeSplit 782
            (Packed53.rangeOne case3Row_781_ok)
            (Packed53.rangeOne case3Row_782_ok))))))

end Conjectures.Erdos.P931
