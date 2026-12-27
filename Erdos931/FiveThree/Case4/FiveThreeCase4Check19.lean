module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_734 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 734 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_734_bind : case4MRow_734 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 734 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_734_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 734 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_734_ok : checkLimbsB 32 4294967296 1009 1664 734 0 (spComb 0 case4MRow_734 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_735 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 735 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_735_bind : case4MRow_735 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 735 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_735_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 735 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_735_ok : checkLimbsB 32 4294967296 1009 1664 735 0 (spComb 0 case4MRow_735 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_736 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 736 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_736_bind : case4MRow_736 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 736 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_736_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 736 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_736_ok : checkLimbsB 32 4294967296 1009 1664 736 0 (spComb 0 case4MRow_736 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_737 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 737 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_737_bind : case4MRow_737 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 737 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_737_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 737 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_737_ok : checkLimbsB 32 4294967296 1009 1664 737 0 (spComb 0 case4MRow_737 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_738 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 738 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_738_bind : case4MRow_738 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 738 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_738_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 738 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_738_ok : checkLimbsB 32 4294967296 1009 1664 738 0 (spComb 0 case4MRow_738 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_739 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 739 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_739_bind : case4MRow_739 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 739 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_739_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 739 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_739_ok : checkLimbsB 32 4294967296 1009 1664 739 0 (spComb 0 case4MRow_739 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_740 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 740 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_740_bind : case4MRow_740 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 740 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_740_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 740 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_740_ok : checkLimbsB 32 4294967296 1009 1664 740 0 (spComb 0 case4MRow_740 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_741 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 741 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_741_bind : case4MRow_741 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 741 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_741_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 741 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_741_ok : checkLimbsB 32 4294967296 1009 1664 741 0 (spComb 0 case4MRow_741 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_742 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 742 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_742_bind : case4MRow_742 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 742 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_742_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 742 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_742_ok : checkLimbsB 32 4294967296 1009 1664 742 0 (spComb 0 case4MRow_742 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_743 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 743 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_743_bind : case4MRow_743 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 743 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_743_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 743 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_743_ok : checkLimbsB 32 4294967296 1009 1664 743 0 (spComb 0 case4MRow_743 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_744 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 744 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_744_bind : case4MRow_744 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 744 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_744_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 744 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_744_ok : checkLimbsB 32 4294967296 1009 1664 744 0 (spComb 0 case4MRow_744 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_745 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 745 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_745_bind : case4MRow_745 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 745 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_745_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 745 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_745_ok : checkLimbsB 32 4294967296 1009 1664 745 0 (spComb 0 case4MRow_745 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_746 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 746 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_746_bind : case4MRow_746 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 746 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_746_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 746 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_746_ok : checkLimbsB 32 4294967296 1009 1664 746 0 (spComb 0 case4MRow_746 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_747 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 747 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_747_bind : case4MRow_747 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 747 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_747_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 747 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_747_ok : checkLimbsB 32 4294967296 1009 1664 747 0 (spComb 0 case4MRow_747 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_748 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 748 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_748_bind : case4MRow_748 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 748 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_748_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 748 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_748_ok : checkLimbsB 32 4294967296 1009 1664 748 0 (spComb 0 case4MRow_748 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_749 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 749 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_749_bind : case4MRow_749 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 749 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_749_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 749 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_749_ok : checkLimbsB 32 4294967296 1009 1664 749 0 (spComb 0 case4MRow_749 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_750 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 750 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_750_bind : case4MRow_750 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 750 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_750_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 750 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_750_ok : checkLimbsB 32 4294967296 1009 1664 750 0 (spComb 0 case4MRow_750 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_751 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 751 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_751_bind : case4MRow_751 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 751 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_751_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 751 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_751_ok : checkLimbsB 32 4294967296 1009 1664 751 0 (spComb 0 case4MRow_751 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_752 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 752 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_752_bind : case4MRow_752 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 752 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_752_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 752 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_752_ok : checkLimbsB 32 4294967296 1009 1664 752 0 (spComb 0 case4MRow_752 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_753 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 753 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_753_bind : case4MRow_753 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 753 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_753_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 753 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_753_ok : checkLimbsB 32 4294967296 1009 1664 753 0 (spComb 0 case4MRow_753 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_754 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 754 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_754_bind : case4MRow_754 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 754 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_754_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 754 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_754_ok : checkLimbsB 32 4294967296 1009 1664 754 0 (spComb 0 case4MRow_754 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_755 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 755 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_755_bind : case4MRow_755 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 755 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_755_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 755 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_755_ok : checkLimbsB 32 4294967296 1009 1664 755 0 (spComb 0 case4MRow_755 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_19 : List (List ℕ) := [
  case4MRow_734, case4MRow_735, case4MRow_736, case4MRow_737, case4MRow_738, case4MRow_739, case4MRow_740, case4MRow_741,
  case4MRow_742, case4MRow_743, case4MRow_744, case4MRow_745, case4MRow_746, case4MRow_747, case4MRow_748, case4MRow_749,
  case4MRow_750, case4MRow_751, case4MRow_752, case4MRow_753, case4MRow_754, case4MRow_755
]
theorem case4MRows_19_len : case4MRows_19.length = 22 := by simp only [case4MRows_19, List.length_cons, List.length_nil]

theorem case4NBound_c19 (i : ℕ) (h1 : 734 ≤ i) (h2 : i < 756) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 745
    (Packed53.rangeSplit 739
      (Packed53.rangeSplit 736
        (Packed53.rangeSplit 735
          (Packed53.rangeOne case4NBound_734_ok)
          (Packed53.rangeOne case4NBound_735_ok))
        (Packed53.rangeSplit 737
          (Packed53.rangeOne case4NBound_736_ok)
          (Packed53.rangeSplit 738
            (Packed53.rangeOne case4NBound_737_ok)
            (Packed53.rangeOne case4NBound_738_ok))))
      (Packed53.rangeSplit 742
        (Packed53.rangeSplit 740
          (Packed53.rangeOne case4NBound_739_ok)
          (Packed53.rangeSplit 741
            (Packed53.rangeOne case4NBound_740_ok)
            (Packed53.rangeOne case4NBound_741_ok)))
        (Packed53.rangeSplit 743
          (Packed53.rangeOne case4NBound_742_ok)
          (Packed53.rangeSplit 744
            (Packed53.rangeOne case4NBound_743_ok)
            (Packed53.rangeOne case4NBound_744_ok)))))
    (Packed53.rangeSplit 750
      (Packed53.rangeSplit 747
        (Packed53.rangeSplit 746
          (Packed53.rangeOne case4NBound_745_ok)
          (Packed53.rangeOne case4NBound_746_ok))
        (Packed53.rangeSplit 748
          (Packed53.rangeOne case4NBound_747_ok)
          (Packed53.rangeSplit 749
            (Packed53.rangeOne case4NBound_748_ok)
            (Packed53.rangeOne case4NBound_749_ok))))
      (Packed53.rangeSplit 753
        (Packed53.rangeSplit 751
          (Packed53.rangeOne case4NBound_750_ok)
          (Packed53.rangeSplit 752
            (Packed53.rangeOne case4NBound_751_ok)
            (Packed53.rangeOne case4NBound_752_ok)))
        (Packed53.rangeSplit 754
          (Packed53.rangeOne case4NBound_753_ok)
          (Packed53.rangeSplit 755
            (Packed53.rangeOne case4NBound_754_ok)
            (Packed53.rangeOne case4NBound_755_ok))))))

theorem case4MRow_bind_c19 (i : ℕ) (h1 : 734 ≤ i) (h2 : i < 756) :
    case4MRows_19.getD (i - 734) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 745
    (Packed53.rangeSplit 739
      (Packed53.rangeSplit 736
        (Packed53.rangeSplit 735
          (Packed53.rangeOne case4MRow_734_bind)
          (Packed53.rangeOne case4MRow_735_bind))
        (Packed53.rangeSplit 737
          (Packed53.rangeOne case4MRow_736_bind)
          (Packed53.rangeSplit 738
            (Packed53.rangeOne case4MRow_737_bind)
            (Packed53.rangeOne case4MRow_738_bind))))
      (Packed53.rangeSplit 742
        (Packed53.rangeSplit 740
          (Packed53.rangeOne case4MRow_739_bind)
          (Packed53.rangeSplit 741
            (Packed53.rangeOne case4MRow_740_bind)
            (Packed53.rangeOne case4MRow_741_bind)))
        (Packed53.rangeSplit 743
          (Packed53.rangeOne case4MRow_742_bind)
          (Packed53.rangeSplit 744
            (Packed53.rangeOne case4MRow_743_bind)
            (Packed53.rangeOne case4MRow_744_bind)))))
    (Packed53.rangeSplit 750
      (Packed53.rangeSplit 747
        (Packed53.rangeSplit 746
          (Packed53.rangeOne case4MRow_745_bind)
          (Packed53.rangeOne case4MRow_746_bind))
        (Packed53.rangeSplit 748
          (Packed53.rangeOne case4MRow_747_bind)
          (Packed53.rangeSplit 749
            (Packed53.rangeOne case4MRow_748_bind)
            (Packed53.rangeOne case4MRow_749_bind))))
      (Packed53.rangeSplit 753
        (Packed53.rangeSplit 751
          (Packed53.rangeOne case4MRow_750_bind)
          (Packed53.rangeSplit 752
            (Packed53.rangeOne case4MRow_751_bind)
            (Packed53.rangeOne case4MRow_752_bind)))
        (Packed53.rangeSplit 754
          (Packed53.rangeOne case4MRow_753_bind)
          (Packed53.rangeSplit 755
            (Packed53.rangeOne case4MRow_754_bind)
            (Packed53.rangeOne case4MRow_755_bind))))))

theorem case4Row_ok_c19 (i : ℕ) (h1 : 734 ≤ i) (h2 : i < 756) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_19.getD (i - 734) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 745
    (Packed53.rangeSplit 739
      (Packed53.rangeSplit 736
        (Packed53.rangeSplit 735
          (Packed53.rangeOne case4Row_734_ok)
          (Packed53.rangeOne case4Row_735_ok))
        (Packed53.rangeSplit 737
          (Packed53.rangeOne case4Row_736_ok)
          (Packed53.rangeSplit 738
            (Packed53.rangeOne case4Row_737_ok)
            (Packed53.rangeOne case4Row_738_ok))))
      (Packed53.rangeSplit 742
        (Packed53.rangeSplit 740
          (Packed53.rangeOne case4Row_739_ok)
          (Packed53.rangeSplit 741
            (Packed53.rangeOne case4Row_740_ok)
            (Packed53.rangeOne case4Row_741_ok)))
        (Packed53.rangeSplit 743
          (Packed53.rangeOne case4Row_742_ok)
          (Packed53.rangeSplit 744
            (Packed53.rangeOne case4Row_743_ok)
            (Packed53.rangeOne case4Row_744_ok)))))
    (Packed53.rangeSplit 750
      (Packed53.rangeSplit 747
        (Packed53.rangeSplit 746
          (Packed53.rangeOne case4Row_745_ok)
          (Packed53.rangeOne case4Row_746_ok))
        (Packed53.rangeSplit 748
          (Packed53.rangeOne case4Row_747_ok)
          (Packed53.rangeSplit 749
            (Packed53.rangeOne case4Row_748_ok)
            (Packed53.rangeOne case4Row_749_ok))))
      (Packed53.rangeSplit 753
        (Packed53.rangeSplit 751
          (Packed53.rangeOne case4Row_750_ok)
          (Packed53.rangeSplit 752
            (Packed53.rangeOne case4Row_751_ok)
            (Packed53.rangeOne case4Row_752_ok)))
        (Packed53.rangeSplit 754
          (Packed53.rangeOne case4Row_753_ok)
          (Packed53.rangeSplit 755
            (Packed53.rangeOne case4Row_754_ok)
            (Packed53.rangeOne case4Row_755_ok))))))

end Conjectures.Erdos.P931
