module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_737 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 737 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_737_bind : case3MRow_737 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 737 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_737_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 737 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_737_ok : checkLimbsB 32 4294967296 1009 1649 737 0 (spComb 0 case3MRow_737 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_738 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 738 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_738_bind : case3MRow_738 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 738 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_738_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 738 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_738_ok : checkLimbsB 32 4294967296 1009 1649 738 0 (spComb 0 case3MRow_738 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_739 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 739 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_739_bind : case3MRow_739 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 739 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_739_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 739 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_739_ok : checkLimbsB 32 4294967296 1009 1649 739 0 (spComb 0 case3MRow_739 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_740 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 740 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_740_bind : case3MRow_740 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 740 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_740_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 740 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_740_ok : checkLimbsB 32 4294967296 1009 1649 740 0 (spComb 0 case3MRow_740 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_741 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 741 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_741_bind : case3MRow_741 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 741 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_741_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 741 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_741_ok : checkLimbsB 32 4294967296 1009 1649 741 0 (spComb 0 case3MRow_741 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_742 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 742 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_742_bind : case3MRow_742 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 742 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_742_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 742 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_742_ok : checkLimbsB 32 4294967296 1009 1649 742 0 (spComb 0 case3MRow_742 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_743 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 743 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_743_bind : case3MRow_743 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 743 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_743_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 743 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_743_ok : checkLimbsB 32 4294967296 1009 1649 743 0 (spComb 0 case3MRow_743 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_744 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 744 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_744_bind : case3MRow_744 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 744 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_744_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 744 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_744_ok : checkLimbsB 32 4294967296 1009 1649 744 0 (spComb 0 case3MRow_744 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_745 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 745 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_745_bind : case3MRow_745 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 745 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_745_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 745 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_745_ok : checkLimbsB 32 4294967296 1009 1649 745 0 (spComb 0 case3MRow_745 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_746 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 746 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_746_bind : case3MRow_746 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 746 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_746_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 746 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_746_ok : checkLimbsB 32 4294967296 1009 1649 746 0 (spComb 0 case3MRow_746 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_747 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 747 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_747_bind : case3MRow_747 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 747 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_747_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 747 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_747_ok : checkLimbsB 32 4294967296 1009 1649 747 0 (spComb 0 case3MRow_747 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_748 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 748 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_748_bind : case3MRow_748 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 748 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_748_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 748 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_748_ok : checkLimbsB 32 4294967296 1009 1649 748 0 (spComb 0 case3MRow_748 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_749 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 749 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_749_bind : case3MRow_749 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 749 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_749_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 749 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_749_ok : checkLimbsB 32 4294967296 1009 1649 749 0 (spComb 0 case3MRow_749 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_750 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 750 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_750_bind : case3MRow_750 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 750 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_750_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 750 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_750_ok : checkLimbsB 32 4294967296 1009 1649 750 0 (spComb 0 case3MRow_750 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_751 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 751 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_751_bind : case3MRow_751 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 751 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_751_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 751 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_751_ok : checkLimbsB 32 4294967296 1009 1649 751 0 (spComb 0 case3MRow_751 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_752 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 752 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_752_bind : case3MRow_752 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 752 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_752_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 752 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_752_ok : checkLimbsB 32 4294967296 1009 1649 752 0 (spComb 0 case3MRow_752 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_753 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 753 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_753_bind : case3MRow_753 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 753 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_753_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 753 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_753_ok : checkLimbsB 32 4294967296 1009 1649 753 0 (spComb 0 case3MRow_753 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_754 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 754 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_754_bind : case3MRow_754 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 754 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_754_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 754 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_754_ok : checkLimbsB 32 4294967296 1009 1649 754 0 (spComb 0 case3MRow_754 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_755 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 755 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_755_bind : case3MRow_755 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 755 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_755_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 755 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_755_ok : checkLimbsB 32 4294967296 1009 1649 755 0 (spComb 0 case3MRow_755 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_756 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 756 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_756_bind : case3MRow_756 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 756 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_756_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 756 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_756_ok : checkLimbsB 32 4294967296 1009 1649 756 0 (spComb 0 case3MRow_756 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_757 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 757 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_757_bind : case3MRow_757 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 757 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_757_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 757 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_757_ok : checkLimbsB 32 4294967296 1009 1649 757 0 (spComb 0 case3MRow_757 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_758 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 758 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_758_bind : case3MRow_758 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 758 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_758_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 758 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_758_ok : checkLimbsB 32 4294967296 1009 1649 758 0 (spComb 0 case3MRow_758 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_759 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 759 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_759_bind : case3MRow_759 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 759 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_759_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 759 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_759_ok : checkLimbsB 32 4294967296 1009 1649 759 0 (spComb 0 case3MRow_759 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_760 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 760 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_760_bind : case3MRow_760 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 760 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_760_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 760 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_760_ok : checkLimbsB 32 4294967296 1009 1649 760 0 (spComb 0 case3MRow_760 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_21 : List (List ℕ) := [
  case3MRow_737, case3MRow_738, case3MRow_739, case3MRow_740, case3MRow_741, case3MRow_742, case3MRow_743, case3MRow_744,
  case3MRow_745, case3MRow_746, case3MRow_747, case3MRow_748, case3MRow_749, case3MRow_750, case3MRow_751, case3MRow_752,
  case3MRow_753, case3MRow_754, case3MRow_755, case3MRow_756, case3MRow_757, case3MRow_758, case3MRow_759, case3MRow_760
]
theorem case3MRows_21_len : case3MRows_21.length = 24 := by simp only [case3MRows_21, List.length_cons, List.length_nil]

theorem case3NBound_c21 (i : ℕ) (h1 : 737 ≤ i) (h2 : i < 761) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 749
    (Packed53.rangeSplit 743
      (Packed53.rangeSplit 740
        (Packed53.rangeSplit 738
          (Packed53.rangeOne case3NBound_737_ok)
          (Packed53.rangeSplit 739
            (Packed53.rangeOne case3NBound_738_ok)
            (Packed53.rangeOne case3NBound_739_ok)))
        (Packed53.rangeSplit 741
          (Packed53.rangeOne case3NBound_740_ok)
          (Packed53.rangeSplit 742
            (Packed53.rangeOne case3NBound_741_ok)
            (Packed53.rangeOne case3NBound_742_ok))))
      (Packed53.rangeSplit 746
        (Packed53.rangeSplit 744
          (Packed53.rangeOne case3NBound_743_ok)
          (Packed53.rangeSplit 745
            (Packed53.rangeOne case3NBound_744_ok)
            (Packed53.rangeOne case3NBound_745_ok)))
        (Packed53.rangeSplit 747
          (Packed53.rangeOne case3NBound_746_ok)
          (Packed53.rangeSplit 748
            (Packed53.rangeOne case3NBound_747_ok)
            (Packed53.rangeOne case3NBound_748_ok)))))
    (Packed53.rangeSplit 755
      (Packed53.rangeSplit 752
        (Packed53.rangeSplit 750
          (Packed53.rangeOne case3NBound_749_ok)
          (Packed53.rangeSplit 751
            (Packed53.rangeOne case3NBound_750_ok)
            (Packed53.rangeOne case3NBound_751_ok)))
        (Packed53.rangeSplit 753
          (Packed53.rangeOne case3NBound_752_ok)
          (Packed53.rangeSplit 754
            (Packed53.rangeOne case3NBound_753_ok)
            (Packed53.rangeOne case3NBound_754_ok))))
      (Packed53.rangeSplit 758
        (Packed53.rangeSplit 756
          (Packed53.rangeOne case3NBound_755_ok)
          (Packed53.rangeSplit 757
            (Packed53.rangeOne case3NBound_756_ok)
            (Packed53.rangeOne case3NBound_757_ok)))
        (Packed53.rangeSplit 759
          (Packed53.rangeOne case3NBound_758_ok)
          (Packed53.rangeSplit 760
            (Packed53.rangeOne case3NBound_759_ok)
            (Packed53.rangeOne case3NBound_760_ok))))))

theorem case3MRow_bind_c21 (i : ℕ) (h1 : 737 ≤ i) (h2 : i < 761) :
    case3MRows_21.getD (i - 737) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 749
    (Packed53.rangeSplit 743
      (Packed53.rangeSplit 740
        (Packed53.rangeSplit 738
          (Packed53.rangeOne case3MRow_737_bind)
          (Packed53.rangeSplit 739
            (Packed53.rangeOne case3MRow_738_bind)
            (Packed53.rangeOne case3MRow_739_bind)))
        (Packed53.rangeSplit 741
          (Packed53.rangeOne case3MRow_740_bind)
          (Packed53.rangeSplit 742
            (Packed53.rangeOne case3MRow_741_bind)
            (Packed53.rangeOne case3MRow_742_bind))))
      (Packed53.rangeSplit 746
        (Packed53.rangeSplit 744
          (Packed53.rangeOne case3MRow_743_bind)
          (Packed53.rangeSplit 745
            (Packed53.rangeOne case3MRow_744_bind)
            (Packed53.rangeOne case3MRow_745_bind)))
        (Packed53.rangeSplit 747
          (Packed53.rangeOne case3MRow_746_bind)
          (Packed53.rangeSplit 748
            (Packed53.rangeOne case3MRow_747_bind)
            (Packed53.rangeOne case3MRow_748_bind)))))
    (Packed53.rangeSplit 755
      (Packed53.rangeSplit 752
        (Packed53.rangeSplit 750
          (Packed53.rangeOne case3MRow_749_bind)
          (Packed53.rangeSplit 751
            (Packed53.rangeOne case3MRow_750_bind)
            (Packed53.rangeOne case3MRow_751_bind)))
        (Packed53.rangeSplit 753
          (Packed53.rangeOne case3MRow_752_bind)
          (Packed53.rangeSplit 754
            (Packed53.rangeOne case3MRow_753_bind)
            (Packed53.rangeOne case3MRow_754_bind))))
      (Packed53.rangeSplit 758
        (Packed53.rangeSplit 756
          (Packed53.rangeOne case3MRow_755_bind)
          (Packed53.rangeSplit 757
            (Packed53.rangeOne case3MRow_756_bind)
            (Packed53.rangeOne case3MRow_757_bind)))
        (Packed53.rangeSplit 759
          (Packed53.rangeOne case3MRow_758_bind)
          (Packed53.rangeSplit 760
            (Packed53.rangeOne case3MRow_759_bind)
            (Packed53.rangeOne case3MRow_760_bind))))))

theorem case3Row_ok_c21 (i : ℕ) (h1 : 737 ≤ i) (h2 : i < 761) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_21.getD (i - 737) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 749
    (Packed53.rangeSplit 743
      (Packed53.rangeSplit 740
        (Packed53.rangeSplit 738
          (Packed53.rangeOne case3Row_737_ok)
          (Packed53.rangeSplit 739
            (Packed53.rangeOne case3Row_738_ok)
            (Packed53.rangeOne case3Row_739_ok)))
        (Packed53.rangeSplit 741
          (Packed53.rangeOne case3Row_740_ok)
          (Packed53.rangeSplit 742
            (Packed53.rangeOne case3Row_741_ok)
            (Packed53.rangeOne case3Row_742_ok))))
      (Packed53.rangeSplit 746
        (Packed53.rangeSplit 744
          (Packed53.rangeOne case3Row_743_ok)
          (Packed53.rangeSplit 745
            (Packed53.rangeOne case3Row_744_ok)
            (Packed53.rangeOne case3Row_745_ok)))
        (Packed53.rangeSplit 747
          (Packed53.rangeOne case3Row_746_ok)
          (Packed53.rangeSplit 748
            (Packed53.rangeOne case3Row_747_ok)
            (Packed53.rangeOne case3Row_748_ok)))))
    (Packed53.rangeSplit 755
      (Packed53.rangeSplit 752
        (Packed53.rangeSplit 750
          (Packed53.rangeOne case3Row_749_ok)
          (Packed53.rangeSplit 751
            (Packed53.rangeOne case3Row_750_ok)
            (Packed53.rangeOne case3Row_751_ok)))
        (Packed53.rangeSplit 753
          (Packed53.rangeOne case3Row_752_ok)
          (Packed53.rangeSplit 754
            (Packed53.rangeOne case3Row_753_ok)
            (Packed53.rangeOne case3Row_754_ok))))
      (Packed53.rangeSplit 758
        (Packed53.rangeSplit 756
          (Packed53.rangeOne case3Row_755_ok)
          (Packed53.rangeSplit 757
            (Packed53.rangeOne case3Row_756_ok)
            (Packed53.rangeOne case3Row_757_ok)))
        (Packed53.rangeSplit 759
          (Packed53.rangeOne case3Row_758_ok)
          (Packed53.rangeSplit 760
            (Packed53.rangeOne case3Row_759_ok)
            (Packed53.rangeOne case3Row_760_ok))))))

end Conjectures.Erdos.P931
