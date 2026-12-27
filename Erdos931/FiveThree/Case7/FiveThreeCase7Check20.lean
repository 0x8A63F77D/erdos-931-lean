module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_735 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 735 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_735_bind : case7MRow_735 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 735 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_735_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 735 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_735_ok : checkLimbsB 32 4294967296 1009 1601 735 0 (spComb 0 case7MRow_735 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_736 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 736 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_736_bind : case7MRow_736 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 736 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_736_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 736 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_736_ok : checkLimbsB 32 4294967296 1009 1601 736 0 (spComb 0 case7MRow_736 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_737 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 737 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_737_bind : case7MRow_737 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 737 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_737_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 737 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_737_ok : checkLimbsB 32 4294967296 1009 1601 737 0 (spComb 0 case7MRow_737 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_738 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 738 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_738_bind : case7MRow_738 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 738 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_738_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 738 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_738_ok : checkLimbsB 32 4294967296 1009 1601 738 0 (spComb 0 case7MRow_738 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_739 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 739 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_739_bind : case7MRow_739 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 739 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_739_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 739 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_739_ok : checkLimbsB 32 4294967296 1009 1601 739 0 (spComb 0 case7MRow_739 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_740 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 740 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_740_bind : case7MRow_740 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 740 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_740_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 740 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_740_ok : checkLimbsB 32 4294967296 1009 1601 740 0 (spComb 0 case7MRow_740 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_741 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 741 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_741_bind : case7MRow_741 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 741 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_741_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 741 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_741_ok : checkLimbsB 32 4294967296 1009 1601 741 0 (spComb 0 case7MRow_741 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_742 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 742 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_742_bind : case7MRow_742 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 742 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_742_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 742 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_742_ok : checkLimbsB 32 4294967296 1009 1601 742 0 (spComb 0 case7MRow_742 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_743 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 743 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_743_bind : case7MRow_743 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 743 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_743_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 743 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_743_ok : checkLimbsB 32 4294967296 1009 1601 743 0 (spComb 0 case7MRow_743 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_744 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 744 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_744_bind : case7MRow_744 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 744 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_744_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 744 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_744_ok : checkLimbsB 32 4294967296 1009 1601 744 0 (spComb 0 case7MRow_744 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_745 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 745 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_745_bind : case7MRow_745 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 745 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_745_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 745 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_745_ok : checkLimbsB 32 4294967296 1009 1601 745 0 (spComb 0 case7MRow_745 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_746 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 746 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_746_bind : case7MRow_746 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 746 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_746_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 746 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_746_ok : checkLimbsB 32 4294967296 1009 1601 746 0 (spComb 0 case7MRow_746 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_747 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 747 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_747_bind : case7MRow_747 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 747 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_747_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 747 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_747_ok : checkLimbsB 32 4294967296 1009 1601 747 0 (spComb 0 case7MRow_747 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_748 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 748 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_748_bind : case7MRow_748 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 748 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_748_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 748 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_748_ok : checkLimbsB 32 4294967296 1009 1601 748 0 (spComb 0 case7MRow_748 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_749 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 749 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_749_bind : case7MRow_749 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 749 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_749_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 749 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_749_ok : checkLimbsB 32 4294967296 1009 1601 749 0 (spComb 0 case7MRow_749 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_750 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 750 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_750_bind : case7MRow_750 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 750 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_750_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 750 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_750_ok : checkLimbsB 32 4294967296 1009 1601 750 0 (spComb 0 case7MRow_750 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_751 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 751 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_751_bind : case7MRow_751 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 751 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_751_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 751 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_751_ok : checkLimbsB 32 4294967296 1009 1601 751 0 (spComb 0 case7MRow_751 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_752 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 752 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_752_bind : case7MRow_752 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 752 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_752_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 752 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_752_ok : checkLimbsB 32 4294967296 1009 1601 752 0 (spComb 0 case7MRow_752 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_753 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 753 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_753_bind : case7MRow_753 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 753 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_753_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 753 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_753_ok : checkLimbsB 32 4294967296 1009 1601 753 0 (spComb 0 case7MRow_753 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_754 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 754 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_754_bind : case7MRow_754 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 754 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_754_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 754 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_754_ok : checkLimbsB 32 4294967296 1009 1601 754 0 (spComb 0 case7MRow_754 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_755 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 755 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_755_bind : case7MRow_755 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 755 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_755_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 755 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_755_ok : checkLimbsB 32 4294967296 1009 1601 755 0 (spComb 0 case7MRow_755 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_756 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 756 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_756_bind : case7MRow_756 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 756 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_756_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 756 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_756_ok : checkLimbsB 32 4294967296 1009 1601 756 0 (spComb 0 case7MRow_756 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_20 : List (List ℕ) := [
  case7MRow_735, case7MRow_736, case7MRow_737, case7MRow_738, case7MRow_739, case7MRow_740, case7MRow_741, case7MRow_742,
  case7MRow_743, case7MRow_744, case7MRow_745, case7MRow_746, case7MRow_747, case7MRow_748, case7MRow_749, case7MRow_750,
  case7MRow_751, case7MRow_752, case7MRow_753, case7MRow_754, case7MRow_755, case7MRow_756
]
theorem case7MRows_20_len : case7MRows_20.length = 22 := by simp only [case7MRows_20, List.length_cons, List.length_nil]

theorem case7NBound_c20 (i : ℕ) (h1 : 735 ≤ i) (h2 : i < 757) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 746
    (Packed53.rangeSplit 740
      (Packed53.rangeSplit 737
        (Packed53.rangeSplit 736
          (Packed53.rangeOne case7NBound_735_ok)
          (Packed53.rangeOne case7NBound_736_ok))
        (Packed53.rangeSplit 738
          (Packed53.rangeOne case7NBound_737_ok)
          (Packed53.rangeSplit 739
            (Packed53.rangeOne case7NBound_738_ok)
            (Packed53.rangeOne case7NBound_739_ok))))
      (Packed53.rangeSplit 743
        (Packed53.rangeSplit 741
          (Packed53.rangeOne case7NBound_740_ok)
          (Packed53.rangeSplit 742
            (Packed53.rangeOne case7NBound_741_ok)
            (Packed53.rangeOne case7NBound_742_ok)))
        (Packed53.rangeSplit 744
          (Packed53.rangeOne case7NBound_743_ok)
          (Packed53.rangeSplit 745
            (Packed53.rangeOne case7NBound_744_ok)
            (Packed53.rangeOne case7NBound_745_ok)))))
    (Packed53.rangeSplit 751
      (Packed53.rangeSplit 748
        (Packed53.rangeSplit 747
          (Packed53.rangeOne case7NBound_746_ok)
          (Packed53.rangeOne case7NBound_747_ok))
        (Packed53.rangeSplit 749
          (Packed53.rangeOne case7NBound_748_ok)
          (Packed53.rangeSplit 750
            (Packed53.rangeOne case7NBound_749_ok)
            (Packed53.rangeOne case7NBound_750_ok))))
      (Packed53.rangeSplit 754
        (Packed53.rangeSplit 752
          (Packed53.rangeOne case7NBound_751_ok)
          (Packed53.rangeSplit 753
            (Packed53.rangeOne case7NBound_752_ok)
            (Packed53.rangeOne case7NBound_753_ok)))
        (Packed53.rangeSplit 755
          (Packed53.rangeOne case7NBound_754_ok)
          (Packed53.rangeSplit 756
            (Packed53.rangeOne case7NBound_755_ok)
            (Packed53.rangeOne case7NBound_756_ok))))))

theorem case7MRow_bind_c20 (i : ℕ) (h1 : 735 ≤ i) (h2 : i < 757) :
    case7MRows_20.getD (i - 735) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 746
    (Packed53.rangeSplit 740
      (Packed53.rangeSplit 737
        (Packed53.rangeSplit 736
          (Packed53.rangeOne case7MRow_735_bind)
          (Packed53.rangeOne case7MRow_736_bind))
        (Packed53.rangeSplit 738
          (Packed53.rangeOne case7MRow_737_bind)
          (Packed53.rangeSplit 739
            (Packed53.rangeOne case7MRow_738_bind)
            (Packed53.rangeOne case7MRow_739_bind))))
      (Packed53.rangeSplit 743
        (Packed53.rangeSplit 741
          (Packed53.rangeOne case7MRow_740_bind)
          (Packed53.rangeSplit 742
            (Packed53.rangeOne case7MRow_741_bind)
            (Packed53.rangeOne case7MRow_742_bind)))
        (Packed53.rangeSplit 744
          (Packed53.rangeOne case7MRow_743_bind)
          (Packed53.rangeSplit 745
            (Packed53.rangeOne case7MRow_744_bind)
            (Packed53.rangeOne case7MRow_745_bind)))))
    (Packed53.rangeSplit 751
      (Packed53.rangeSplit 748
        (Packed53.rangeSplit 747
          (Packed53.rangeOne case7MRow_746_bind)
          (Packed53.rangeOne case7MRow_747_bind))
        (Packed53.rangeSplit 749
          (Packed53.rangeOne case7MRow_748_bind)
          (Packed53.rangeSplit 750
            (Packed53.rangeOne case7MRow_749_bind)
            (Packed53.rangeOne case7MRow_750_bind))))
      (Packed53.rangeSplit 754
        (Packed53.rangeSplit 752
          (Packed53.rangeOne case7MRow_751_bind)
          (Packed53.rangeSplit 753
            (Packed53.rangeOne case7MRow_752_bind)
            (Packed53.rangeOne case7MRow_753_bind)))
        (Packed53.rangeSplit 755
          (Packed53.rangeOne case7MRow_754_bind)
          (Packed53.rangeSplit 756
            (Packed53.rangeOne case7MRow_755_bind)
            (Packed53.rangeOne case7MRow_756_bind))))))

theorem case7Row_ok_c20 (i : ℕ) (h1 : 735 ≤ i) (h2 : i < 757) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_20.getD (i - 735) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 746
    (Packed53.rangeSplit 740
      (Packed53.rangeSplit 737
        (Packed53.rangeSplit 736
          (Packed53.rangeOne case7Row_735_ok)
          (Packed53.rangeOne case7Row_736_ok))
        (Packed53.rangeSplit 738
          (Packed53.rangeOne case7Row_737_ok)
          (Packed53.rangeSplit 739
            (Packed53.rangeOne case7Row_738_ok)
            (Packed53.rangeOne case7Row_739_ok))))
      (Packed53.rangeSplit 743
        (Packed53.rangeSplit 741
          (Packed53.rangeOne case7Row_740_ok)
          (Packed53.rangeSplit 742
            (Packed53.rangeOne case7Row_741_ok)
            (Packed53.rangeOne case7Row_742_ok)))
        (Packed53.rangeSplit 744
          (Packed53.rangeOne case7Row_743_ok)
          (Packed53.rangeSplit 745
            (Packed53.rangeOne case7Row_744_ok)
            (Packed53.rangeOne case7Row_745_ok)))))
    (Packed53.rangeSplit 751
      (Packed53.rangeSplit 748
        (Packed53.rangeSplit 747
          (Packed53.rangeOne case7Row_746_ok)
          (Packed53.rangeOne case7Row_747_ok))
        (Packed53.rangeSplit 749
          (Packed53.rangeOne case7Row_748_ok)
          (Packed53.rangeSplit 750
            (Packed53.rangeOne case7Row_749_ok)
            (Packed53.rangeOne case7Row_750_ok))))
      (Packed53.rangeSplit 754
        (Packed53.rangeSplit 752
          (Packed53.rangeOne case7Row_751_ok)
          (Packed53.rangeSplit 753
            (Packed53.rangeOne case7Row_752_ok)
            (Packed53.rangeOne case7Row_753_ok)))
        (Packed53.rangeSplit 755
          (Packed53.rangeOne case7Row_754_ok)
          (Packed53.rangeSplit 756
            (Packed53.rangeOne case7Row_755_ok)
            (Packed53.rangeOne case7Row_756_ok))))))

end Conjectures.Erdos.P931
