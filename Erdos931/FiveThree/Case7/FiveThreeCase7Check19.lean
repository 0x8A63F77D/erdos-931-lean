module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_711 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 711 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_711_bind : case7MRow_711 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 711 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_711_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 711 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_711_ok : checkLimbsB 32 4294967296 1009 1601 711 0 (spComb 0 case7MRow_711 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_712 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 712 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_712_bind : case7MRow_712 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 712 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_712_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 712 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_712_ok : checkLimbsB 32 4294967296 1009 1601 712 0 (spComb 0 case7MRow_712 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_713 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 713 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_713_bind : case7MRow_713 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 713 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_713_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 713 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_713_ok : checkLimbsB 32 4294967296 1009 1601 713 0 (spComb 0 case7MRow_713 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_714 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 714 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_714_bind : case7MRow_714 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 714 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_714_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 714 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_714_ok : checkLimbsB 32 4294967296 1009 1601 714 0 (spComb 0 case7MRow_714 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_715 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 715 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_715_bind : case7MRow_715 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 715 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_715_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 715 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_715_ok : checkLimbsB 32 4294967296 1009 1601 715 0 (spComb 0 case7MRow_715 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_716 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 716 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_716_bind : case7MRow_716 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 716 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_716_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 716 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_716_ok : checkLimbsB 32 4294967296 1009 1601 716 0 (spComb 0 case7MRow_716 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_717 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 717 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_717_bind : case7MRow_717 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 717 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_717_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 717 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_717_ok : checkLimbsB 32 4294967296 1009 1601 717 0 (spComb 0 case7MRow_717 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_718 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 718 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_718_bind : case7MRow_718 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 718 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_718_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 718 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_718_ok : checkLimbsB 32 4294967296 1009 1601 718 0 (spComb 0 case7MRow_718 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_719 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 719 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_719_bind : case7MRow_719 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 719 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_719_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 719 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_719_ok : checkLimbsB 32 4294967296 1009 1601 719 0 (spComb 0 case7MRow_719 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_720 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 720 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_720_bind : case7MRow_720 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 720 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_720_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 720 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_720_ok : checkLimbsB 32 4294967296 1009 1601 720 0 (spComb 0 case7MRow_720 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_721 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 721 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_721_bind : case7MRow_721 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 721 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_721_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 721 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_721_ok : checkLimbsB 32 4294967296 1009 1601 721 0 (spComb 0 case7MRow_721 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_722 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 722 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_722_bind : case7MRow_722 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 722 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_722_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 722 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_722_ok : checkLimbsB 32 4294967296 1009 1601 722 0 (spComb 0 case7MRow_722 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_723 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 723 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_723_bind : case7MRow_723 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 723 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_723_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 723 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_723_ok : checkLimbsB 32 4294967296 1009 1601 723 0 (spComb 0 case7MRow_723 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_724 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 724 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_724_bind : case7MRow_724 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 724 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_724_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 724 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_724_ok : checkLimbsB 32 4294967296 1009 1601 724 0 (spComb 0 case7MRow_724 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_725 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 725 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_725_bind : case7MRow_725 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 725 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_725_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 725 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_725_ok : checkLimbsB 32 4294967296 1009 1601 725 0 (spComb 0 case7MRow_725 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_726 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 726 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_726_bind : case7MRow_726 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 726 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_726_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 726 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_726_ok : checkLimbsB 32 4294967296 1009 1601 726 0 (spComb 0 case7MRow_726 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_727 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 727 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_727_bind : case7MRow_727 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 727 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_727_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 727 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_727_ok : checkLimbsB 32 4294967296 1009 1601 727 0 (spComb 0 case7MRow_727 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_728 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 728 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_728_bind : case7MRow_728 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 728 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_728_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 728 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_728_ok : checkLimbsB 32 4294967296 1009 1601 728 0 (spComb 0 case7MRow_728 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_729 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 729 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_729_bind : case7MRow_729 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 729 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_729_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 729 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_729_ok : checkLimbsB 32 4294967296 1009 1601 729 0 (spComb 0 case7MRow_729 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_730 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 730 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_730_bind : case7MRow_730 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 730 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_730_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 730 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_730_ok : checkLimbsB 32 4294967296 1009 1601 730 0 (spComb 0 case7MRow_730 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_731 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 731 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_731_bind : case7MRow_731 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 731 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_731_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 731 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_731_ok : checkLimbsB 32 4294967296 1009 1601 731 0 (spComb 0 case7MRow_731 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_732 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 732 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_732_bind : case7MRow_732 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 732 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_732_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 732 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_732_ok : checkLimbsB 32 4294967296 1009 1601 732 0 (spComb 0 case7MRow_732 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_733 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 733 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_733_bind : case7MRow_733 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 733 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_733_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 733 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_733_ok : checkLimbsB 32 4294967296 1009 1601 733 0 (spComb 0 case7MRow_733 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_734 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 734 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_734_bind : case7MRow_734 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 734 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_734_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 734 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_734_ok : checkLimbsB 32 4294967296 1009 1601 734 0 (spComb 0 case7MRow_734 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_19 : List (List ℕ) := [
  case7MRow_711, case7MRow_712, case7MRow_713, case7MRow_714, case7MRow_715, case7MRow_716, case7MRow_717, case7MRow_718,
  case7MRow_719, case7MRow_720, case7MRow_721, case7MRow_722, case7MRow_723, case7MRow_724, case7MRow_725, case7MRow_726,
  case7MRow_727, case7MRow_728, case7MRow_729, case7MRow_730, case7MRow_731, case7MRow_732, case7MRow_733, case7MRow_734
]
theorem case7MRows_19_len : case7MRows_19.length = 24 := by simp only [case7MRows_19, List.length_cons, List.length_nil]

theorem case7NBound_c19 (i : ℕ) (h1 : 711 ≤ i) (h2 : i < 735) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 723
    (Packed53.rangeSplit 717
      (Packed53.rangeSplit 714
        (Packed53.rangeSplit 712
          (Packed53.rangeOne case7NBound_711_ok)
          (Packed53.rangeSplit 713
            (Packed53.rangeOne case7NBound_712_ok)
            (Packed53.rangeOne case7NBound_713_ok)))
        (Packed53.rangeSplit 715
          (Packed53.rangeOne case7NBound_714_ok)
          (Packed53.rangeSplit 716
            (Packed53.rangeOne case7NBound_715_ok)
            (Packed53.rangeOne case7NBound_716_ok))))
      (Packed53.rangeSplit 720
        (Packed53.rangeSplit 718
          (Packed53.rangeOne case7NBound_717_ok)
          (Packed53.rangeSplit 719
            (Packed53.rangeOne case7NBound_718_ok)
            (Packed53.rangeOne case7NBound_719_ok)))
        (Packed53.rangeSplit 721
          (Packed53.rangeOne case7NBound_720_ok)
          (Packed53.rangeSplit 722
            (Packed53.rangeOne case7NBound_721_ok)
            (Packed53.rangeOne case7NBound_722_ok)))))
    (Packed53.rangeSplit 729
      (Packed53.rangeSplit 726
        (Packed53.rangeSplit 724
          (Packed53.rangeOne case7NBound_723_ok)
          (Packed53.rangeSplit 725
            (Packed53.rangeOne case7NBound_724_ok)
            (Packed53.rangeOne case7NBound_725_ok)))
        (Packed53.rangeSplit 727
          (Packed53.rangeOne case7NBound_726_ok)
          (Packed53.rangeSplit 728
            (Packed53.rangeOne case7NBound_727_ok)
            (Packed53.rangeOne case7NBound_728_ok))))
      (Packed53.rangeSplit 732
        (Packed53.rangeSplit 730
          (Packed53.rangeOne case7NBound_729_ok)
          (Packed53.rangeSplit 731
            (Packed53.rangeOne case7NBound_730_ok)
            (Packed53.rangeOne case7NBound_731_ok)))
        (Packed53.rangeSplit 733
          (Packed53.rangeOne case7NBound_732_ok)
          (Packed53.rangeSplit 734
            (Packed53.rangeOne case7NBound_733_ok)
            (Packed53.rangeOne case7NBound_734_ok))))))

theorem case7MRow_bind_c19 (i : ℕ) (h1 : 711 ≤ i) (h2 : i < 735) :
    case7MRows_19.getD (i - 711) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 723
    (Packed53.rangeSplit 717
      (Packed53.rangeSplit 714
        (Packed53.rangeSplit 712
          (Packed53.rangeOne case7MRow_711_bind)
          (Packed53.rangeSplit 713
            (Packed53.rangeOne case7MRow_712_bind)
            (Packed53.rangeOne case7MRow_713_bind)))
        (Packed53.rangeSplit 715
          (Packed53.rangeOne case7MRow_714_bind)
          (Packed53.rangeSplit 716
            (Packed53.rangeOne case7MRow_715_bind)
            (Packed53.rangeOne case7MRow_716_bind))))
      (Packed53.rangeSplit 720
        (Packed53.rangeSplit 718
          (Packed53.rangeOne case7MRow_717_bind)
          (Packed53.rangeSplit 719
            (Packed53.rangeOne case7MRow_718_bind)
            (Packed53.rangeOne case7MRow_719_bind)))
        (Packed53.rangeSplit 721
          (Packed53.rangeOne case7MRow_720_bind)
          (Packed53.rangeSplit 722
            (Packed53.rangeOne case7MRow_721_bind)
            (Packed53.rangeOne case7MRow_722_bind)))))
    (Packed53.rangeSplit 729
      (Packed53.rangeSplit 726
        (Packed53.rangeSplit 724
          (Packed53.rangeOne case7MRow_723_bind)
          (Packed53.rangeSplit 725
            (Packed53.rangeOne case7MRow_724_bind)
            (Packed53.rangeOne case7MRow_725_bind)))
        (Packed53.rangeSplit 727
          (Packed53.rangeOne case7MRow_726_bind)
          (Packed53.rangeSplit 728
            (Packed53.rangeOne case7MRow_727_bind)
            (Packed53.rangeOne case7MRow_728_bind))))
      (Packed53.rangeSplit 732
        (Packed53.rangeSplit 730
          (Packed53.rangeOne case7MRow_729_bind)
          (Packed53.rangeSplit 731
            (Packed53.rangeOne case7MRow_730_bind)
            (Packed53.rangeOne case7MRow_731_bind)))
        (Packed53.rangeSplit 733
          (Packed53.rangeOne case7MRow_732_bind)
          (Packed53.rangeSplit 734
            (Packed53.rangeOne case7MRow_733_bind)
            (Packed53.rangeOne case7MRow_734_bind))))))

theorem case7Row_ok_c19 (i : ℕ) (h1 : 711 ≤ i) (h2 : i < 735) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_19.getD (i - 711) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 723
    (Packed53.rangeSplit 717
      (Packed53.rangeSplit 714
        (Packed53.rangeSplit 712
          (Packed53.rangeOne case7Row_711_ok)
          (Packed53.rangeSplit 713
            (Packed53.rangeOne case7Row_712_ok)
            (Packed53.rangeOne case7Row_713_ok)))
        (Packed53.rangeSplit 715
          (Packed53.rangeOne case7Row_714_ok)
          (Packed53.rangeSplit 716
            (Packed53.rangeOne case7Row_715_ok)
            (Packed53.rangeOne case7Row_716_ok))))
      (Packed53.rangeSplit 720
        (Packed53.rangeSplit 718
          (Packed53.rangeOne case7Row_717_ok)
          (Packed53.rangeSplit 719
            (Packed53.rangeOne case7Row_718_ok)
            (Packed53.rangeOne case7Row_719_ok)))
        (Packed53.rangeSplit 721
          (Packed53.rangeOne case7Row_720_ok)
          (Packed53.rangeSplit 722
            (Packed53.rangeOne case7Row_721_ok)
            (Packed53.rangeOne case7Row_722_ok)))))
    (Packed53.rangeSplit 729
      (Packed53.rangeSplit 726
        (Packed53.rangeSplit 724
          (Packed53.rangeOne case7Row_723_ok)
          (Packed53.rangeSplit 725
            (Packed53.rangeOne case7Row_724_ok)
            (Packed53.rangeOne case7Row_725_ok)))
        (Packed53.rangeSplit 727
          (Packed53.rangeOne case7Row_726_ok)
          (Packed53.rangeSplit 728
            (Packed53.rangeOne case7Row_727_ok)
            (Packed53.rangeOne case7Row_728_ok))))
      (Packed53.rangeSplit 732
        (Packed53.rangeSplit 730
          (Packed53.rangeOne case7Row_729_ok)
          (Packed53.rangeSplit 731
            (Packed53.rangeOne case7Row_730_ok)
            (Packed53.rangeOne case7Row_731_ok)))
        (Packed53.rangeSplit 733
          (Packed53.rangeOne case7Row_732_ok)
          (Packed53.rangeSplit 734
            (Packed53.rangeOne case7Row_733_ok)
            (Packed53.rangeOne case7Row_734_ok))))))

end Conjectures.Erdos.P931
