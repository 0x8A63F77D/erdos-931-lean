module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_713 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 713 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_713_bind : case6MRow_713 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 713 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_713_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 713 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_713_ok : checkLimbsB 32 4294967296 1009 1601 713 0 (spComb 0 case6MRow_713 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_714 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 714 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_714_bind : case6MRow_714 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 714 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_714_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 714 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_714_ok : checkLimbsB 32 4294967296 1009 1601 714 0 (spComb 0 case6MRow_714 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_715 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 715 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_715_bind : case6MRow_715 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 715 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_715_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 715 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_715_ok : checkLimbsB 32 4294967296 1009 1601 715 0 (spComb 0 case6MRow_715 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_716 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 716 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_716_bind : case6MRow_716 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 716 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_716_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 716 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_716_ok : checkLimbsB 32 4294967296 1009 1601 716 0 (spComb 0 case6MRow_716 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_717 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 717 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_717_bind : case6MRow_717 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 717 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_717_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 717 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_717_ok : checkLimbsB 32 4294967296 1009 1601 717 0 (spComb 0 case6MRow_717 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_718 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 718 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_718_bind : case6MRow_718 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 718 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_718_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 718 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_718_ok : checkLimbsB 32 4294967296 1009 1601 718 0 (spComb 0 case6MRow_718 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_719 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 719 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_719_bind : case6MRow_719 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 719 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_719_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 719 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_719_ok : checkLimbsB 32 4294967296 1009 1601 719 0 (spComb 0 case6MRow_719 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_720 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 720 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_720_bind : case6MRow_720 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 720 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_720_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 720 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_720_ok : checkLimbsB 32 4294967296 1009 1601 720 0 (spComb 0 case6MRow_720 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_721 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 721 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_721_bind : case6MRow_721 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 721 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_721_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 721 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_721_ok : checkLimbsB 32 4294967296 1009 1601 721 0 (spComb 0 case6MRow_721 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_722 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 722 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_722_bind : case6MRow_722 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 722 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_722_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 722 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_722_ok : checkLimbsB 32 4294967296 1009 1601 722 0 (spComb 0 case6MRow_722 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_723 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 723 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_723_bind : case6MRow_723 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 723 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_723_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 723 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_723_ok : checkLimbsB 32 4294967296 1009 1601 723 0 (spComb 0 case6MRow_723 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_724 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 724 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_724_bind : case6MRow_724 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 724 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_724_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 724 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_724_ok : checkLimbsB 32 4294967296 1009 1601 724 0 (spComb 0 case6MRow_724 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_725 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 725 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_725_bind : case6MRow_725 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 725 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_725_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 725 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_725_ok : checkLimbsB 32 4294967296 1009 1601 725 0 (spComb 0 case6MRow_725 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_726 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 726 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_726_bind : case6MRow_726 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 726 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_726_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 726 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_726_ok : checkLimbsB 32 4294967296 1009 1601 726 0 (spComb 0 case6MRow_726 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_727 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 727 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_727_bind : case6MRow_727 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 727 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_727_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 727 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_727_ok : checkLimbsB 32 4294967296 1009 1601 727 0 (spComb 0 case6MRow_727 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_728 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 728 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_728_bind : case6MRow_728 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 728 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_728_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 728 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_728_ok : checkLimbsB 32 4294967296 1009 1601 728 0 (spComb 0 case6MRow_728 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_729 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 729 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_729_bind : case6MRow_729 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 729 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_729_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 729 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_729_ok : checkLimbsB 32 4294967296 1009 1601 729 0 (spComb 0 case6MRow_729 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_730 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 730 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_730_bind : case6MRow_730 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 730 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_730_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 730 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_730_ok : checkLimbsB 32 4294967296 1009 1601 730 0 (spComb 0 case6MRow_730 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_731 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 731 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_731_bind : case6MRow_731 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 731 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_731_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 731 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_731_ok : checkLimbsB 32 4294967296 1009 1601 731 0 (spComb 0 case6MRow_731 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_732 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 732 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_732_bind : case6MRow_732 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 732 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_732_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 732 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_732_ok : checkLimbsB 32 4294967296 1009 1601 732 0 (spComb 0 case6MRow_732 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_733 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 733 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_733_bind : case6MRow_733 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 733 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_733_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 733 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_733_ok : checkLimbsB 32 4294967296 1009 1601 733 0 (spComb 0 case6MRow_733 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_734 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 734 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_734_bind : case6MRow_734 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 734 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_734_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 734 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_734_ok : checkLimbsB 32 4294967296 1009 1601 734 0 (spComb 0 case6MRow_734 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_735 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 735 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_735_bind : case6MRow_735 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 735 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_735_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 735 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_735_ok : checkLimbsB 32 4294967296 1009 1601 735 0 (spComb 0 case6MRow_735 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_736 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 736 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_736_bind : case6MRow_736 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 736 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_736_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 736 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_736_ok : checkLimbsB 32 4294967296 1009 1601 736 0 (spComb 0 case6MRow_736 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_19 : List (List ℕ) := [
  case6MRow_713, case6MRow_714, case6MRow_715, case6MRow_716, case6MRow_717, case6MRow_718, case6MRow_719, case6MRow_720,
  case6MRow_721, case6MRow_722, case6MRow_723, case6MRow_724, case6MRow_725, case6MRow_726, case6MRow_727, case6MRow_728,
  case6MRow_729, case6MRow_730, case6MRow_731, case6MRow_732, case6MRow_733, case6MRow_734, case6MRow_735, case6MRow_736
]
theorem case6MRows_19_len : case6MRows_19.length = 24 := by simp only [case6MRows_19, List.length_cons, List.length_nil]

theorem case6NBound_c19 (i : ℕ) (h1 : 713 ≤ i) (h2 : i < 737) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 725
    (Packed53.rangeSplit 719
      (Packed53.rangeSplit 716
        (Packed53.rangeSplit 714
          (Packed53.rangeOne case6NBound_713_ok)
          (Packed53.rangeSplit 715
            (Packed53.rangeOne case6NBound_714_ok)
            (Packed53.rangeOne case6NBound_715_ok)))
        (Packed53.rangeSplit 717
          (Packed53.rangeOne case6NBound_716_ok)
          (Packed53.rangeSplit 718
            (Packed53.rangeOne case6NBound_717_ok)
            (Packed53.rangeOne case6NBound_718_ok))))
      (Packed53.rangeSplit 722
        (Packed53.rangeSplit 720
          (Packed53.rangeOne case6NBound_719_ok)
          (Packed53.rangeSplit 721
            (Packed53.rangeOne case6NBound_720_ok)
            (Packed53.rangeOne case6NBound_721_ok)))
        (Packed53.rangeSplit 723
          (Packed53.rangeOne case6NBound_722_ok)
          (Packed53.rangeSplit 724
            (Packed53.rangeOne case6NBound_723_ok)
            (Packed53.rangeOne case6NBound_724_ok)))))
    (Packed53.rangeSplit 731
      (Packed53.rangeSplit 728
        (Packed53.rangeSplit 726
          (Packed53.rangeOne case6NBound_725_ok)
          (Packed53.rangeSplit 727
            (Packed53.rangeOne case6NBound_726_ok)
            (Packed53.rangeOne case6NBound_727_ok)))
        (Packed53.rangeSplit 729
          (Packed53.rangeOne case6NBound_728_ok)
          (Packed53.rangeSplit 730
            (Packed53.rangeOne case6NBound_729_ok)
            (Packed53.rangeOne case6NBound_730_ok))))
      (Packed53.rangeSplit 734
        (Packed53.rangeSplit 732
          (Packed53.rangeOne case6NBound_731_ok)
          (Packed53.rangeSplit 733
            (Packed53.rangeOne case6NBound_732_ok)
            (Packed53.rangeOne case6NBound_733_ok)))
        (Packed53.rangeSplit 735
          (Packed53.rangeOne case6NBound_734_ok)
          (Packed53.rangeSplit 736
            (Packed53.rangeOne case6NBound_735_ok)
            (Packed53.rangeOne case6NBound_736_ok))))))

theorem case6MRow_bind_c19 (i : ℕ) (h1 : 713 ≤ i) (h2 : i < 737) :
    case6MRows_19.getD (i - 713) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 725
    (Packed53.rangeSplit 719
      (Packed53.rangeSplit 716
        (Packed53.rangeSplit 714
          (Packed53.rangeOne case6MRow_713_bind)
          (Packed53.rangeSplit 715
            (Packed53.rangeOne case6MRow_714_bind)
            (Packed53.rangeOne case6MRow_715_bind)))
        (Packed53.rangeSplit 717
          (Packed53.rangeOne case6MRow_716_bind)
          (Packed53.rangeSplit 718
            (Packed53.rangeOne case6MRow_717_bind)
            (Packed53.rangeOne case6MRow_718_bind))))
      (Packed53.rangeSplit 722
        (Packed53.rangeSplit 720
          (Packed53.rangeOne case6MRow_719_bind)
          (Packed53.rangeSplit 721
            (Packed53.rangeOne case6MRow_720_bind)
            (Packed53.rangeOne case6MRow_721_bind)))
        (Packed53.rangeSplit 723
          (Packed53.rangeOne case6MRow_722_bind)
          (Packed53.rangeSplit 724
            (Packed53.rangeOne case6MRow_723_bind)
            (Packed53.rangeOne case6MRow_724_bind)))))
    (Packed53.rangeSplit 731
      (Packed53.rangeSplit 728
        (Packed53.rangeSplit 726
          (Packed53.rangeOne case6MRow_725_bind)
          (Packed53.rangeSplit 727
            (Packed53.rangeOne case6MRow_726_bind)
            (Packed53.rangeOne case6MRow_727_bind)))
        (Packed53.rangeSplit 729
          (Packed53.rangeOne case6MRow_728_bind)
          (Packed53.rangeSplit 730
            (Packed53.rangeOne case6MRow_729_bind)
            (Packed53.rangeOne case6MRow_730_bind))))
      (Packed53.rangeSplit 734
        (Packed53.rangeSplit 732
          (Packed53.rangeOne case6MRow_731_bind)
          (Packed53.rangeSplit 733
            (Packed53.rangeOne case6MRow_732_bind)
            (Packed53.rangeOne case6MRow_733_bind)))
        (Packed53.rangeSplit 735
          (Packed53.rangeOne case6MRow_734_bind)
          (Packed53.rangeSplit 736
            (Packed53.rangeOne case6MRow_735_bind)
            (Packed53.rangeOne case6MRow_736_bind))))))

theorem case6Row_ok_c19 (i : ℕ) (h1 : 713 ≤ i) (h2 : i < 737) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_19.getD (i - 713) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 725
    (Packed53.rangeSplit 719
      (Packed53.rangeSplit 716
        (Packed53.rangeSplit 714
          (Packed53.rangeOne case6Row_713_ok)
          (Packed53.rangeSplit 715
            (Packed53.rangeOne case6Row_714_ok)
            (Packed53.rangeOne case6Row_715_ok)))
        (Packed53.rangeSplit 717
          (Packed53.rangeOne case6Row_716_ok)
          (Packed53.rangeSplit 718
            (Packed53.rangeOne case6Row_717_ok)
            (Packed53.rangeOne case6Row_718_ok))))
      (Packed53.rangeSplit 722
        (Packed53.rangeSplit 720
          (Packed53.rangeOne case6Row_719_ok)
          (Packed53.rangeSplit 721
            (Packed53.rangeOne case6Row_720_ok)
            (Packed53.rangeOne case6Row_721_ok)))
        (Packed53.rangeSplit 723
          (Packed53.rangeOne case6Row_722_ok)
          (Packed53.rangeSplit 724
            (Packed53.rangeOne case6Row_723_ok)
            (Packed53.rangeOne case6Row_724_ok)))))
    (Packed53.rangeSplit 731
      (Packed53.rangeSplit 728
        (Packed53.rangeSplit 726
          (Packed53.rangeOne case6Row_725_ok)
          (Packed53.rangeSplit 727
            (Packed53.rangeOne case6Row_726_ok)
            (Packed53.rangeOne case6Row_727_ok)))
        (Packed53.rangeSplit 729
          (Packed53.rangeOne case6Row_728_ok)
          (Packed53.rangeSplit 730
            (Packed53.rangeOne case6Row_729_ok)
            (Packed53.rangeOne case6Row_730_ok))))
      (Packed53.rangeSplit 734
        (Packed53.rangeSplit 732
          (Packed53.rangeOne case6Row_731_ok)
          (Packed53.rangeSplit 733
            (Packed53.rangeOne case6Row_732_ok)
            (Packed53.rangeOne case6Row_733_ok)))
        (Packed53.rangeSplit 735
          (Packed53.rangeOne case6Row_734_ok)
          (Packed53.rangeSplit 736
            (Packed53.rangeOne case6Row_735_ok)
            (Packed53.rangeOne case6Row_736_ok))))))

end Conjectures.Erdos.P931
