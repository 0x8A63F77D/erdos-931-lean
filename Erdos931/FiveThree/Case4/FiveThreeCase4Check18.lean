module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_711 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 711 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_711_bind : case4MRow_711 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 711 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_711_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 711 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_711_ok : checkLimbsB 32 4294967296 1009 1664 711 0 (spComb 0 case4MRow_711 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_712 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 712 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_712_bind : case4MRow_712 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 712 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_712_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 712 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_712_ok : checkLimbsB 32 4294967296 1009 1664 712 0 (spComb 0 case4MRow_712 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_713 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 713 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_713_bind : case4MRow_713 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 713 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_713_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 713 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_713_ok : checkLimbsB 32 4294967296 1009 1664 713 0 (spComb 0 case4MRow_713 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_714 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 714 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_714_bind : case4MRow_714 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 714 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_714_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 714 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_714_ok : checkLimbsB 32 4294967296 1009 1664 714 0 (spComb 0 case4MRow_714 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_715 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 715 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_715_bind : case4MRow_715 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 715 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_715_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 715 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_715_ok : checkLimbsB 32 4294967296 1009 1664 715 0 (spComb 0 case4MRow_715 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_716 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 716 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_716_bind : case4MRow_716 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 716 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_716_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 716 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_716_ok : checkLimbsB 32 4294967296 1009 1664 716 0 (spComb 0 case4MRow_716 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_717 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 717 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_717_bind : case4MRow_717 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 717 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_717_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 717 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_717_ok : checkLimbsB 32 4294967296 1009 1664 717 0 (spComb 0 case4MRow_717 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_718 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 718 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_718_bind : case4MRow_718 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 718 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_718_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 718 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_718_ok : checkLimbsB 32 4294967296 1009 1664 718 0 (spComb 0 case4MRow_718 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_719 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 719 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_719_bind : case4MRow_719 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 719 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_719_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 719 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_719_ok : checkLimbsB 32 4294967296 1009 1664 719 0 (spComb 0 case4MRow_719 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_720 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 720 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_720_bind : case4MRow_720 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 720 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_720_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 720 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_720_ok : checkLimbsB 32 4294967296 1009 1664 720 0 (spComb 0 case4MRow_720 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_721 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 721 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_721_bind : case4MRow_721 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 721 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_721_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 721 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_721_ok : checkLimbsB 32 4294967296 1009 1664 721 0 (spComb 0 case4MRow_721 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_722 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 722 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_722_bind : case4MRow_722 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 722 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_722_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 722 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_722_ok : checkLimbsB 32 4294967296 1009 1664 722 0 (spComb 0 case4MRow_722 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_723 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 723 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_723_bind : case4MRow_723 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 723 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_723_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 723 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_723_ok : checkLimbsB 32 4294967296 1009 1664 723 0 (spComb 0 case4MRow_723 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_724 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 724 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_724_bind : case4MRow_724 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 724 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_724_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 724 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_724_ok : checkLimbsB 32 4294967296 1009 1664 724 0 (spComb 0 case4MRow_724 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_725 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 725 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_725_bind : case4MRow_725 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 725 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_725_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 725 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_725_ok : checkLimbsB 32 4294967296 1009 1664 725 0 (spComb 0 case4MRow_725 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_726 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 726 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_726_bind : case4MRow_726 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 726 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_726_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 726 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_726_ok : checkLimbsB 32 4294967296 1009 1664 726 0 (spComb 0 case4MRow_726 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_727 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 727 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_727_bind : case4MRow_727 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 727 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_727_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 727 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_727_ok : checkLimbsB 32 4294967296 1009 1664 727 0 (spComb 0 case4MRow_727 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_728 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 728 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_728_bind : case4MRow_728 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 728 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_728_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 728 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_728_ok : checkLimbsB 32 4294967296 1009 1664 728 0 (spComb 0 case4MRow_728 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_729 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 729 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_729_bind : case4MRow_729 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 729 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_729_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 729 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_729_ok : checkLimbsB 32 4294967296 1009 1664 729 0 (spComb 0 case4MRow_729 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_730 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 730 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_730_bind : case4MRow_730 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 730 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_730_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 730 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_730_ok : checkLimbsB 32 4294967296 1009 1664 730 0 (spComb 0 case4MRow_730 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_731 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 731 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_731_bind : case4MRow_731 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 731 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_731_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 731 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_731_ok : checkLimbsB 32 4294967296 1009 1664 731 0 (spComb 0 case4MRow_731 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_732 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 732 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_732_bind : case4MRow_732 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 732 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_732_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 732 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_732_ok : checkLimbsB 32 4294967296 1009 1664 732 0 (spComb 0 case4MRow_732 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_733 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 733 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_733_bind : case4MRow_733 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 733 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_733_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 733 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_733_ok : checkLimbsB 32 4294967296 1009 1664 733 0 (spComb 0 case4MRow_733 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_18 : List (List ℕ) := [
  case4MRow_711, case4MRow_712, case4MRow_713, case4MRow_714, case4MRow_715, case4MRow_716, case4MRow_717, case4MRow_718,
  case4MRow_719, case4MRow_720, case4MRow_721, case4MRow_722, case4MRow_723, case4MRow_724, case4MRow_725, case4MRow_726,
  case4MRow_727, case4MRow_728, case4MRow_729, case4MRow_730, case4MRow_731, case4MRow_732, case4MRow_733
]
theorem case4MRows_18_len : case4MRows_18.length = 23 := by simp only [case4MRows_18, List.length_cons, List.length_nil]

theorem case4NBound_c18 (i : ℕ) (h1 : 711 ≤ i) (h2 : i < 734) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 722
    (Packed53.rangeSplit 716
      (Packed53.rangeSplit 713
        (Packed53.rangeSplit 712
          (Packed53.rangeOne case4NBound_711_ok)
          (Packed53.rangeOne case4NBound_712_ok))
        (Packed53.rangeSplit 714
          (Packed53.rangeOne case4NBound_713_ok)
          (Packed53.rangeSplit 715
            (Packed53.rangeOne case4NBound_714_ok)
            (Packed53.rangeOne case4NBound_715_ok))))
      (Packed53.rangeSplit 719
        (Packed53.rangeSplit 717
          (Packed53.rangeOne case4NBound_716_ok)
          (Packed53.rangeSplit 718
            (Packed53.rangeOne case4NBound_717_ok)
            (Packed53.rangeOne case4NBound_718_ok)))
        (Packed53.rangeSplit 720
          (Packed53.rangeOne case4NBound_719_ok)
          (Packed53.rangeSplit 721
            (Packed53.rangeOne case4NBound_720_ok)
            (Packed53.rangeOne case4NBound_721_ok)))))
    (Packed53.rangeSplit 728
      (Packed53.rangeSplit 725
        (Packed53.rangeSplit 723
          (Packed53.rangeOne case4NBound_722_ok)
          (Packed53.rangeSplit 724
            (Packed53.rangeOne case4NBound_723_ok)
            (Packed53.rangeOne case4NBound_724_ok)))
        (Packed53.rangeSplit 726
          (Packed53.rangeOne case4NBound_725_ok)
          (Packed53.rangeSplit 727
            (Packed53.rangeOne case4NBound_726_ok)
            (Packed53.rangeOne case4NBound_727_ok))))
      (Packed53.rangeSplit 731
        (Packed53.rangeSplit 729
          (Packed53.rangeOne case4NBound_728_ok)
          (Packed53.rangeSplit 730
            (Packed53.rangeOne case4NBound_729_ok)
            (Packed53.rangeOne case4NBound_730_ok)))
        (Packed53.rangeSplit 732
          (Packed53.rangeOne case4NBound_731_ok)
          (Packed53.rangeSplit 733
            (Packed53.rangeOne case4NBound_732_ok)
            (Packed53.rangeOne case4NBound_733_ok))))))

theorem case4MRow_bind_c18 (i : ℕ) (h1 : 711 ≤ i) (h2 : i < 734) :
    case4MRows_18.getD (i - 711) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 722
    (Packed53.rangeSplit 716
      (Packed53.rangeSplit 713
        (Packed53.rangeSplit 712
          (Packed53.rangeOne case4MRow_711_bind)
          (Packed53.rangeOne case4MRow_712_bind))
        (Packed53.rangeSplit 714
          (Packed53.rangeOne case4MRow_713_bind)
          (Packed53.rangeSplit 715
            (Packed53.rangeOne case4MRow_714_bind)
            (Packed53.rangeOne case4MRow_715_bind))))
      (Packed53.rangeSplit 719
        (Packed53.rangeSplit 717
          (Packed53.rangeOne case4MRow_716_bind)
          (Packed53.rangeSplit 718
            (Packed53.rangeOne case4MRow_717_bind)
            (Packed53.rangeOne case4MRow_718_bind)))
        (Packed53.rangeSplit 720
          (Packed53.rangeOne case4MRow_719_bind)
          (Packed53.rangeSplit 721
            (Packed53.rangeOne case4MRow_720_bind)
            (Packed53.rangeOne case4MRow_721_bind)))))
    (Packed53.rangeSplit 728
      (Packed53.rangeSplit 725
        (Packed53.rangeSplit 723
          (Packed53.rangeOne case4MRow_722_bind)
          (Packed53.rangeSplit 724
            (Packed53.rangeOne case4MRow_723_bind)
            (Packed53.rangeOne case4MRow_724_bind)))
        (Packed53.rangeSplit 726
          (Packed53.rangeOne case4MRow_725_bind)
          (Packed53.rangeSplit 727
            (Packed53.rangeOne case4MRow_726_bind)
            (Packed53.rangeOne case4MRow_727_bind))))
      (Packed53.rangeSplit 731
        (Packed53.rangeSplit 729
          (Packed53.rangeOne case4MRow_728_bind)
          (Packed53.rangeSplit 730
            (Packed53.rangeOne case4MRow_729_bind)
            (Packed53.rangeOne case4MRow_730_bind)))
        (Packed53.rangeSplit 732
          (Packed53.rangeOne case4MRow_731_bind)
          (Packed53.rangeSplit 733
            (Packed53.rangeOne case4MRow_732_bind)
            (Packed53.rangeOne case4MRow_733_bind))))))

theorem case4Row_ok_c18 (i : ℕ) (h1 : 711 ≤ i) (h2 : i < 734) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_18.getD (i - 711) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 722
    (Packed53.rangeSplit 716
      (Packed53.rangeSplit 713
        (Packed53.rangeSplit 712
          (Packed53.rangeOne case4Row_711_ok)
          (Packed53.rangeOne case4Row_712_ok))
        (Packed53.rangeSplit 714
          (Packed53.rangeOne case4Row_713_ok)
          (Packed53.rangeSplit 715
            (Packed53.rangeOne case4Row_714_ok)
            (Packed53.rangeOne case4Row_715_ok))))
      (Packed53.rangeSplit 719
        (Packed53.rangeSplit 717
          (Packed53.rangeOne case4Row_716_ok)
          (Packed53.rangeSplit 718
            (Packed53.rangeOne case4Row_717_ok)
            (Packed53.rangeOne case4Row_718_ok)))
        (Packed53.rangeSplit 720
          (Packed53.rangeOne case4Row_719_ok)
          (Packed53.rangeSplit 721
            (Packed53.rangeOne case4Row_720_ok)
            (Packed53.rangeOne case4Row_721_ok)))))
    (Packed53.rangeSplit 728
      (Packed53.rangeSplit 725
        (Packed53.rangeSplit 723
          (Packed53.rangeOne case4Row_722_ok)
          (Packed53.rangeSplit 724
            (Packed53.rangeOne case4Row_723_ok)
            (Packed53.rangeOne case4Row_724_ok)))
        (Packed53.rangeSplit 726
          (Packed53.rangeOne case4Row_725_ok)
          (Packed53.rangeSplit 727
            (Packed53.rangeOne case4Row_726_ok)
            (Packed53.rangeOne case4Row_727_ok))))
      (Packed53.rangeSplit 731
        (Packed53.rangeSplit 729
          (Packed53.rangeOne case4Row_728_ok)
          (Packed53.rangeSplit 730
            (Packed53.rangeOne case4Row_729_ok)
            (Packed53.rangeOne case4Row_730_ok)))
        (Packed53.rangeSplit 732
          (Packed53.rangeOne case4Row_731_ok)
          (Packed53.rangeSplit 733
            (Packed53.rangeOne case4Row_732_ok)
            (Packed53.rangeOne case4Row_733_ok))))))

end Conjectures.Erdos.P931
