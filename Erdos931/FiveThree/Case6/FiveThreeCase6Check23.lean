module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_831 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 831 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_831_bind : case6MRow_831 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 831 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_831_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 831 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_831_ok : checkLimbsB 32 4294967296 1009 1601 831 0 (spComb 0 case6MRow_831 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_832 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 832 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_832_bind : case6MRow_832 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 832 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_832_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 832 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_832_ok : checkLimbsB 32 4294967296 1009 1601 832 0 (spComb 0 case6MRow_832 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_833 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 833 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_833_bind : case6MRow_833 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 833 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_833_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 833 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_833_ok : checkLimbsB 32 4294967296 1009 1601 833 0 (spComb 0 case6MRow_833 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_834 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 834 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_834_bind : case6MRow_834 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 834 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_834_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 834 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_834_ok : checkLimbsB 32 4294967296 1009 1601 834 0 (spComb 0 case6MRow_834 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_835 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 835 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_835_bind : case6MRow_835 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 835 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_835_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 835 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_835_ok : checkLimbsB 32 4294967296 1009 1601 835 0 (spComb 0 case6MRow_835 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_836 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 836 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_836_bind : case6MRow_836 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 836 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_836_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 836 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_836_ok : checkLimbsB 32 4294967296 1009 1601 836 0 (spComb 0 case6MRow_836 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_837 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 837 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_837_bind : case6MRow_837 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 837 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_837_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 837 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_837_ok : checkLimbsB 32 4294967296 1009 1601 837 0 (spComb 0 case6MRow_837 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_838 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 838 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_838_bind : case6MRow_838 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 838 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_838_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 838 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_838_ok : checkLimbsB 32 4294967296 1009 1601 838 0 (spComb 0 case6MRow_838 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_839 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 839 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_839_bind : case6MRow_839 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 839 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_839_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 839 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_839_ok : checkLimbsB 32 4294967296 1009 1601 839 0 (spComb 0 case6MRow_839 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_840 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 840 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_840_bind : case6MRow_840 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 840 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_840_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 840 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_840_ok : checkLimbsB 32 4294967296 1009 1601 840 0 (spComb 0 case6MRow_840 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_841 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 841 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_841_bind : case6MRow_841 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 841 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_841_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 841 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_841_ok : checkLimbsB 32 4294967296 1009 1601 841 0 (spComb 0 case6MRow_841 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_842 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 842 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_842_bind : case6MRow_842 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 842 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_842_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 842 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_842_ok : checkLimbsB 32 4294967296 1009 1601 842 0 (spComb 0 case6MRow_842 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_843 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 843 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_843_bind : case6MRow_843 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 843 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_843_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 843 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_843_ok : checkLimbsB 32 4294967296 1009 1601 843 0 (spComb 0 case6MRow_843 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_844 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 844 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_844_bind : case6MRow_844 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 844 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_844_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 844 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_844_ok : checkLimbsB 32 4294967296 1009 1601 844 0 (spComb 0 case6MRow_844 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_845 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 845 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_845_bind : case6MRow_845 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 845 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_845_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 845 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_845_ok : checkLimbsB 32 4294967296 1009 1601 845 0 (spComb 0 case6MRow_845 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_846 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 846 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_846_bind : case6MRow_846 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 846 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_846_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 846 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_846_ok : checkLimbsB 32 4294967296 1009 1601 846 0 (spComb 0 case6MRow_846 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_847 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 847 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_847_bind : case6MRow_847 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 847 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_847_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 847 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_847_ok : checkLimbsB 32 4294967296 1009 1601 847 0 (spComb 0 case6MRow_847 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_848 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 848 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_848_bind : case6MRow_848 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 848 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_848_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 848 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_848_ok : checkLimbsB 32 4294967296 1009 1601 848 0 (spComb 0 case6MRow_848 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_849 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 849 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_849_bind : case6MRow_849 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 849 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_849_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 849 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_849_ok : checkLimbsB 32 4294967296 1009 1601 849 0 (spComb 0 case6MRow_849 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_850 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 850 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_850_bind : case6MRow_850 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 850 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_850_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 850 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_850_ok : checkLimbsB 32 4294967296 1009 1601 850 0 (spComb 0 case6MRow_850 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_851 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 851 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_851_bind : case6MRow_851 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 851 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_851_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 851 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_851_ok : checkLimbsB 32 4294967296 1009 1601 851 0 (spComb 0 case6MRow_851 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_852 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 852 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_852_bind : case6MRow_852 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 852 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_852_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 852 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_852_ok : checkLimbsB 32 4294967296 1009 1601 852 0 (spComb 0 case6MRow_852 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_853 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 853 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_853_bind : case6MRow_853 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 853 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_853_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 853 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_853_ok : checkLimbsB 32 4294967296 1009 1601 853 0 (spComb 0 case6MRow_853 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_854 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 854 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_854_bind : case6MRow_854 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 854 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_854_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 854 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_854_ok : checkLimbsB 32 4294967296 1009 1601 854 0 (spComb 0 case6MRow_854 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_855 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 855 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_855_bind : case6MRow_855 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 855 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_855_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 855 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_855_ok : checkLimbsB 32 4294967296 1009 1601 855 0 (spComb 0 case6MRow_855 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_23 : List (List ℕ) := [
  case6MRow_831, case6MRow_832, case6MRow_833, case6MRow_834, case6MRow_835, case6MRow_836, case6MRow_837, case6MRow_838,
  case6MRow_839, case6MRow_840, case6MRow_841, case6MRow_842, case6MRow_843, case6MRow_844, case6MRow_845, case6MRow_846,
  case6MRow_847, case6MRow_848, case6MRow_849, case6MRow_850, case6MRow_851, case6MRow_852, case6MRow_853, case6MRow_854,
  case6MRow_855
]
theorem case6MRows_23_len : case6MRows_23.length = 25 := by simp only [case6MRows_23, List.length_cons, List.length_nil]

theorem case6NBound_c23 (i : ℕ) (h1 : 831 ≤ i) (h2 : i < 856) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 843
    (Packed53.rangeSplit 837
      (Packed53.rangeSplit 834
        (Packed53.rangeSplit 832
          (Packed53.rangeOne case6NBound_831_ok)
          (Packed53.rangeSplit 833
            (Packed53.rangeOne case6NBound_832_ok)
            (Packed53.rangeOne case6NBound_833_ok)))
        (Packed53.rangeSplit 835
          (Packed53.rangeOne case6NBound_834_ok)
          (Packed53.rangeSplit 836
            (Packed53.rangeOne case6NBound_835_ok)
            (Packed53.rangeOne case6NBound_836_ok))))
      (Packed53.rangeSplit 840
        (Packed53.rangeSplit 838
          (Packed53.rangeOne case6NBound_837_ok)
          (Packed53.rangeSplit 839
            (Packed53.rangeOne case6NBound_838_ok)
            (Packed53.rangeOne case6NBound_839_ok)))
        (Packed53.rangeSplit 841
          (Packed53.rangeOne case6NBound_840_ok)
          (Packed53.rangeSplit 842
            (Packed53.rangeOne case6NBound_841_ok)
            (Packed53.rangeOne case6NBound_842_ok)))))
    (Packed53.rangeSplit 849
      (Packed53.rangeSplit 846
        (Packed53.rangeSplit 844
          (Packed53.rangeOne case6NBound_843_ok)
          (Packed53.rangeSplit 845
            (Packed53.rangeOne case6NBound_844_ok)
            (Packed53.rangeOne case6NBound_845_ok)))
        (Packed53.rangeSplit 847
          (Packed53.rangeOne case6NBound_846_ok)
          (Packed53.rangeSplit 848
            (Packed53.rangeOne case6NBound_847_ok)
            (Packed53.rangeOne case6NBound_848_ok))))
      (Packed53.rangeSplit 852
        (Packed53.rangeSplit 850
          (Packed53.rangeOne case6NBound_849_ok)
          (Packed53.rangeSplit 851
            (Packed53.rangeOne case6NBound_850_ok)
            (Packed53.rangeOne case6NBound_851_ok)))
        (Packed53.rangeSplit 854
          (Packed53.rangeSplit 853
            (Packed53.rangeOne case6NBound_852_ok)
            (Packed53.rangeOne case6NBound_853_ok))
          (Packed53.rangeSplit 855
            (Packed53.rangeOne case6NBound_854_ok)
            (Packed53.rangeOne case6NBound_855_ok))))))

theorem case6MRow_bind_c23 (i : ℕ) (h1 : 831 ≤ i) (h2 : i < 856) :
    case6MRows_23.getD (i - 831) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 843
    (Packed53.rangeSplit 837
      (Packed53.rangeSplit 834
        (Packed53.rangeSplit 832
          (Packed53.rangeOne case6MRow_831_bind)
          (Packed53.rangeSplit 833
            (Packed53.rangeOne case6MRow_832_bind)
            (Packed53.rangeOne case6MRow_833_bind)))
        (Packed53.rangeSplit 835
          (Packed53.rangeOne case6MRow_834_bind)
          (Packed53.rangeSplit 836
            (Packed53.rangeOne case6MRow_835_bind)
            (Packed53.rangeOne case6MRow_836_bind))))
      (Packed53.rangeSplit 840
        (Packed53.rangeSplit 838
          (Packed53.rangeOne case6MRow_837_bind)
          (Packed53.rangeSplit 839
            (Packed53.rangeOne case6MRow_838_bind)
            (Packed53.rangeOne case6MRow_839_bind)))
        (Packed53.rangeSplit 841
          (Packed53.rangeOne case6MRow_840_bind)
          (Packed53.rangeSplit 842
            (Packed53.rangeOne case6MRow_841_bind)
            (Packed53.rangeOne case6MRow_842_bind)))))
    (Packed53.rangeSplit 849
      (Packed53.rangeSplit 846
        (Packed53.rangeSplit 844
          (Packed53.rangeOne case6MRow_843_bind)
          (Packed53.rangeSplit 845
            (Packed53.rangeOne case6MRow_844_bind)
            (Packed53.rangeOne case6MRow_845_bind)))
        (Packed53.rangeSplit 847
          (Packed53.rangeOne case6MRow_846_bind)
          (Packed53.rangeSplit 848
            (Packed53.rangeOne case6MRow_847_bind)
            (Packed53.rangeOne case6MRow_848_bind))))
      (Packed53.rangeSplit 852
        (Packed53.rangeSplit 850
          (Packed53.rangeOne case6MRow_849_bind)
          (Packed53.rangeSplit 851
            (Packed53.rangeOne case6MRow_850_bind)
            (Packed53.rangeOne case6MRow_851_bind)))
        (Packed53.rangeSplit 854
          (Packed53.rangeSplit 853
            (Packed53.rangeOne case6MRow_852_bind)
            (Packed53.rangeOne case6MRow_853_bind))
          (Packed53.rangeSplit 855
            (Packed53.rangeOne case6MRow_854_bind)
            (Packed53.rangeOne case6MRow_855_bind))))))

theorem case6Row_ok_c23 (i : ℕ) (h1 : 831 ≤ i) (h2 : i < 856) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_23.getD (i - 831) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 843
    (Packed53.rangeSplit 837
      (Packed53.rangeSplit 834
        (Packed53.rangeSplit 832
          (Packed53.rangeOne case6Row_831_ok)
          (Packed53.rangeSplit 833
            (Packed53.rangeOne case6Row_832_ok)
            (Packed53.rangeOne case6Row_833_ok)))
        (Packed53.rangeSplit 835
          (Packed53.rangeOne case6Row_834_ok)
          (Packed53.rangeSplit 836
            (Packed53.rangeOne case6Row_835_ok)
            (Packed53.rangeOne case6Row_836_ok))))
      (Packed53.rangeSplit 840
        (Packed53.rangeSplit 838
          (Packed53.rangeOne case6Row_837_ok)
          (Packed53.rangeSplit 839
            (Packed53.rangeOne case6Row_838_ok)
            (Packed53.rangeOne case6Row_839_ok)))
        (Packed53.rangeSplit 841
          (Packed53.rangeOne case6Row_840_ok)
          (Packed53.rangeSplit 842
            (Packed53.rangeOne case6Row_841_ok)
            (Packed53.rangeOne case6Row_842_ok)))))
    (Packed53.rangeSplit 849
      (Packed53.rangeSplit 846
        (Packed53.rangeSplit 844
          (Packed53.rangeOne case6Row_843_ok)
          (Packed53.rangeSplit 845
            (Packed53.rangeOne case6Row_844_ok)
            (Packed53.rangeOne case6Row_845_ok)))
        (Packed53.rangeSplit 847
          (Packed53.rangeOne case6Row_846_ok)
          (Packed53.rangeSplit 848
            (Packed53.rangeOne case6Row_847_ok)
            (Packed53.rangeOne case6Row_848_ok))))
      (Packed53.rangeSplit 852
        (Packed53.rangeSplit 850
          (Packed53.rangeOne case6Row_849_ok)
          (Packed53.rangeSplit 851
            (Packed53.rangeOne case6Row_850_ok)
            (Packed53.rangeOne case6Row_851_ok)))
        (Packed53.rangeSplit 854
          (Packed53.rangeSplit 853
            (Packed53.rangeOne case6Row_852_ok)
            (Packed53.rangeOne case6Row_853_ok))
          (Packed53.rangeSplit 855
            (Packed53.rangeOne case6Row_854_ok)
            (Packed53.rangeOne case6Row_855_ok))))))

end Conjectures.Erdos.P931
