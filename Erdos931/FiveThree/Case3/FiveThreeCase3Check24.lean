module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_817 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 817 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_817_bind : case3MRow_817 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 817 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_817_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 817 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_817_ok : checkLimbsB 32 4294967296 1009 1649 817 0 (spComb 0 case3MRow_817 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_818 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 818 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_818_bind : case3MRow_818 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 818 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_818_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 818 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_818_ok : checkLimbsB 32 4294967296 1009 1649 818 0 (spComb 0 case3MRow_818 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_819 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 819 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_819_bind : case3MRow_819 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 819 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_819_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 819 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_819_ok : checkLimbsB 32 4294967296 1009 1649 819 0 (spComb 0 case3MRow_819 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_820 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 820 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_820_bind : case3MRow_820 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 820 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_820_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 820 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_820_ok : checkLimbsB 32 4294967296 1009 1649 820 0 (spComb 0 case3MRow_820 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_821 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 821 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_821_bind : case3MRow_821 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 821 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_821_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 821 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_821_ok : checkLimbsB 32 4294967296 1009 1649 821 0 (spComb 0 case3MRow_821 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_822 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 822 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_822_bind : case3MRow_822 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 822 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_822_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 822 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_822_ok : checkLimbsB 32 4294967296 1009 1649 822 0 (spComb 0 case3MRow_822 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_823 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 823 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_823_bind : case3MRow_823 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 823 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_823_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 823 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_823_ok : checkLimbsB 32 4294967296 1009 1649 823 0 (spComb 0 case3MRow_823 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_824 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 824 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_824_bind : case3MRow_824 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 824 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_824_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 824 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_824_ok : checkLimbsB 32 4294967296 1009 1649 824 0 (spComb 0 case3MRow_824 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_825 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 825 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_825_bind : case3MRow_825 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 825 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_825_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 825 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_825_ok : checkLimbsB 32 4294967296 1009 1649 825 0 (spComb 0 case3MRow_825 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_826 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 826 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_826_bind : case3MRow_826 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 826 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_826_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 826 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_826_ok : checkLimbsB 32 4294967296 1009 1649 826 0 (spComb 0 case3MRow_826 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_827 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 827 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_827_bind : case3MRow_827 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 827 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_827_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 827 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_827_ok : checkLimbsB 32 4294967296 1009 1649 827 0 (spComb 0 case3MRow_827 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_828 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 828 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_828_bind : case3MRow_828 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 828 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_828_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 828 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_828_ok : checkLimbsB 32 4294967296 1009 1649 828 0 (spComb 0 case3MRow_828 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_829 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 829 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_829_bind : case3MRow_829 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 829 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_829_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 829 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_829_ok : checkLimbsB 32 4294967296 1009 1649 829 0 (spComb 0 case3MRow_829 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_830 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 830 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_830_bind : case3MRow_830 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 830 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_830_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 830 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_830_ok : checkLimbsB 32 4294967296 1009 1649 830 0 (spComb 0 case3MRow_830 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_831 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 831 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_831_bind : case3MRow_831 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 831 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_831_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 831 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_831_ok : checkLimbsB 32 4294967296 1009 1649 831 0 (spComb 0 case3MRow_831 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_832 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 832 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_832_bind : case3MRow_832 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 832 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_832_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 832 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_832_ok : checkLimbsB 32 4294967296 1009 1649 832 0 (spComb 0 case3MRow_832 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_833 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 833 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_833_bind : case3MRow_833 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 833 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_833_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 833 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_833_ok : checkLimbsB 32 4294967296 1009 1649 833 0 (spComb 0 case3MRow_833 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_834 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 834 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_834_bind : case3MRow_834 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 834 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_834_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 834 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_834_ok : checkLimbsB 32 4294967296 1009 1649 834 0 (spComb 0 case3MRow_834 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_835 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 835 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_835_bind : case3MRow_835 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 835 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_835_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 835 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_835_ok : checkLimbsB 32 4294967296 1009 1649 835 0 (spComb 0 case3MRow_835 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_836 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 836 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_836_bind : case3MRow_836 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 836 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_836_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 836 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_836_ok : checkLimbsB 32 4294967296 1009 1649 836 0 (spComb 0 case3MRow_836 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_837 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 837 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_837_bind : case3MRow_837 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 837 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_837_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 837 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_837_ok : checkLimbsB 32 4294967296 1009 1649 837 0 (spComb 0 case3MRow_837 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_838 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 838 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_838_bind : case3MRow_838 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 838 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_838_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 838 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_838_ok : checkLimbsB 32 4294967296 1009 1649 838 0 (spComb 0 case3MRow_838 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_839 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 839 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_839_bind : case3MRow_839 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 839 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_839_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 839 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_839_ok : checkLimbsB 32 4294967296 1009 1649 839 0 (spComb 0 case3MRow_839 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_840 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 840 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_840_bind : case3MRow_840 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 840 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_840_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 840 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_840_ok : checkLimbsB 32 4294967296 1009 1649 840 0 (spComb 0 case3MRow_840 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_24 : List (List ℕ) := [
  case3MRow_817, case3MRow_818, case3MRow_819, case3MRow_820, case3MRow_821, case3MRow_822, case3MRow_823, case3MRow_824,
  case3MRow_825, case3MRow_826, case3MRow_827, case3MRow_828, case3MRow_829, case3MRow_830, case3MRow_831, case3MRow_832,
  case3MRow_833, case3MRow_834, case3MRow_835, case3MRow_836, case3MRow_837, case3MRow_838, case3MRow_839, case3MRow_840
]
theorem case3MRows_24_len : case3MRows_24.length = 24 := by simp only [case3MRows_24, List.length_cons, List.length_nil]

theorem case3NBound_c24 (i : ℕ) (h1 : 817 ≤ i) (h2 : i < 841) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 829
    (Packed53.rangeSplit 823
      (Packed53.rangeSplit 820
        (Packed53.rangeSplit 818
          (Packed53.rangeOne case3NBound_817_ok)
          (Packed53.rangeSplit 819
            (Packed53.rangeOne case3NBound_818_ok)
            (Packed53.rangeOne case3NBound_819_ok)))
        (Packed53.rangeSplit 821
          (Packed53.rangeOne case3NBound_820_ok)
          (Packed53.rangeSplit 822
            (Packed53.rangeOne case3NBound_821_ok)
            (Packed53.rangeOne case3NBound_822_ok))))
      (Packed53.rangeSplit 826
        (Packed53.rangeSplit 824
          (Packed53.rangeOne case3NBound_823_ok)
          (Packed53.rangeSplit 825
            (Packed53.rangeOne case3NBound_824_ok)
            (Packed53.rangeOne case3NBound_825_ok)))
        (Packed53.rangeSplit 827
          (Packed53.rangeOne case3NBound_826_ok)
          (Packed53.rangeSplit 828
            (Packed53.rangeOne case3NBound_827_ok)
            (Packed53.rangeOne case3NBound_828_ok)))))
    (Packed53.rangeSplit 835
      (Packed53.rangeSplit 832
        (Packed53.rangeSplit 830
          (Packed53.rangeOne case3NBound_829_ok)
          (Packed53.rangeSplit 831
            (Packed53.rangeOne case3NBound_830_ok)
            (Packed53.rangeOne case3NBound_831_ok)))
        (Packed53.rangeSplit 833
          (Packed53.rangeOne case3NBound_832_ok)
          (Packed53.rangeSplit 834
            (Packed53.rangeOne case3NBound_833_ok)
            (Packed53.rangeOne case3NBound_834_ok))))
      (Packed53.rangeSplit 838
        (Packed53.rangeSplit 836
          (Packed53.rangeOne case3NBound_835_ok)
          (Packed53.rangeSplit 837
            (Packed53.rangeOne case3NBound_836_ok)
            (Packed53.rangeOne case3NBound_837_ok)))
        (Packed53.rangeSplit 839
          (Packed53.rangeOne case3NBound_838_ok)
          (Packed53.rangeSplit 840
            (Packed53.rangeOne case3NBound_839_ok)
            (Packed53.rangeOne case3NBound_840_ok))))))

theorem case3MRow_bind_c24 (i : ℕ) (h1 : 817 ≤ i) (h2 : i < 841) :
    case3MRows_24.getD (i - 817) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 829
    (Packed53.rangeSplit 823
      (Packed53.rangeSplit 820
        (Packed53.rangeSplit 818
          (Packed53.rangeOne case3MRow_817_bind)
          (Packed53.rangeSplit 819
            (Packed53.rangeOne case3MRow_818_bind)
            (Packed53.rangeOne case3MRow_819_bind)))
        (Packed53.rangeSplit 821
          (Packed53.rangeOne case3MRow_820_bind)
          (Packed53.rangeSplit 822
            (Packed53.rangeOne case3MRow_821_bind)
            (Packed53.rangeOne case3MRow_822_bind))))
      (Packed53.rangeSplit 826
        (Packed53.rangeSplit 824
          (Packed53.rangeOne case3MRow_823_bind)
          (Packed53.rangeSplit 825
            (Packed53.rangeOne case3MRow_824_bind)
            (Packed53.rangeOne case3MRow_825_bind)))
        (Packed53.rangeSplit 827
          (Packed53.rangeOne case3MRow_826_bind)
          (Packed53.rangeSplit 828
            (Packed53.rangeOne case3MRow_827_bind)
            (Packed53.rangeOne case3MRow_828_bind)))))
    (Packed53.rangeSplit 835
      (Packed53.rangeSplit 832
        (Packed53.rangeSplit 830
          (Packed53.rangeOne case3MRow_829_bind)
          (Packed53.rangeSplit 831
            (Packed53.rangeOne case3MRow_830_bind)
            (Packed53.rangeOne case3MRow_831_bind)))
        (Packed53.rangeSplit 833
          (Packed53.rangeOne case3MRow_832_bind)
          (Packed53.rangeSplit 834
            (Packed53.rangeOne case3MRow_833_bind)
            (Packed53.rangeOne case3MRow_834_bind))))
      (Packed53.rangeSplit 838
        (Packed53.rangeSplit 836
          (Packed53.rangeOne case3MRow_835_bind)
          (Packed53.rangeSplit 837
            (Packed53.rangeOne case3MRow_836_bind)
            (Packed53.rangeOne case3MRow_837_bind)))
        (Packed53.rangeSplit 839
          (Packed53.rangeOne case3MRow_838_bind)
          (Packed53.rangeSplit 840
            (Packed53.rangeOne case3MRow_839_bind)
            (Packed53.rangeOne case3MRow_840_bind))))))

theorem case3Row_ok_c24 (i : ℕ) (h1 : 817 ≤ i) (h2 : i < 841) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_24.getD (i - 817) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 829
    (Packed53.rangeSplit 823
      (Packed53.rangeSplit 820
        (Packed53.rangeSplit 818
          (Packed53.rangeOne case3Row_817_ok)
          (Packed53.rangeSplit 819
            (Packed53.rangeOne case3Row_818_ok)
            (Packed53.rangeOne case3Row_819_ok)))
        (Packed53.rangeSplit 821
          (Packed53.rangeOne case3Row_820_ok)
          (Packed53.rangeSplit 822
            (Packed53.rangeOne case3Row_821_ok)
            (Packed53.rangeOne case3Row_822_ok))))
      (Packed53.rangeSplit 826
        (Packed53.rangeSplit 824
          (Packed53.rangeOne case3Row_823_ok)
          (Packed53.rangeSplit 825
            (Packed53.rangeOne case3Row_824_ok)
            (Packed53.rangeOne case3Row_825_ok)))
        (Packed53.rangeSplit 827
          (Packed53.rangeOne case3Row_826_ok)
          (Packed53.rangeSplit 828
            (Packed53.rangeOne case3Row_827_ok)
            (Packed53.rangeOne case3Row_828_ok)))))
    (Packed53.rangeSplit 835
      (Packed53.rangeSplit 832
        (Packed53.rangeSplit 830
          (Packed53.rangeOne case3Row_829_ok)
          (Packed53.rangeSplit 831
            (Packed53.rangeOne case3Row_830_ok)
            (Packed53.rangeOne case3Row_831_ok)))
        (Packed53.rangeSplit 833
          (Packed53.rangeOne case3Row_832_ok)
          (Packed53.rangeSplit 834
            (Packed53.rangeOne case3Row_833_ok)
            (Packed53.rangeOne case3Row_834_ok))))
      (Packed53.rangeSplit 838
        (Packed53.rangeSplit 836
          (Packed53.rangeOne case3Row_835_ok)
          (Packed53.rangeSplit 837
            (Packed53.rangeOne case3Row_836_ok)
            (Packed53.rangeOne case3Row_837_ok)))
        (Packed53.rangeSplit 839
          (Packed53.rangeOne case3Row_838_ok)
          (Packed53.rangeSplit 840
            (Packed53.rangeOne case3Row_839_ok)
            (Packed53.rangeOne case3Row_840_ok))))))

end Conjectures.Erdos.P931
