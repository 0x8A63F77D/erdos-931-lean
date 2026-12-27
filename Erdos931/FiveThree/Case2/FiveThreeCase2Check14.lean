module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case2.FiveThreeCase2NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case2MRow_820 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 820 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_820_bind : case2MRow_820 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 820 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_820_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 820 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_820_ok : checkLimbsB 32 4294967296 1009 1050 820 0 (spComb 0 case2MRow_820 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_821 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 821 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_821_bind : case2MRow_821 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 821 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_821_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 821 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_821_ok : checkLimbsB 32 4294967296 1009 1050 821 0 (spComb 0 case2MRow_821 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_822 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 822 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_822_bind : case2MRow_822 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 822 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_822_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 822 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_822_ok : checkLimbsB 32 4294967296 1009 1050 822 0 (spComb 0 case2MRow_822 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_823 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 823 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_823_bind : case2MRow_823 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 823 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_823_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 823 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_823_ok : checkLimbsB 32 4294967296 1009 1050 823 0 (spComb 0 case2MRow_823 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_824 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 824 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_824_bind : case2MRow_824 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 824 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_824_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 824 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_824_ok : checkLimbsB 32 4294967296 1009 1050 824 0 (spComb 0 case2MRow_824 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_825 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 825 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_825_bind : case2MRow_825 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 825 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_825_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 825 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_825_ok : checkLimbsB 32 4294967296 1009 1050 825 0 (spComb 0 case2MRow_825 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_826 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 826 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_826_bind : case2MRow_826 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 826 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_826_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 826 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_826_ok : checkLimbsB 32 4294967296 1009 1050 826 0 (spComb 0 case2MRow_826 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_827 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 827 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_827_bind : case2MRow_827 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 827 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_827_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 827 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_827_ok : checkLimbsB 32 4294967296 1009 1050 827 0 (spComb 0 case2MRow_827 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_828 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 828 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_828_bind : case2MRow_828 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 828 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_828_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 828 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_828_ok : checkLimbsB 32 4294967296 1009 1050 828 0 (spComb 0 case2MRow_828 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_829 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 829 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_829_bind : case2MRow_829 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 829 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_829_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 829 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_829_ok : checkLimbsB 32 4294967296 1009 1050 829 0 (spComb 0 case2MRow_829 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_830 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 830 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_830_bind : case2MRow_830 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 830 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_830_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 830 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_830_ok : checkLimbsB 32 4294967296 1009 1050 830 0 (spComb 0 case2MRow_830 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_831 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 831 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_831_bind : case2MRow_831 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 831 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_831_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 831 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_831_ok : checkLimbsB 32 4294967296 1009 1050 831 0 (spComb 0 case2MRow_831 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_832 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 832 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_832_bind : case2MRow_832 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 832 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_832_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 832 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_832_ok : checkLimbsB 32 4294967296 1009 1050 832 0 (spComb 0 case2MRow_832 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_833 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 833 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_833_bind : case2MRow_833 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 833 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_833_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 833 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_833_ok : checkLimbsB 32 4294967296 1009 1050 833 0 (spComb 0 case2MRow_833 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_834 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 834 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_834_bind : case2MRow_834 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 834 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_834_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 834 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_834_ok : checkLimbsB 32 4294967296 1009 1050 834 0 (spComb 0 case2MRow_834 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_835 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 835 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_835_bind : case2MRow_835 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 835 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_835_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 835 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_835_ok : checkLimbsB 32 4294967296 1009 1050 835 0 (spComb 0 case2MRow_835 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_836 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 836 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_836_bind : case2MRow_836 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 836 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_836_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 836 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_836_ok : checkLimbsB 32 4294967296 1009 1050 836 0 (spComb 0 case2MRow_836 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_837 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 837 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_837_bind : case2MRow_837 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 837 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_837_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 837 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_837_ok : checkLimbsB 32 4294967296 1009 1050 837 0 (spComb 0 case2MRow_837 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_838 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 838 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_838_bind : case2MRow_838 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 838 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_838_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 838 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_838_ok : checkLimbsB 32 4294967296 1009 1050 838 0 (spComb 0 case2MRow_838 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_839 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 839 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_839_bind : case2MRow_839 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 839 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_839_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 839 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_839_ok : checkLimbsB 32 4294967296 1009 1050 839 0 (spComb 0 case2MRow_839 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_840 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 840 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_840_bind : case2MRow_840 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 840 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_840_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 840 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_840_ok : checkLimbsB 32 4294967296 1009 1050 840 0 (spComb 0 case2MRow_840 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_841 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 841 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_841_bind : case2MRow_841 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 841 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_841_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 841 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_841_ok : checkLimbsB 32 4294967296 1009 1050 841 0 (spComb 0 case2MRow_841 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_842 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 842 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_842_bind : case2MRow_842 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 842 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_842_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 842 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_842_ok : checkLimbsB 32 4294967296 1009 1050 842 0 (spComb 0 case2MRow_842 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_843 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 843 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_843_bind : case2MRow_843 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 843 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_843_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 843 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_843_ok : checkLimbsB 32 4294967296 1009 1050 843 0 (spComb 0 case2MRow_843 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_844 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 844 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_844_bind : case2MRow_844 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 844 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_844_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 844 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_844_ok : checkLimbsB 32 4294967296 1009 1050 844 0 (spComb 0 case2MRow_844 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_845 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 845 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_845_bind : case2MRow_845 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 845 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_845_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 845 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_845_ok : checkLimbsB 32 4294967296 1009 1050 845 0 (spComb 0 case2MRow_845 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_846 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 846 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_846_bind : case2MRow_846 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 846 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_846_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 846 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_846_ok : checkLimbsB 32 4294967296 1009 1050 846 0 (spComb 0 case2MRow_846 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_847 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 847 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_847_bind : case2MRow_847 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 847 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_847_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 847 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_847_ok : checkLimbsB 32 4294967296 1009 1050 847 0 (spComb 0 case2MRow_847 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_848 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 848 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_848_bind : case2MRow_848 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 848 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_848_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 848 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_848_ok : checkLimbsB 32 4294967296 1009 1050 848 0 (spComb 0 case2MRow_848 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_849 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 849 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_849_bind : case2MRow_849 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 849 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_849_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 849 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_849_ok : checkLimbsB 32 4294967296 1009 1050 849 0 (spComb 0 case2MRow_849 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_850 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 850 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_850_bind : case2MRow_850 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 850 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_850_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 850 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_850_ok : checkLimbsB 32 4294967296 1009 1050 850 0 (spComb 0 case2MRow_850 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_851 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 851 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_851_bind : case2MRow_851 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 851 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_851_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 851 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_851_ok : checkLimbsB 32 4294967296 1009 1050 851 0 (spComb 0 case2MRow_851 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_852 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 852 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_852_bind : case2MRow_852 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 852 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_852_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 852 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_852_ok : checkLimbsB 32 4294967296 1009 1050 852 0 (spComb 0 case2MRow_852 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_853 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 853 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_853_bind : case2MRow_853 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 853 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_853_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 853 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_853_ok : checkLimbsB 32 4294967296 1009 1050 853 0 (spComb 0 case2MRow_853 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_854 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 854 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_854_bind : case2MRow_854 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 854 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_854_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 854 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_854_ok : checkLimbsB 32 4294967296 1009 1050 854 0 (spComb 0 case2MRow_854 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_855 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 855 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_855_bind : case2MRow_855 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 855 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_855_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 855 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_855_ok : checkLimbsB 32 4294967296 1009 1050 855 0 (spComb 0 case2MRow_855 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_856 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 856 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_856_bind : case2MRow_856 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 856 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_856_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 856 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_856_ok : checkLimbsB 32 4294967296 1009 1050 856 0 (spComb 0 case2MRow_856 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_857 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 857 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_857_bind : case2MRow_857 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 857 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_857_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 857 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_857_ok : checkLimbsB 32 4294967296 1009 1050 857 0 (spComb 0 case2MRow_857 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_858 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 858 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_858_bind : case2MRow_858 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 858 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_858_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 858 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_858_ok : checkLimbsB 32 4294967296 1009 1050 858 0 (spComb 0 case2MRow_858 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_859 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 859 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_859_bind : case2MRow_859 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 859 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_859_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 859 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_859_ok : checkLimbsB 32 4294967296 1009 1050 859 0 (spComb 0 case2MRow_859 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_860 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 860 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_860_bind : case2MRow_860 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 860 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_860_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 860 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_860_ok : checkLimbsB 32 4294967296 1009 1050 860 0 (spComb 0 case2MRow_860 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_861 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 861 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_861_bind : case2MRow_861 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 861 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_861_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 861 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_861_ok : checkLimbsB 32 4294967296 1009 1050 861 0 (spComb 0 case2MRow_861 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_862 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 862 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_862_bind : case2MRow_862 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 862 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_862_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 862 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_862_ok : checkLimbsB 32 4294967296 1009 1050 862 0 (spComb 0 case2MRow_862 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_863 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 863 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_863_bind : case2MRow_863 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 863 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_863_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 863 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_863_ok : checkLimbsB 32 4294967296 1009 1050 863 0 (spComb 0 case2MRow_863 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_864 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 864 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_864_bind : case2MRow_864 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 864 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_864_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 864 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_864_ok : checkLimbsB 32 4294967296 1009 1050 864 0 (spComb 0 case2MRow_864 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_865 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 865 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_865_bind : case2MRow_865 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 865 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_865_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 865 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_865_ok : checkLimbsB 32 4294967296 1009 1050 865 0 (spComb 0 case2MRow_865 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_866 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 866 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_866_bind : case2MRow_866 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 866 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_866_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 866 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_866_ok : checkLimbsB 32 4294967296 1009 1050 866 0 (spComb 0 case2MRow_866 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_867 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 867 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_867_bind : case2MRow_867 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 867 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_867_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 867 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_867_ok : checkLimbsB 32 4294967296 1009 1050 867 0 (spComb 0 case2MRow_867 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_868 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 868 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_868_bind : case2MRow_868 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 868 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_868_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 868 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_868_ok : checkLimbsB 32 4294967296 1009 1050 868 0 (spComb 0 case2MRow_868 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_869 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 869 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_869_bind : case2MRow_869 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 869 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_869_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 869 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_869_ok : checkLimbsB 32 4294967296 1009 1050 869 0 (spComb 0 case2MRow_869 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_870 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 870 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_870_bind : case2MRow_870 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 870 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_870_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 870 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_870_ok : checkLimbsB 32 4294967296 1009 1050 870 0 (spComb 0 case2MRow_870 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_871 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 871 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_871_bind : case2MRow_871 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 871 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_871_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 871 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_871_ok : checkLimbsB 32 4294967296 1009 1050 871 0 (spComb 0 case2MRow_871 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_872 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 872 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_872_bind : case2MRow_872 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 872 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_872_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 872 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_872_ok : checkLimbsB 32 4294967296 1009 1050 872 0 (spComb 0 case2MRow_872 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_873 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 873 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_873_bind : case2MRow_873 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 873 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_873_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 873 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_873_ok : checkLimbsB 32 4294967296 1009 1050 873 0 (spComb 0 case2MRow_873 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_874 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 874 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_874_bind : case2MRow_874 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 874 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_874_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 874 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_874_ok : checkLimbsB 32 4294967296 1009 1050 874 0 (spComb 0 case2MRow_874 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_875 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 875 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_875_bind : case2MRow_875 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 875 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_875_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 875 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_875_ok : checkLimbsB 32 4294967296 1009 1050 875 0 (spComb 0 case2MRow_875 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_876 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 876 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_876_bind : case2MRow_876 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 876 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_876_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 876 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_876_ok : checkLimbsB 32 4294967296 1009 1050 876 0 (spComb 0 case2MRow_876 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_877 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 877 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_877_bind : case2MRow_877 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 877 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_877_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 877 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_877_ok : checkLimbsB 32 4294967296 1009 1050 877 0 (spComb 0 case2MRow_877 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_878 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 878 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_878_bind : case2MRow_878 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 878 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_878_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 878 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_878_ok : checkLimbsB 32 4294967296 1009 1050 878 0 (spComb 0 case2MRow_878 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_879 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 879 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_879_bind : case2MRow_879 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 879 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_879_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 879 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_879_ok : checkLimbsB 32 4294967296 1009 1050 879 0 (spComb 0 case2MRow_879 case2NPacked) = true := case2Product (by decide +kernel)

end Conjectures.Erdos.P931
