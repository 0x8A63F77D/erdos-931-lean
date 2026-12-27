module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_820 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 820 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_820_bind : case4MRow_820 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 820 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_820_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 820 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_820_ok : checkLimbsB 32 4294967296 1009 1664 820 0 (spComb 0 case4MRow_820 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_821 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 821 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_821_bind : case4MRow_821 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 821 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_821_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 821 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_821_ok : checkLimbsB 32 4294967296 1009 1664 821 0 (spComb 0 case4MRow_821 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_822 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 822 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_822_bind : case4MRow_822 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 822 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_822_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 822 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_822_ok : checkLimbsB 32 4294967296 1009 1664 822 0 (spComb 0 case4MRow_822 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_823 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 823 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_823_bind : case4MRow_823 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 823 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_823_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 823 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_823_ok : checkLimbsB 32 4294967296 1009 1664 823 0 (spComb 0 case4MRow_823 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_824 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 824 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_824_bind : case4MRow_824 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 824 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_824_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 824 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_824_ok : checkLimbsB 32 4294967296 1009 1664 824 0 (spComb 0 case4MRow_824 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_825 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 825 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_825_bind : case4MRow_825 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 825 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_825_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 825 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_825_ok : checkLimbsB 32 4294967296 1009 1664 825 0 (spComb 0 case4MRow_825 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_826 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 826 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_826_bind : case4MRow_826 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 826 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_826_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 826 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_826_ok : checkLimbsB 32 4294967296 1009 1664 826 0 (spComb 0 case4MRow_826 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_827 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 827 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_827_bind : case4MRow_827 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 827 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_827_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 827 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_827_ok : checkLimbsB 32 4294967296 1009 1664 827 0 (spComb 0 case4MRow_827 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_828 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 828 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_828_bind : case4MRow_828 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 828 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_828_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 828 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_828_ok : checkLimbsB 32 4294967296 1009 1664 828 0 (spComb 0 case4MRow_828 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_829 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 829 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_829_bind : case4MRow_829 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 829 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_829_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 829 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_829_ok : checkLimbsB 32 4294967296 1009 1664 829 0 (spComb 0 case4MRow_829 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_830 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 830 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_830_bind : case4MRow_830 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 830 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_830_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 830 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_830_ok : checkLimbsB 32 4294967296 1009 1664 830 0 (spComb 0 case4MRow_830 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_831 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 831 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_831_bind : case4MRow_831 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 831 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_831_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 831 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_831_ok : checkLimbsB 32 4294967296 1009 1664 831 0 (spComb 0 case4MRow_831 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_832 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 832 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_832_bind : case4MRow_832 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 832 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_832_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 832 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_832_ok : checkLimbsB 32 4294967296 1009 1664 832 0 (spComb 0 case4MRow_832 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_833 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 833 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_833_bind : case4MRow_833 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 833 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_833_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 833 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_833_ok : checkLimbsB 32 4294967296 1009 1664 833 0 (spComb 0 case4MRow_833 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_834 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 834 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_834_bind : case4MRow_834 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 834 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_834_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 834 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_834_ok : checkLimbsB 32 4294967296 1009 1664 834 0 (spComb 0 case4MRow_834 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_835 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 835 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_835_bind : case4MRow_835 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 835 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_835_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 835 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_835_ok : checkLimbsB 32 4294967296 1009 1664 835 0 (spComb 0 case4MRow_835 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_836 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 836 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_836_bind : case4MRow_836 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 836 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_836_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 836 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_836_ok : checkLimbsB 32 4294967296 1009 1664 836 0 (spComb 0 case4MRow_836 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_837 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 837 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_837_bind : case4MRow_837 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 837 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_837_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 837 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_837_ok : checkLimbsB 32 4294967296 1009 1664 837 0 (spComb 0 case4MRow_837 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_838 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 838 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_838_bind : case4MRow_838 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 838 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_838_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 838 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_838_ok : checkLimbsB 32 4294967296 1009 1664 838 0 (spComb 0 case4MRow_838 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_839 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 839 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_839_bind : case4MRow_839 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 839 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_839_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 839 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_839_ok : checkLimbsB 32 4294967296 1009 1664 839 0 (spComb 0 case4MRow_839 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_840 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 840 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_840_bind : case4MRow_840 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 840 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_840_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 840 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_840_ok : checkLimbsB 32 4294967296 1009 1664 840 0 (spComb 0 case4MRow_840 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_841 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 841 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_841_bind : case4MRow_841 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 841 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_841_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 841 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_841_ok : checkLimbsB 32 4294967296 1009 1664 841 0 (spComb 0 case4MRow_841 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_842 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 842 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_842_bind : case4MRow_842 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 842 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_842_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 842 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_842_ok : checkLimbsB 32 4294967296 1009 1664 842 0 (spComb 0 case4MRow_842 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_843 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 843 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_843_bind : case4MRow_843 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 843 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_843_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 843 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_843_ok : checkLimbsB 32 4294967296 1009 1664 843 0 (spComb 0 case4MRow_843 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_844 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 844 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_844_bind : case4MRow_844 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 844 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_844_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 844 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_844_ok : checkLimbsB 32 4294967296 1009 1664 844 0 (spComb 0 case4MRow_844 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_845 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 845 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_845_bind : case4MRow_845 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 845 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_845_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 845 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_845_ok : checkLimbsB 32 4294967296 1009 1664 845 0 (spComb 0 case4MRow_845 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_846 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 846 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_846_bind : case4MRow_846 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 846 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_846_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 846 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_846_ok : checkLimbsB 32 4294967296 1009 1664 846 0 (spComb 0 case4MRow_846 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_847 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 847 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_847_bind : case4MRow_847 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 847 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_847_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 847 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_847_ok : checkLimbsB 32 4294967296 1009 1664 847 0 (spComb 0 case4MRow_847 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_848 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 848 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_848_bind : case4MRow_848 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 848 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_848_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 848 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_848_ok : checkLimbsB 32 4294967296 1009 1664 848 0 (spComb 0 case4MRow_848 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_849 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 849 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_849_bind : case4MRow_849 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 849 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_849_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 849 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_849_ok : checkLimbsB 32 4294967296 1009 1664 849 0 (spComb 0 case4MRow_849 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_850 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 850 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_850_bind : case4MRow_850 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 850 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_850_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 850 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_850_ok : checkLimbsB 32 4294967296 1009 1664 850 0 (spComb 0 case4MRow_850 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_851 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 851 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_851_bind : case4MRow_851 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 851 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_851_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 851 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_851_ok : checkLimbsB 32 4294967296 1009 1664 851 0 (spComb 0 case4MRow_851 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_852 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 852 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_852_bind : case4MRow_852 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 852 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_852_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 852 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_852_ok : checkLimbsB 32 4294967296 1009 1664 852 0 (spComb 0 case4MRow_852 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_853 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 853 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_853_bind : case4MRow_853 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 853 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_853_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 853 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_853_ok : checkLimbsB 32 4294967296 1009 1664 853 0 (spComb 0 case4MRow_853 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_854 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 854 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_854_bind : case4MRow_854 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 854 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_854_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 854 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_854_ok : checkLimbsB 32 4294967296 1009 1664 854 0 (spComb 0 case4MRow_854 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_22 : List (List ℕ) := [
  case4MRow_820, case4MRow_821, case4MRow_822, case4MRow_823, case4MRow_824, case4MRow_825, case4MRow_826, case4MRow_827,
  case4MRow_828, case4MRow_829, case4MRow_830, case4MRow_831, case4MRow_832, case4MRow_833, case4MRow_834, case4MRow_835,
  case4MRow_836, case4MRow_837, case4MRow_838, case4MRow_839, case4MRow_840, case4MRow_841, case4MRow_842, case4MRow_843,
  case4MRow_844, case4MRow_845, case4MRow_846, case4MRow_847, case4MRow_848, case4MRow_849, case4MRow_850, case4MRow_851,
  case4MRow_852, case4MRow_853, case4MRow_854
]
theorem case4MRows_22_len : case4MRows_22.length = 35 := by simp only [case4MRows_22, List.length_cons, List.length_nil]

theorem case4NBound_c22 (i : ℕ) (h1 : 820 ≤ i) (h2 : i < 855) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 837
    (Packed53.rangeSplit 828
      (Packed53.rangeSplit 824
        (Packed53.rangeSplit 822
          (Packed53.rangeSplit 821
            (Packed53.rangeOne case4NBound_820_ok)
            (Packed53.rangeOne case4NBound_821_ok))
          (Packed53.rangeSplit 823
            (Packed53.rangeOne case4NBound_822_ok)
            (Packed53.rangeOne case4NBound_823_ok)))
        (Packed53.rangeSplit 826
          (Packed53.rangeSplit 825
            (Packed53.rangeOne case4NBound_824_ok)
            (Packed53.rangeOne case4NBound_825_ok))
          (Packed53.rangeSplit 827
            (Packed53.rangeOne case4NBound_826_ok)
            (Packed53.rangeOne case4NBound_827_ok))))
      (Packed53.rangeSplit 832
        (Packed53.rangeSplit 830
          (Packed53.rangeSplit 829
            (Packed53.rangeOne case4NBound_828_ok)
            (Packed53.rangeOne case4NBound_829_ok))
          (Packed53.rangeSplit 831
            (Packed53.rangeOne case4NBound_830_ok)
            (Packed53.rangeOne case4NBound_831_ok)))
        (Packed53.rangeSplit 834
          (Packed53.rangeSplit 833
            (Packed53.rangeOne case4NBound_832_ok)
            (Packed53.rangeOne case4NBound_833_ok))
          (Packed53.rangeSplit 835
            (Packed53.rangeOne case4NBound_834_ok)
            (Packed53.rangeSplit 836
              (Packed53.rangeOne case4NBound_835_ok)
              (Packed53.rangeOne case4NBound_836_ok))))))
    (Packed53.rangeSplit 846
      (Packed53.rangeSplit 841
        (Packed53.rangeSplit 839
          (Packed53.rangeSplit 838
            (Packed53.rangeOne case4NBound_837_ok)
            (Packed53.rangeOne case4NBound_838_ok))
          (Packed53.rangeSplit 840
            (Packed53.rangeOne case4NBound_839_ok)
            (Packed53.rangeOne case4NBound_840_ok)))
        (Packed53.rangeSplit 843
          (Packed53.rangeSplit 842
            (Packed53.rangeOne case4NBound_841_ok)
            (Packed53.rangeOne case4NBound_842_ok))
          (Packed53.rangeSplit 844
            (Packed53.rangeOne case4NBound_843_ok)
            (Packed53.rangeSplit 845
              (Packed53.rangeOne case4NBound_844_ok)
              (Packed53.rangeOne case4NBound_845_ok)))))
      (Packed53.rangeSplit 850
        (Packed53.rangeSplit 848
          (Packed53.rangeSplit 847
            (Packed53.rangeOne case4NBound_846_ok)
            (Packed53.rangeOne case4NBound_847_ok))
          (Packed53.rangeSplit 849
            (Packed53.rangeOne case4NBound_848_ok)
            (Packed53.rangeOne case4NBound_849_ok)))
        (Packed53.rangeSplit 852
          (Packed53.rangeSplit 851
            (Packed53.rangeOne case4NBound_850_ok)
            (Packed53.rangeOne case4NBound_851_ok))
          (Packed53.rangeSplit 853
            (Packed53.rangeOne case4NBound_852_ok)
            (Packed53.rangeSplit 854
              (Packed53.rangeOne case4NBound_853_ok)
              (Packed53.rangeOne case4NBound_854_ok)))))))

theorem case4MRow_bind_c22 (i : ℕ) (h1 : 820 ≤ i) (h2 : i < 855) :
    case4MRows_22.getD (i - 820) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 837
    (Packed53.rangeSplit 828
      (Packed53.rangeSplit 824
        (Packed53.rangeSplit 822
          (Packed53.rangeSplit 821
            (Packed53.rangeOne case4MRow_820_bind)
            (Packed53.rangeOne case4MRow_821_bind))
          (Packed53.rangeSplit 823
            (Packed53.rangeOne case4MRow_822_bind)
            (Packed53.rangeOne case4MRow_823_bind)))
        (Packed53.rangeSplit 826
          (Packed53.rangeSplit 825
            (Packed53.rangeOne case4MRow_824_bind)
            (Packed53.rangeOne case4MRow_825_bind))
          (Packed53.rangeSplit 827
            (Packed53.rangeOne case4MRow_826_bind)
            (Packed53.rangeOne case4MRow_827_bind))))
      (Packed53.rangeSplit 832
        (Packed53.rangeSplit 830
          (Packed53.rangeSplit 829
            (Packed53.rangeOne case4MRow_828_bind)
            (Packed53.rangeOne case4MRow_829_bind))
          (Packed53.rangeSplit 831
            (Packed53.rangeOne case4MRow_830_bind)
            (Packed53.rangeOne case4MRow_831_bind)))
        (Packed53.rangeSplit 834
          (Packed53.rangeSplit 833
            (Packed53.rangeOne case4MRow_832_bind)
            (Packed53.rangeOne case4MRow_833_bind))
          (Packed53.rangeSplit 835
            (Packed53.rangeOne case4MRow_834_bind)
            (Packed53.rangeSplit 836
              (Packed53.rangeOne case4MRow_835_bind)
              (Packed53.rangeOne case4MRow_836_bind))))))
    (Packed53.rangeSplit 846
      (Packed53.rangeSplit 841
        (Packed53.rangeSplit 839
          (Packed53.rangeSplit 838
            (Packed53.rangeOne case4MRow_837_bind)
            (Packed53.rangeOne case4MRow_838_bind))
          (Packed53.rangeSplit 840
            (Packed53.rangeOne case4MRow_839_bind)
            (Packed53.rangeOne case4MRow_840_bind)))
        (Packed53.rangeSplit 843
          (Packed53.rangeSplit 842
            (Packed53.rangeOne case4MRow_841_bind)
            (Packed53.rangeOne case4MRow_842_bind))
          (Packed53.rangeSplit 844
            (Packed53.rangeOne case4MRow_843_bind)
            (Packed53.rangeSplit 845
              (Packed53.rangeOne case4MRow_844_bind)
              (Packed53.rangeOne case4MRow_845_bind)))))
      (Packed53.rangeSplit 850
        (Packed53.rangeSplit 848
          (Packed53.rangeSplit 847
            (Packed53.rangeOne case4MRow_846_bind)
            (Packed53.rangeOne case4MRow_847_bind))
          (Packed53.rangeSplit 849
            (Packed53.rangeOne case4MRow_848_bind)
            (Packed53.rangeOne case4MRow_849_bind)))
        (Packed53.rangeSplit 852
          (Packed53.rangeSplit 851
            (Packed53.rangeOne case4MRow_850_bind)
            (Packed53.rangeOne case4MRow_851_bind))
          (Packed53.rangeSplit 853
            (Packed53.rangeOne case4MRow_852_bind)
            (Packed53.rangeSplit 854
              (Packed53.rangeOne case4MRow_853_bind)
              (Packed53.rangeOne case4MRow_854_bind)))))))

theorem case4Row_ok_c22 (i : ℕ) (h1 : 820 ≤ i) (h2 : i < 855) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_22.getD (i - 820) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 837
    (Packed53.rangeSplit 828
      (Packed53.rangeSplit 824
        (Packed53.rangeSplit 822
          (Packed53.rangeSplit 821
            (Packed53.rangeOne case4Row_820_ok)
            (Packed53.rangeOne case4Row_821_ok))
          (Packed53.rangeSplit 823
            (Packed53.rangeOne case4Row_822_ok)
            (Packed53.rangeOne case4Row_823_ok)))
        (Packed53.rangeSplit 826
          (Packed53.rangeSplit 825
            (Packed53.rangeOne case4Row_824_ok)
            (Packed53.rangeOne case4Row_825_ok))
          (Packed53.rangeSplit 827
            (Packed53.rangeOne case4Row_826_ok)
            (Packed53.rangeOne case4Row_827_ok))))
      (Packed53.rangeSplit 832
        (Packed53.rangeSplit 830
          (Packed53.rangeSplit 829
            (Packed53.rangeOne case4Row_828_ok)
            (Packed53.rangeOne case4Row_829_ok))
          (Packed53.rangeSplit 831
            (Packed53.rangeOne case4Row_830_ok)
            (Packed53.rangeOne case4Row_831_ok)))
        (Packed53.rangeSplit 834
          (Packed53.rangeSplit 833
            (Packed53.rangeOne case4Row_832_ok)
            (Packed53.rangeOne case4Row_833_ok))
          (Packed53.rangeSplit 835
            (Packed53.rangeOne case4Row_834_ok)
            (Packed53.rangeSplit 836
              (Packed53.rangeOne case4Row_835_ok)
              (Packed53.rangeOne case4Row_836_ok))))))
    (Packed53.rangeSplit 846
      (Packed53.rangeSplit 841
        (Packed53.rangeSplit 839
          (Packed53.rangeSplit 838
            (Packed53.rangeOne case4Row_837_ok)
            (Packed53.rangeOne case4Row_838_ok))
          (Packed53.rangeSplit 840
            (Packed53.rangeOne case4Row_839_ok)
            (Packed53.rangeOne case4Row_840_ok)))
        (Packed53.rangeSplit 843
          (Packed53.rangeSplit 842
            (Packed53.rangeOne case4Row_841_ok)
            (Packed53.rangeOne case4Row_842_ok))
          (Packed53.rangeSplit 844
            (Packed53.rangeOne case4Row_843_ok)
            (Packed53.rangeSplit 845
              (Packed53.rangeOne case4Row_844_ok)
              (Packed53.rangeOne case4Row_845_ok)))))
      (Packed53.rangeSplit 850
        (Packed53.rangeSplit 848
          (Packed53.rangeSplit 847
            (Packed53.rangeOne case4Row_846_ok)
            (Packed53.rangeOne case4Row_847_ok))
          (Packed53.rangeSplit 849
            (Packed53.rangeOne case4Row_848_ok)
            (Packed53.rangeOne case4Row_849_ok)))
        (Packed53.rangeSplit 852
          (Packed53.rangeSplit 851
            (Packed53.rangeOne case4Row_850_ok)
            (Packed53.rangeOne case4Row_851_ok))
          (Packed53.rangeSplit 853
            (Packed53.rangeOne case4Row_852_ok)
            (Packed53.rangeSplit 854
              (Packed53.rangeOne case4Row_853_ok)
              (Packed53.rangeOne case4Row_854_ok)))))))

end Conjectures.Erdos.P931
