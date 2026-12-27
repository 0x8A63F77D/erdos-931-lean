module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_826 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 826 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_826_bind : case5MRow_826 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 826 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_826_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 826 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_826_ok : checkLimbsB 32 4294967296 1009 1397 826 0 (spComb 0 case5MRow_826 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_827 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 827 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_827_bind : case5MRow_827 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 827 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_827_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 827 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_827_ok : checkLimbsB 32 4294967296 1009 1397 827 0 (spComb 0 case5MRow_827 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_828 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 828 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_828_bind : case5MRow_828 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 828 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_828_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 828 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_828_ok : checkLimbsB 32 4294967296 1009 1397 828 0 (spComb 0 case5MRow_828 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_829 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 829 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_829_bind : case5MRow_829 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 829 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_829_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 829 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_829_ok : checkLimbsB 32 4294967296 1009 1397 829 0 (spComb 0 case5MRow_829 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_830 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 830 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_830_bind : case5MRow_830 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 830 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_830_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 830 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_830_ok : checkLimbsB 32 4294967296 1009 1397 830 0 (spComb 0 case5MRow_830 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_831 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 831 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_831_bind : case5MRow_831 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 831 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_831_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 831 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_831_ok : checkLimbsB 32 4294967296 1009 1397 831 0 (spComb 0 case5MRow_831 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_832 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 832 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_832_bind : case5MRow_832 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 832 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_832_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 832 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_832_ok : checkLimbsB 32 4294967296 1009 1397 832 0 (spComb 0 case5MRow_832 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_833 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 833 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_833_bind : case5MRow_833 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 833 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_833_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 833 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_833_ok : checkLimbsB 32 4294967296 1009 1397 833 0 (spComb 0 case5MRow_833 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_834 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 834 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_834_bind : case5MRow_834 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 834 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_834_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 834 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_834_ok : checkLimbsB 32 4294967296 1009 1397 834 0 (spComb 0 case5MRow_834 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_835 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 835 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_835_bind : case5MRow_835 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 835 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_835_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 835 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_835_ok : checkLimbsB 32 4294967296 1009 1397 835 0 (spComb 0 case5MRow_835 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_836 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 836 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_836_bind : case5MRow_836 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 836 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_836_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 836 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_836_ok : checkLimbsB 32 4294967296 1009 1397 836 0 (spComb 0 case5MRow_836 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_837 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 837 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_837_bind : case5MRow_837 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 837 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_837_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 837 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_837_ok : checkLimbsB 32 4294967296 1009 1397 837 0 (spComb 0 case5MRow_837 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_838 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 838 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_838_bind : case5MRow_838 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 838 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_838_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 838 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_838_ok : checkLimbsB 32 4294967296 1009 1397 838 0 (spComb 0 case5MRow_838 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_839 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 839 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_839_bind : case5MRow_839 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 839 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_839_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 839 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_839_ok : checkLimbsB 32 4294967296 1009 1397 839 0 (spComb 0 case5MRow_839 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_840 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 840 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_840_bind : case5MRow_840 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 840 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_840_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 840 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_840_ok : checkLimbsB 32 4294967296 1009 1397 840 0 (spComb 0 case5MRow_840 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_841 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 841 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_841_bind : case5MRow_841 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 841 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_841_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 841 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_841_ok : checkLimbsB 32 4294967296 1009 1397 841 0 (spComb 0 case5MRow_841 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_842 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 842 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_842_bind : case5MRow_842 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 842 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_842_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 842 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_842_ok : checkLimbsB 32 4294967296 1009 1397 842 0 (spComb 0 case5MRow_842 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_843 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 843 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_843_bind : case5MRow_843 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 843 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_843_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 843 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_843_ok : checkLimbsB 32 4294967296 1009 1397 843 0 (spComb 0 case5MRow_843 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_844 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 844 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_844_bind : case5MRow_844 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 844 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_844_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 844 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_844_ok : checkLimbsB 32 4294967296 1009 1397 844 0 (spComb 0 case5MRow_844 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_845 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 845 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_845_bind : case5MRow_845 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 845 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_845_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 845 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_845_ok : checkLimbsB 32 4294967296 1009 1397 845 0 (spComb 0 case5MRow_845 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_846 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 846 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_846_bind : case5MRow_846 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 846 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_846_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 846 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_846_ok : checkLimbsB 32 4294967296 1009 1397 846 0 (spComb 0 case5MRow_846 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_847 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 847 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_847_bind : case5MRow_847 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 847 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_847_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 847 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_847_ok : checkLimbsB 32 4294967296 1009 1397 847 0 (spComb 0 case5MRow_847 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_848 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 848 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_848_bind : case5MRow_848 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 848 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_848_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 848 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_848_ok : checkLimbsB 32 4294967296 1009 1397 848 0 (spComb 0 case5MRow_848 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_849 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 849 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_849_bind : case5MRow_849 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 849 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_849_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 849 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_849_ok : checkLimbsB 32 4294967296 1009 1397 849 0 (spComb 0 case5MRow_849 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_850 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 850 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_850_bind : case5MRow_850 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 850 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_850_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 850 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_850_ok : checkLimbsB 32 4294967296 1009 1397 850 0 (spComb 0 case5MRow_850 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_851 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 851 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_851_bind : case5MRow_851 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 851 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_851_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 851 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_851_ok : checkLimbsB 32 4294967296 1009 1397 851 0 (spComb 0 case5MRow_851 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_852 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 852 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_852_bind : case5MRow_852 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 852 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_852_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 852 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_852_ok : checkLimbsB 32 4294967296 1009 1397 852 0 (spComb 0 case5MRow_852 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_853 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 853 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_853_bind : case5MRow_853 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 853 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_853_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 853 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_853_ok : checkLimbsB 32 4294967296 1009 1397 853 0 (spComb 0 case5MRow_853 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_854 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 854 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_854_bind : case5MRow_854 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 854 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_854_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 854 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_854_ok : checkLimbsB 32 4294967296 1009 1397 854 0 (spComb 0 case5MRow_854 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_855 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 855 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_855_bind : case5MRow_855 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 855 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_855_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 855 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_855_ok : checkLimbsB 32 4294967296 1009 1397 855 0 (spComb 0 case5MRow_855 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_856 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 856 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_856_bind : case5MRow_856 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 856 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_856_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 856 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_856_ok : checkLimbsB 32 4294967296 1009 1397 856 0 (spComb 0 case5MRow_856 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_857 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 857 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_857_bind : case5MRow_857 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 857 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_857_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 857 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_857_ok : checkLimbsB 32 4294967296 1009 1397 857 0 (spComb 0 case5MRow_857 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_858 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 858 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_858_bind : case5MRow_858 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 858 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_858_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 858 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_858_ok : checkLimbsB 32 4294967296 1009 1397 858 0 (spComb 0 case5MRow_858 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_859 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 859 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_859_bind : case5MRow_859 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 859 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_859_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 859 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_859_ok : checkLimbsB 32 4294967296 1009 1397 859 0 (spComb 0 case5MRow_859 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_860 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 860 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_860_bind : case5MRow_860 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 860 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_860_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 860 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_860_ok : checkLimbsB 32 4294967296 1009 1397 860 0 (spComb 0 case5MRow_860 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_861 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 861 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_861_bind : case5MRow_861 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 861 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_861_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 861 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_861_ok : checkLimbsB 32 4294967296 1009 1397 861 0 (spComb 0 case5MRow_861 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_862 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 862 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_862_bind : case5MRow_862 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 862 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_862_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 862 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_862_ok : checkLimbsB 32 4294967296 1009 1397 862 0 (spComb 0 case5MRow_862 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_863 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 863 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_863_bind : case5MRow_863 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 863 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_863_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 863 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_863_ok : checkLimbsB 32 4294967296 1009 1397 863 0 (spComb 0 case5MRow_863 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_864 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 864 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_864_bind : case5MRow_864 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 864 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_864_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 864 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_864_ok : checkLimbsB 32 4294967296 1009 1397 864 0 (spComb 0 case5MRow_864 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_865 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 865 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_865_bind : case5MRow_865 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 865 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_865_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 865 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_865_ok : checkLimbsB 32 4294967296 1009 1397 865 0 (spComb 0 case5MRow_865 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_866 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 866 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_866_bind : case5MRow_866 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 866 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_866_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 866 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_866_ok : checkLimbsB 32 4294967296 1009 1397 866 0 (spComb 0 case5MRow_866 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_867 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 867 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_867_bind : case5MRow_867 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 867 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_867_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 867 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_867_ok : checkLimbsB 32 4294967296 1009 1397 867 0 (spComb 0 case5MRow_867 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_868 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 868 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_868_bind : case5MRow_868 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 868 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_868_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 868 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_868_ok : checkLimbsB 32 4294967296 1009 1397 868 0 (spComb 0 case5MRow_868 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_869 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 869 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_869_bind : case5MRow_869 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 869 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_869_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 869 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_869_ok : checkLimbsB 32 4294967296 1009 1397 869 0 (spComb 0 case5MRow_869 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_870 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 870 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_870_bind : case5MRow_870 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 870 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_870_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 870 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_870_ok : checkLimbsB 32 4294967296 1009 1397 870 0 (spComb 0 case5MRow_870 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_871 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 871 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_871_bind : case5MRow_871 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 871 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_871_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 871 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_871_ok : checkLimbsB 32 4294967296 1009 1397 871 0 (spComb 0 case5MRow_871 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_872 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 872 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_872_bind : case5MRow_872 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 872 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_872_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 872 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_872_ok : checkLimbsB 32 4294967296 1009 1397 872 0 (spComb 0 case5MRow_872 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_873 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 873 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_873_bind : case5MRow_873 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 873 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_873_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 873 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_873_ok : checkLimbsB 32 4294967296 1009 1397 873 0 (spComb 0 case5MRow_873 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_874 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 874 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_874_bind : case5MRow_874 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 874 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_874_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 874 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_874_ok : checkLimbsB 32 4294967296 1009 1397 874 0 (spComb 0 case5MRow_874 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_875 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 875 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_875_bind : case5MRow_875 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 875 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_875_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 875 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_875_ok : checkLimbsB 32 4294967296 1009 1397 875 0 (spComb 0 case5MRow_875 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_18 : List (List ℕ) := [
  case5MRow_826, case5MRow_827, case5MRow_828, case5MRow_829, case5MRow_830, case5MRow_831, case5MRow_832, case5MRow_833,
  case5MRow_834, case5MRow_835, case5MRow_836, case5MRow_837, case5MRow_838, case5MRow_839, case5MRow_840, case5MRow_841,
  case5MRow_842, case5MRow_843, case5MRow_844, case5MRow_845, case5MRow_846, case5MRow_847, case5MRow_848, case5MRow_849,
  case5MRow_850, case5MRow_851, case5MRow_852, case5MRow_853, case5MRow_854, case5MRow_855, case5MRow_856, case5MRow_857,
  case5MRow_858, case5MRow_859, case5MRow_860, case5MRow_861, case5MRow_862, case5MRow_863, case5MRow_864, case5MRow_865,
  case5MRow_866, case5MRow_867, case5MRow_868, case5MRow_869, case5MRow_870, case5MRow_871, case5MRow_872, case5MRow_873,
  case5MRow_874, case5MRow_875
]
theorem case5MRows_18_len : case5MRows_18.length = 50 := by simp only [case5MRows_18, List.length_cons, List.length_nil]

theorem case5NBound_c18 (i : ℕ) (h1 : 826 ≤ i) (h2 : i < 876) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 851
    (Packed53.rangeSplit 838
      (Packed53.rangeSplit 832
        (Packed53.rangeSplit 829
          (Packed53.rangeSplit 827
            (Packed53.rangeOne case5NBound_826_ok)
            (Packed53.rangeSplit 828
              (Packed53.rangeOne case5NBound_827_ok)
              (Packed53.rangeOne case5NBound_828_ok)))
          (Packed53.rangeSplit 830
            (Packed53.rangeOne case5NBound_829_ok)
            (Packed53.rangeSplit 831
              (Packed53.rangeOne case5NBound_830_ok)
              (Packed53.rangeOne case5NBound_831_ok))))
        (Packed53.rangeSplit 835
          (Packed53.rangeSplit 833
            (Packed53.rangeOne case5NBound_832_ok)
            (Packed53.rangeSplit 834
              (Packed53.rangeOne case5NBound_833_ok)
              (Packed53.rangeOne case5NBound_834_ok)))
          (Packed53.rangeSplit 836
            (Packed53.rangeOne case5NBound_835_ok)
            (Packed53.rangeSplit 837
              (Packed53.rangeOne case5NBound_836_ok)
              (Packed53.rangeOne case5NBound_837_ok)))))
      (Packed53.rangeSplit 844
        (Packed53.rangeSplit 841
          (Packed53.rangeSplit 839
            (Packed53.rangeOne case5NBound_838_ok)
            (Packed53.rangeSplit 840
              (Packed53.rangeOne case5NBound_839_ok)
              (Packed53.rangeOne case5NBound_840_ok)))
          (Packed53.rangeSplit 842
            (Packed53.rangeOne case5NBound_841_ok)
            (Packed53.rangeSplit 843
              (Packed53.rangeOne case5NBound_842_ok)
              (Packed53.rangeOne case5NBound_843_ok))))
        (Packed53.rangeSplit 847
          (Packed53.rangeSplit 845
            (Packed53.rangeOne case5NBound_844_ok)
            (Packed53.rangeSplit 846
              (Packed53.rangeOne case5NBound_845_ok)
              (Packed53.rangeOne case5NBound_846_ok)))
          (Packed53.rangeSplit 849
            (Packed53.rangeSplit 848
              (Packed53.rangeOne case5NBound_847_ok)
              (Packed53.rangeOne case5NBound_848_ok))
            (Packed53.rangeSplit 850
              (Packed53.rangeOne case5NBound_849_ok)
              (Packed53.rangeOne case5NBound_850_ok))))))
    (Packed53.rangeSplit 863
      (Packed53.rangeSplit 857
        (Packed53.rangeSplit 854
          (Packed53.rangeSplit 852
            (Packed53.rangeOne case5NBound_851_ok)
            (Packed53.rangeSplit 853
              (Packed53.rangeOne case5NBound_852_ok)
              (Packed53.rangeOne case5NBound_853_ok)))
          (Packed53.rangeSplit 855
            (Packed53.rangeOne case5NBound_854_ok)
            (Packed53.rangeSplit 856
              (Packed53.rangeOne case5NBound_855_ok)
              (Packed53.rangeOne case5NBound_856_ok))))
        (Packed53.rangeSplit 860
          (Packed53.rangeSplit 858
            (Packed53.rangeOne case5NBound_857_ok)
            (Packed53.rangeSplit 859
              (Packed53.rangeOne case5NBound_858_ok)
              (Packed53.rangeOne case5NBound_859_ok)))
          (Packed53.rangeSplit 861
            (Packed53.rangeOne case5NBound_860_ok)
            (Packed53.rangeSplit 862
              (Packed53.rangeOne case5NBound_861_ok)
              (Packed53.rangeOne case5NBound_862_ok)))))
      (Packed53.rangeSplit 869
        (Packed53.rangeSplit 866
          (Packed53.rangeSplit 864
            (Packed53.rangeOne case5NBound_863_ok)
            (Packed53.rangeSplit 865
              (Packed53.rangeOne case5NBound_864_ok)
              (Packed53.rangeOne case5NBound_865_ok)))
          (Packed53.rangeSplit 867
            (Packed53.rangeOne case5NBound_866_ok)
            (Packed53.rangeSplit 868
              (Packed53.rangeOne case5NBound_867_ok)
              (Packed53.rangeOne case5NBound_868_ok))))
        (Packed53.rangeSplit 872
          (Packed53.rangeSplit 870
            (Packed53.rangeOne case5NBound_869_ok)
            (Packed53.rangeSplit 871
              (Packed53.rangeOne case5NBound_870_ok)
              (Packed53.rangeOne case5NBound_871_ok)))
          (Packed53.rangeSplit 874
            (Packed53.rangeSplit 873
              (Packed53.rangeOne case5NBound_872_ok)
              (Packed53.rangeOne case5NBound_873_ok))
            (Packed53.rangeSplit 875
              (Packed53.rangeOne case5NBound_874_ok)
              (Packed53.rangeOne case5NBound_875_ok)))))))

theorem case5MRow_bind_c18 (i : ℕ) (h1 : 826 ≤ i) (h2 : i < 876) :
    case5MRows_18.getD (i - 826) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 851
    (Packed53.rangeSplit 838
      (Packed53.rangeSplit 832
        (Packed53.rangeSplit 829
          (Packed53.rangeSplit 827
            (Packed53.rangeOne case5MRow_826_bind)
            (Packed53.rangeSplit 828
              (Packed53.rangeOne case5MRow_827_bind)
              (Packed53.rangeOne case5MRow_828_bind)))
          (Packed53.rangeSplit 830
            (Packed53.rangeOne case5MRow_829_bind)
            (Packed53.rangeSplit 831
              (Packed53.rangeOne case5MRow_830_bind)
              (Packed53.rangeOne case5MRow_831_bind))))
        (Packed53.rangeSplit 835
          (Packed53.rangeSplit 833
            (Packed53.rangeOne case5MRow_832_bind)
            (Packed53.rangeSplit 834
              (Packed53.rangeOne case5MRow_833_bind)
              (Packed53.rangeOne case5MRow_834_bind)))
          (Packed53.rangeSplit 836
            (Packed53.rangeOne case5MRow_835_bind)
            (Packed53.rangeSplit 837
              (Packed53.rangeOne case5MRow_836_bind)
              (Packed53.rangeOne case5MRow_837_bind)))))
      (Packed53.rangeSplit 844
        (Packed53.rangeSplit 841
          (Packed53.rangeSplit 839
            (Packed53.rangeOne case5MRow_838_bind)
            (Packed53.rangeSplit 840
              (Packed53.rangeOne case5MRow_839_bind)
              (Packed53.rangeOne case5MRow_840_bind)))
          (Packed53.rangeSplit 842
            (Packed53.rangeOne case5MRow_841_bind)
            (Packed53.rangeSplit 843
              (Packed53.rangeOne case5MRow_842_bind)
              (Packed53.rangeOne case5MRow_843_bind))))
        (Packed53.rangeSplit 847
          (Packed53.rangeSplit 845
            (Packed53.rangeOne case5MRow_844_bind)
            (Packed53.rangeSplit 846
              (Packed53.rangeOne case5MRow_845_bind)
              (Packed53.rangeOne case5MRow_846_bind)))
          (Packed53.rangeSplit 849
            (Packed53.rangeSplit 848
              (Packed53.rangeOne case5MRow_847_bind)
              (Packed53.rangeOne case5MRow_848_bind))
            (Packed53.rangeSplit 850
              (Packed53.rangeOne case5MRow_849_bind)
              (Packed53.rangeOne case5MRow_850_bind))))))
    (Packed53.rangeSplit 863
      (Packed53.rangeSplit 857
        (Packed53.rangeSplit 854
          (Packed53.rangeSplit 852
            (Packed53.rangeOne case5MRow_851_bind)
            (Packed53.rangeSplit 853
              (Packed53.rangeOne case5MRow_852_bind)
              (Packed53.rangeOne case5MRow_853_bind)))
          (Packed53.rangeSplit 855
            (Packed53.rangeOne case5MRow_854_bind)
            (Packed53.rangeSplit 856
              (Packed53.rangeOne case5MRow_855_bind)
              (Packed53.rangeOne case5MRow_856_bind))))
        (Packed53.rangeSplit 860
          (Packed53.rangeSplit 858
            (Packed53.rangeOne case5MRow_857_bind)
            (Packed53.rangeSplit 859
              (Packed53.rangeOne case5MRow_858_bind)
              (Packed53.rangeOne case5MRow_859_bind)))
          (Packed53.rangeSplit 861
            (Packed53.rangeOne case5MRow_860_bind)
            (Packed53.rangeSplit 862
              (Packed53.rangeOne case5MRow_861_bind)
              (Packed53.rangeOne case5MRow_862_bind)))))
      (Packed53.rangeSplit 869
        (Packed53.rangeSplit 866
          (Packed53.rangeSplit 864
            (Packed53.rangeOne case5MRow_863_bind)
            (Packed53.rangeSplit 865
              (Packed53.rangeOne case5MRow_864_bind)
              (Packed53.rangeOne case5MRow_865_bind)))
          (Packed53.rangeSplit 867
            (Packed53.rangeOne case5MRow_866_bind)
            (Packed53.rangeSplit 868
              (Packed53.rangeOne case5MRow_867_bind)
              (Packed53.rangeOne case5MRow_868_bind))))
        (Packed53.rangeSplit 872
          (Packed53.rangeSplit 870
            (Packed53.rangeOne case5MRow_869_bind)
            (Packed53.rangeSplit 871
              (Packed53.rangeOne case5MRow_870_bind)
              (Packed53.rangeOne case5MRow_871_bind)))
          (Packed53.rangeSplit 874
            (Packed53.rangeSplit 873
              (Packed53.rangeOne case5MRow_872_bind)
              (Packed53.rangeOne case5MRow_873_bind))
            (Packed53.rangeSplit 875
              (Packed53.rangeOne case5MRow_874_bind)
              (Packed53.rangeOne case5MRow_875_bind)))))))

theorem case5Row_ok_c18 (i : ℕ) (h1 : 826 ≤ i) (h2 : i < 876) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_18.getD (i - 826) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 851
    (Packed53.rangeSplit 838
      (Packed53.rangeSplit 832
        (Packed53.rangeSplit 829
          (Packed53.rangeSplit 827
            (Packed53.rangeOne case5Row_826_ok)
            (Packed53.rangeSplit 828
              (Packed53.rangeOne case5Row_827_ok)
              (Packed53.rangeOne case5Row_828_ok)))
          (Packed53.rangeSplit 830
            (Packed53.rangeOne case5Row_829_ok)
            (Packed53.rangeSplit 831
              (Packed53.rangeOne case5Row_830_ok)
              (Packed53.rangeOne case5Row_831_ok))))
        (Packed53.rangeSplit 835
          (Packed53.rangeSplit 833
            (Packed53.rangeOne case5Row_832_ok)
            (Packed53.rangeSplit 834
              (Packed53.rangeOne case5Row_833_ok)
              (Packed53.rangeOne case5Row_834_ok)))
          (Packed53.rangeSplit 836
            (Packed53.rangeOne case5Row_835_ok)
            (Packed53.rangeSplit 837
              (Packed53.rangeOne case5Row_836_ok)
              (Packed53.rangeOne case5Row_837_ok)))))
      (Packed53.rangeSplit 844
        (Packed53.rangeSplit 841
          (Packed53.rangeSplit 839
            (Packed53.rangeOne case5Row_838_ok)
            (Packed53.rangeSplit 840
              (Packed53.rangeOne case5Row_839_ok)
              (Packed53.rangeOne case5Row_840_ok)))
          (Packed53.rangeSplit 842
            (Packed53.rangeOne case5Row_841_ok)
            (Packed53.rangeSplit 843
              (Packed53.rangeOne case5Row_842_ok)
              (Packed53.rangeOne case5Row_843_ok))))
        (Packed53.rangeSplit 847
          (Packed53.rangeSplit 845
            (Packed53.rangeOne case5Row_844_ok)
            (Packed53.rangeSplit 846
              (Packed53.rangeOne case5Row_845_ok)
              (Packed53.rangeOne case5Row_846_ok)))
          (Packed53.rangeSplit 849
            (Packed53.rangeSplit 848
              (Packed53.rangeOne case5Row_847_ok)
              (Packed53.rangeOne case5Row_848_ok))
            (Packed53.rangeSplit 850
              (Packed53.rangeOne case5Row_849_ok)
              (Packed53.rangeOne case5Row_850_ok))))))
    (Packed53.rangeSplit 863
      (Packed53.rangeSplit 857
        (Packed53.rangeSplit 854
          (Packed53.rangeSplit 852
            (Packed53.rangeOne case5Row_851_ok)
            (Packed53.rangeSplit 853
              (Packed53.rangeOne case5Row_852_ok)
              (Packed53.rangeOne case5Row_853_ok)))
          (Packed53.rangeSplit 855
            (Packed53.rangeOne case5Row_854_ok)
            (Packed53.rangeSplit 856
              (Packed53.rangeOne case5Row_855_ok)
              (Packed53.rangeOne case5Row_856_ok))))
        (Packed53.rangeSplit 860
          (Packed53.rangeSplit 858
            (Packed53.rangeOne case5Row_857_ok)
            (Packed53.rangeSplit 859
              (Packed53.rangeOne case5Row_858_ok)
              (Packed53.rangeOne case5Row_859_ok)))
          (Packed53.rangeSplit 861
            (Packed53.rangeOne case5Row_860_ok)
            (Packed53.rangeSplit 862
              (Packed53.rangeOne case5Row_861_ok)
              (Packed53.rangeOne case5Row_862_ok)))))
      (Packed53.rangeSplit 869
        (Packed53.rangeSplit 866
          (Packed53.rangeSplit 864
            (Packed53.rangeOne case5Row_863_ok)
            (Packed53.rangeSplit 865
              (Packed53.rangeOne case5Row_864_ok)
              (Packed53.rangeOne case5Row_865_ok)))
          (Packed53.rangeSplit 867
            (Packed53.rangeOne case5Row_866_ok)
            (Packed53.rangeSplit 868
              (Packed53.rangeOne case5Row_867_ok)
              (Packed53.rangeOne case5Row_868_ok))))
        (Packed53.rangeSplit 872
          (Packed53.rangeSplit 870
            (Packed53.rangeOne case5Row_869_ok)
            (Packed53.rangeSplit 871
              (Packed53.rangeOne case5Row_870_ok)
              (Packed53.rangeOne case5Row_871_ok)))
          (Packed53.rangeSplit 874
            (Packed53.rangeSplit 873
              (Packed53.rangeOne case5Row_872_ok)
              (Packed53.rangeOne case5Row_873_ok))
            (Packed53.rangeSplit 875
              (Packed53.rangeOne case5Row_874_ok)
              (Packed53.rangeOne case5Row_875_ok)))))))

end Conjectures.Erdos.P931
