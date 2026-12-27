module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_827 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 827 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_827_bind : case7MRow_827 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 827 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_827_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 827 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_827_ok : checkLimbsB 32 4294967296 1009 1601 827 0 (spComb 0 case7MRow_827 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_828 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 828 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_828_bind : case7MRow_828 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 828 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_828_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 828 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_828_ok : checkLimbsB 32 4294967296 1009 1601 828 0 (spComb 0 case7MRow_828 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_829 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 829 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_829_bind : case7MRow_829 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 829 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_829_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 829 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_829_ok : checkLimbsB 32 4294967296 1009 1601 829 0 (spComb 0 case7MRow_829 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_830 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 830 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_830_bind : case7MRow_830 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 830 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_830_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 830 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_830_ok : checkLimbsB 32 4294967296 1009 1601 830 0 (spComb 0 case7MRow_830 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_831 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 831 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_831_bind : case7MRow_831 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 831 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_831_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 831 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_831_ok : checkLimbsB 32 4294967296 1009 1601 831 0 (spComb 0 case7MRow_831 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_832 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 832 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_832_bind : case7MRow_832 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 832 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_832_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 832 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_832_ok : checkLimbsB 32 4294967296 1009 1601 832 0 (spComb 0 case7MRow_832 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_833 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 833 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_833_bind : case7MRow_833 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 833 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_833_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 833 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_833_ok : checkLimbsB 32 4294967296 1009 1601 833 0 (spComb 0 case7MRow_833 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_834 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 834 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_834_bind : case7MRow_834 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 834 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_834_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 834 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_834_ok : checkLimbsB 32 4294967296 1009 1601 834 0 (spComb 0 case7MRow_834 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_835 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 835 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_835_bind : case7MRow_835 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 835 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_835_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 835 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_835_ok : checkLimbsB 32 4294967296 1009 1601 835 0 (spComb 0 case7MRow_835 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_836 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 836 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_836_bind : case7MRow_836 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 836 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_836_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 836 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_836_ok : checkLimbsB 32 4294967296 1009 1601 836 0 (spComb 0 case7MRow_836 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_837 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 837 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_837_bind : case7MRow_837 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 837 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_837_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 837 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_837_ok : checkLimbsB 32 4294967296 1009 1601 837 0 (spComb 0 case7MRow_837 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_838 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 838 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_838_bind : case7MRow_838 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 838 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_838_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 838 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_838_ok : checkLimbsB 32 4294967296 1009 1601 838 0 (spComb 0 case7MRow_838 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_839 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 839 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_839_bind : case7MRow_839 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 839 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_839_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 839 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_839_ok : checkLimbsB 32 4294967296 1009 1601 839 0 (spComb 0 case7MRow_839 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_840 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 840 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_840_bind : case7MRow_840 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 840 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_840_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 840 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_840_ok : checkLimbsB 32 4294967296 1009 1601 840 0 (spComb 0 case7MRow_840 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_841 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 841 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_841_bind : case7MRow_841 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 841 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_841_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 841 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_841_ok : checkLimbsB 32 4294967296 1009 1601 841 0 (spComb 0 case7MRow_841 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_842 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 842 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_842_bind : case7MRow_842 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 842 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_842_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 842 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_842_ok : checkLimbsB 32 4294967296 1009 1601 842 0 (spComb 0 case7MRow_842 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_843 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 843 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_843_bind : case7MRow_843 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 843 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_843_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 843 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_843_ok : checkLimbsB 32 4294967296 1009 1601 843 0 (spComb 0 case7MRow_843 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_844 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 844 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_844_bind : case7MRow_844 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 844 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_844_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 844 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_844_ok : checkLimbsB 32 4294967296 1009 1601 844 0 (spComb 0 case7MRow_844 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_845 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 845 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_845_bind : case7MRow_845 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 845 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_845_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 845 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_845_ok : checkLimbsB 32 4294967296 1009 1601 845 0 (spComb 0 case7MRow_845 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_846 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 846 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_846_bind : case7MRow_846 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 846 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_846_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 846 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_846_ok : checkLimbsB 32 4294967296 1009 1601 846 0 (spComb 0 case7MRow_846 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_847 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 847 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_847_bind : case7MRow_847 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 847 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_847_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 847 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_847_ok : checkLimbsB 32 4294967296 1009 1601 847 0 (spComb 0 case7MRow_847 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_848 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 848 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_848_bind : case7MRow_848 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 848 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_848_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 848 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_848_ok : checkLimbsB 32 4294967296 1009 1601 848 0 (spComb 0 case7MRow_848 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_849 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 849 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_849_bind : case7MRow_849 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 849 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_849_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 849 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_849_ok : checkLimbsB 32 4294967296 1009 1601 849 0 (spComb 0 case7MRow_849 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_850 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 850 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_850_bind : case7MRow_850 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 850 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_850_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 850 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_850_ok : checkLimbsB 32 4294967296 1009 1601 850 0 (spComb 0 case7MRow_850 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_851 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 851 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_851_bind : case7MRow_851 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 851 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_851_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 851 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_851_ok : checkLimbsB 32 4294967296 1009 1601 851 0 (spComb 0 case7MRow_851 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_852 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 852 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_852_bind : case7MRow_852 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 852 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_852_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 852 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_852_ok : checkLimbsB 32 4294967296 1009 1601 852 0 (spComb 0 case7MRow_852 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_853 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 853 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_853_bind : case7MRow_853 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 853 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_853_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 853 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_853_ok : checkLimbsB 32 4294967296 1009 1601 853 0 (spComb 0 case7MRow_853 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_23 : List (List ℕ) := [
  case7MRow_827, case7MRow_828, case7MRow_829, case7MRow_830, case7MRow_831, case7MRow_832, case7MRow_833, case7MRow_834,
  case7MRow_835, case7MRow_836, case7MRow_837, case7MRow_838, case7MRow_839, case7MRow_840, case7MRow_841, case7MRow_842,
  case7MRow_843, case7MRow_844, case7MRow_845, case7MRow_846, case7MRow_847, case7MRow_848, case7MRow_849, case7MRow_850,
  case7MRow_851, case7MRow_852, case7MRow_853
]
theorem case7MRows_23_len : case7MRows_23.length = 27 := by simp only [case7MRows_23, List.length_cons, List.length_nil]

theorem case7NBound_c23 (i : ℕ) (h1 : 827 ≤ i) (h2 : i < 854) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 840
    (Packed53.rangeSplit 833
      (Packed53.rangeSplit 830
        (Packed53.rangeSplit 828
          (Packed53.rangeOne case7NBound_827_ok)
          (Packed53.rangeSplit 829
            (Packed53.rangeOne case7NBound_828_ok)
            (Packed53.rangeOne case7NBound_829_ok)))
        (Packed53.rangeSplit 831
          (Packed53.rangeOne case7NBound_830_ok)
          (Packed53.rangeSplit 832
            (Packed53.rangeOne case7NBound_831_ok)
            (Packed53.rangeOne case7NBound_832_ok))))
      (Packed53.rangeSplit 836
        (Packed53.rangeSplit 834
          (Packed53.rangeOne case7NBound_833_ok)
          (Packed53.rangeSplit 835
            (Packed53.rangeOne case7NBound_834_ok)
            (Packed53.rangeOne case7NBound_835_ok)))
        (Packed53.rangeSplit 838
          (Packed53.rangeSplit 837
            (Packed53.rangeOne case7NBound_836_ok)
            (Packed53.rangeOne case7NBound_837_ok))
          (Packed53.rangeSplit 839
            (Packed53.rangeOne case7NBound_838_ok)
            (Packed53.rangeOne case7NBound_839_ok)))))
    (Packed53.rangeSplit 847
      (Packed53.rangeSplit 843
        (Packed53.rangeSplit 841
          (Packed53.rangeOne case7NBound_840_ok)
          (Packed53.rangeSplit 842
            (Packed53.rangeOne case7NBound_841_ok)
            (Packed53.rangeOne case7NBound_842_ok)))
        (Packed53.rangeSplit 845
          (Packed53.rangeSplit 844
            (Packed53.rangeOne case7NBound_843_ok)
            (Packed53.rangeOne case7NBound_844_ok))
          (Packed53.rangeSplit 846
            (Packed53.rangeOne case7NBound_845_ok)
            (Packed53.rangeOne case7NBound_846_ok))))
      (Packed53.rangeSplit 850
        (Packed53.rangeSplit 848
          (Packed53.rangeOne case7NBound_847_ok)
          (Packed53.rangeSplit 849
            (Packed53.rangeOne case7NBound_848_ok)
            (Packed53.rangeOne case7NBound_849_ok)))
        (Packed53.rangeSplit 852
          (Packed53.rangeSplit 851
            (Packed53.rangeOne case7NBound_850_ok)
            (Packed53.rangeOne case7NBound_851_ok))
          (Packed53.rangeSplit 853
            (Packed53.rangeOne case7NBound_852_ok)
            (Packed53.rangeOne case7NBound_853_ok))))))

theorem case7MRow_bind_c23 (i : ℕ) (h1 : 827 ≤ i) (h2 : i < 854) :
    case7MRows_23.getD (i - 827) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 840
    (Packed53.rangeSplit 833
      (Packed53.rangeSplit 830
        (Packed53.rangeSplit 828
          (Packed53.rangeOne case7MRow_827_bind)
          (Packed53.rangeSplit 829
            (Packed53.rangeOne case7MRow_828_bind)
            (Packed53.rangeOne case7MRow_829_bind)))
        (Packed53.rangeSplit 831
          (Packed53.rangeOne case7MRow_830_bind)
          (Packed53.rangeSplit 832
            (Packed53.rangeOne case7MRow_831_bind)
            (Packed53.rangeOne case7MRow_832_bind))))
      (Packed53.rangeSplit 836
        (Packed53.rangeSplit 834
          (Packed53.rangeOne case7MRow_833_bind)
          (Packed53.rangeSplit 835
            (Packed53.rangeOne case7MRow_834_bind)
            (Packed53.rangeOne case7MRow_835_bind)))
        (Packed53.rangeSplit 838
          (Packed53.rangeSplit 837
            (Packed53.rangeOne case7MRow_836_bind)
            (Packed53.rangeOne case7MRow_837_bind))
          (Packed53.rangeSplit 839
            (Packed53.rangeOne case7MRow_838_bind)
            (Packed53.rangeOne case7MRow_839_bind)))))
    (Packed53.rangeSplit 847
      (Packed53.rangeSplit 843
        (Packed53.rangeSplit 841
          (Packed53.rangeOne case7MRow_840_bind)
          (Packed53.rangeSplit 842
            (Packed53.rangeOne case7MRow_841_bind)
            (Packed53.rangeOne case7MRow_842_bind)))
        (Packed53.rangeSplit 845
          (Packed53.rangeSplit 844
            (Packed53.rangeOne case7MRow_843_bind)
            (Packed53.rangeOne case7MRow_844_bind))
          (Packed53.rangeSplit 846
            (Packed53.rangeOne case7MRow_845_bind)
            (Packed53.rangeOne case7MRow_846_bind))))
      (Packed53.rangeSplit 850
        (Packed53.rangeSplit 848
          (Packed53.rangeOne case7MRow_847_bind)
          (Packed53.rangeSplit 849
            (Packed53.rangeOne case7MRow_848_bind)
            (Packed53.rangeOne case7MRow_849_bind)))
        (Packed53.rangeSplit 852
          (Packed53.rangeSplit 851
            (Packed53.rangeOne case7MRow_850_bind)
            (Packed53.rangeOne case7MRow_851_bind))
          (Packed53.rangeSplit 853
            (Packed53.rangeOne case7MRow_852_bind)
            (Packed53.rangeOne case7MRow_853_bind))))))

theorem case7Row_ok_c23 (i : ℕ) (h1 : 827 ≤ i) (h2 : i < 854) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_23.getD (i - 827) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 840
    (Packed53.rangeSplit 833
      (Packed53.rangeSplit 830
        (Packed53.rangeSplit 828
          (Packed53.rangeOne case7Row_827_ok)
          (Packed53.rangeSplit 829
            (Packed53.rangeOne case7Row_828_ok)
            (Packed53.rangeOne case7Row_829_ok)))
        (Packed53.rangeSplit 831
          (Packed53.rangeOne case7Row_830_ok)
          (Packed53.rangeSplit 832
            (Packed53.rangeOne case7Row_831_ok)
            (Packed53.rangeOne case7Row_832_ok))))
      (Packed53.rangeSplit 836
        (Packed53.rangeSplit 834
          (Packed53.rangeOne case7Row_833_ok)
          (Packed53.rangeSplit 835
            (Packed53.rangeOne case7Row_834_ok)
            (Packed53.rangeOne case7Row_835_ok)))
        (Packed53.rangeSplit 838
          (Packed53.rangeSplit 837
            (Packed53.rangeOne case7Row_836_ok)
            (Packed53.rangeOne case7Row_837_ok))
          (Packed53.rangeSplit 839
            (Packed53.rangeOne case7Row_838_ok)
            (Packed53.rangeOne case7Row_839_ok)))))
    (Packed53.rangeSplit 847
      (Packed53.rangeSplit 843
        (Packed53.rangeSplit 841
          (Packed53.rangeOne case7Row_840_ok)
          (Packed53.rangeSplit 842
            (Packed53.rangeOne case7Row_841_ok)
            (Packed53.rangeOne case7Row_842_ok)))
        (Packed53.rangeSplit 845
          (Packed53.rangeSplit 844
            (Packed53.rangeOne case7Row_843_ok)
            (Packed53.rangeOne case7Row_844_ok))
          (Packed53.rangeSplit 846
            (Packed53.rangeOne case7Row_845_ok)
            (Packed53.rangeOne case7Row_846_ok))))
      (Packed53.rangeSplit 850
        (Packed53.rangeSplit 848
          (Packed53.rangeOne case7Row_847_ok)
          (Packed53.rangeSplit 849
            (Packed53.rangeOne case7Row_848_ok)
            (Packed53.rangeOne case7Row_849_ok)))
        (Packed53.rangeSplit 852
          (Packed53.rangeSplit 851
            (Packed53.rangeOne case7Row_850_ok)
            (Packed53.rangeOne case7Row_851_ok))
          (Packed53.rangeSplit 853
            (Packed53.rangeOne case7Row_852_ok)
            (Packed53.rangeOne case7Row_853_ok))))))

end Conjectures.Erdos.P931
