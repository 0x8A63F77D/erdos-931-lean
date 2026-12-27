module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case8.FiveThreeCase8NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case8MRow_822 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 822 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_822_bind : case8MRow_822 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 822 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_822_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 822 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_822_ok : checkLimbsB 32 4294967296 1009 1286 822 0 (spComb 0 case8MRow_822 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_823 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 823 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_823_bind : case8MRow_823 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 823 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_823_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 823 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_823_ok : checkLimbsB 32 4294967296 1009 1286 823 0 (spComb 0 case8MRow_823 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_824 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 824 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_824_bind : case8MRow_824 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 824 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_824_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 824 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_824_ok : checkLimbsB 32 4294967296 1009 1286 824 0 (spComb 0 case8MRow_824 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_825 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 825 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_825_bind : case8MRow_825 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 825 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_825_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 825 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_825_ok : checkLimbsB 32 4294967296 1009 1286 825 0 (spComb 0 case8MRow_825 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_826 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 826 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_826_bind : case8MRow_826 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 826 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_826_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 826 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_826_ok : checkLimbsB 32 4294967296 1009 1286 826 0 (spComb 0 case8MRow_826 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_827 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 827 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_827_bind : case8MRow_827 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 827 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_827_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 827 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_827_ok : checkLimbsB 32 4294967296 1009 1286 827 0 (spComb 0 case8MRow_827 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_828 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 828 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_828_bind : case8MRow_828 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 828 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_828_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 828 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_828_ok : checkLimbsB 32 4294967296 1009 1286 828 0 (spComb 0 case8MRow_828 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_829 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 829 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_829_bind : case8MRow_829 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 829 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_829_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 829 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_829_ok : checkLimbsB 32 4294967296 1009 1286 829 0 (spComb 0 case8MRow_829 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_830 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 830 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_830_bind : case8MRow_830 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 830 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_830_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 830 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_830_ok : checkLimbsB 32 4294967296 1009 1286 830 0 (spComb 0 case8MRow_830 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_831 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 831 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_831_bind : case8MRow_831 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 831 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_831_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 831 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_831_ok : checkLimbsB 32 4294967296 1009 1286 831 0 (spComb 0 case8MRow_831 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_832 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 832 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_832_bind : case8MRow_832 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 832 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_832_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 832 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_832_ok : checkLimbsB 32 4294967296 1009 1286 832 0 (spComb 0 case8MRow_832 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_833 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 833 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_833_bind : case8MRow_833 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 833 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_833_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 833 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_833_ok : checkLimbsB 32 4294967296 1009 1286 833 0 (spComb 0 case8MRow_833 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_834 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 834 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_834_bind : case8MRow_834 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 834 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_834_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 834 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_834_ok : checkLimbsB 32 4294967296 1009 1286 834 0 (spComb 0 case8MRow_834 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_835 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 835 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_835_bind : case8MRow_835 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 835 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_835_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 835 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_835_ok : checkLimbsB 32 4294967296 1009 1286 835 0 (spComb 0 case8MRow_835 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_836 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 836 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_836_bind : case8MRow_836 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 836 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_836_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 836 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_836_ok : checkLimbsB 32 4294967296 1009 1286 836 0 (spComb 0 case8MRow_836 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_837 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 837 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_837_bind : case8MRow_837 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 837 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_837_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 837 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_837_ok : checkLimbsB 32 4294967296 1009 1286 837 0 (spComb 0 case8MRow_837 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_838 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 838 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_838_bind : case8MRow_838 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 838 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_838_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 838 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_838_ok : checkLimbsB 32 4294967296 1009 1286 838 0 (spComb 0 case8MRow_838 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_839 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 839 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_839_bind : case8MRow_839 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 839 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_839_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 839 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_839_ok : checkLimbsB 32 4294967296 1009 1286 839 0 (spComb 0 case8MRow_839 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_840 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 840 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_840_bind : case8MRow_840 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 840 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_840_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 840 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_840_ok : checkLimbsB 32 4294967296 1009 1286 840 0 (spComb 0 case8MRow_840 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_841 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 841 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_841_bind : case8MRow_841 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 841 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_841_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 841 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_841_ok : checkLimbsB 32 4294967296 1009 1286 841 0 (spComb 0 case8MRow_841 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_842 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 842 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_842_bind : case8MRow_842 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 842 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_842_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 842 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_842_ok : checkLimbsB 32 4294967296 1009 1286 842 0 (spComb 0 case8MRow_842 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_843 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 843 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_843_bind : case8MRow_843 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 843 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_843_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 843 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_843_ok : checkLimbsB 32 4294967296 1009 1286 843 0 (spComb 0 case8MRow_843 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_844 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 844 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_844_bind : case8MRow_844 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 844 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_844_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 844 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_844_ok : checkLimbsB 32 4294967296 1009 1286 844 0 (spComb 0 case8MRow_844 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_845 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 845 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_845_bind : case8MRow_845 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 845 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_845_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 845 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_845_ok : checkLimbsB 32 4294967296 1009 1286 845 0 (spComb 0 case8MRow_845 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_846 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 846 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_846_bind : case8MRow_846 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 846 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_846_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 846 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_846_ok : checkLimbsB 32 4294967296 1009 1286 846 0 (spComb 0 case8MRow_846 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_847 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 847 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_847_bind : case8MRow_847 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 847 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_847_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 847 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_847_ok : checkLimbsB 32 4294967296 1009 1286 847 0 (spComb 0 case8MRow_847 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_848 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 848 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_848_bind : case8MRow_848 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 848 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_848_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 848 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_848_ok : checkLimbsB 32 4294967296 1009 1286 848 0 (spComb 0 case8MRow_848 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_849 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 849 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_849_bind : case8MRow_849 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 849 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_849_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 849 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_849_ok : checkLimbsB 32 4294967296 1009 1286 849 0 (spComb 0 case8MRow_849 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_850 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 850 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_850_bind : case8MRow_850 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 850 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_850_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 850 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_850_ok : checkLimbsB 32 4294967296 1009 1286 850 0 (spComb 0 case8MRow_850 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_851 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 851 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_851_bind : case8MRow_851 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 851 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_851_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 851 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_851_ok : checkLimbsB 32 4294967296 1009 1286 851 0 (spComb 0 case8MRow_851 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_852 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 852 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_852_bind : case8MRow_852 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 852 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_852_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 852 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_852_ok : checkLimbsB 32 4294967296 1009 1286 852 0 (spComb 0 case8MRow_852 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_853 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 853 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_853_bind : case8MRow_853 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 853 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_853_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 853 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_853_ok : checkLimbsB 32 4294967296 1009 1286 853 0 (spComb 0 case8MRow_853 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_854 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 854 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_854_bind : case8MRow_854 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 854 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_854_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 854 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_854_ok : checkLimbsB 32 4294967296 1009 1286 854 0 (spComb 0 case8MRow_854 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_855 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 855 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_855_bind : case8MRow_855 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 855 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_855_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 855 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_855_ok : checkLimbsB 32 4294967296 1009 1286 855 0 (spComb 0 case8MRow_855 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_856 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 856 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_856_bind : case8MRow_856 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 856 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_856_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 856 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_856_ok : checkLimbsB 32 4294967296 1009 1286 856 0 (spComb 0 case8MRow_856 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_857 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 857 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_857_bind : case8MRow_857 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 857 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_857_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 857 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_857_ok : checkLimbsB 32 4294967296 1009 1286 857 0 (spComb 0 case8MRow_857 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_858 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 858 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_858_bind : case8MRow_858 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 858 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_858_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 858 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_858_ok : checkLimbsB 32 4294967296 1009 1286 858 0 (spComb 0 case8MRow_858 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_859 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 859 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_859_bind : case8MRow_859 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 859 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_859_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 859 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_859_ok : checkLimbsB 32 4294967296 1009 1286 859 0 (spComb 0 case8MRow_859 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_860 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 860 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_860_bind : case8MRow_860 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 860 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_860_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 860 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_860_ok : checkLimbsB 32 4294967296 1009 1286 860 0 (spComb 0 case8MRow_860 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_861 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 861 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_861_bind : case8MRow_861 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 861 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_861_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 861 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_861_ok : checkLimbsB 32 4294967296 1009 1286 861 0 (spComb 0 case8MRow_861 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_862 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 862 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_862_bind : case8MRow_862 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 862 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_862_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 862 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_862_ok : checkLimbsB 32 4294967296 1009 1286 862 0 (spComb 0 case8MRow_862 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRows_17 : List (List ℕ) := [
  case8MRow_822, case8MRow_823, case8MRow_824, case8MRow_825, case8MRow_826, case8MRow_827, case8MRow_828, case8MRow_829,
  case8MRow_830, case8MRow_831, case8MRow_832, case8MRow_833, case8MRow_834, case8MRow_835, case8MRow_836, case8MRow_837,
  case8MRow_838, case8MRow_839, case8MRow_840, case8MRow_841, case8MRow_842, case8MRow_843, case8MRow_844, case8MRow_845,
  case8MRow_846, case8MRow_847, case8MRow_848, case8MRow_849, case8MRow_850, case8MRow_851, case8MRow_852, case8MRow_853,
  case8MRow_854, case8MRow_855, case8MRow_856, case8MRow_857, case8MRow_858, case8MRow_859, case8MRow_860, case8MRow_861,
  case8MRow_862
]
theorem case8MRows_17_len : case8MRows_17.length = 41 := by simp only [case8MRows_17, List.length_cons, List.length_nil]

theorem case8NBound_c17 (i : ℕ) (h1 : 822 ≤ i) (h2 : i < 863) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 842
    (Packed53.rangeSplit 832
      (Packed53.rangeSplit 827
        (Packed53.rangeSplit 824
          (Packed53.rangeSplit 823
            (Packed53.rangeOne case8NBound_822_ok)
            (Packed53.rangeOne case8NBound_823_ok))
          (Packed53.rangeSplit 825
            (Packed53.rangeOne case8NBound_824_ok)
            (Packed53.rangeSplit 826
              (Packed53.rangeOne case8NBound_825_ok)
              (Packed53.rangeOne case8NBound_826_ok))))
        (Packed53.rangeSplit 829
          (Packed53.rangeSplit 828
            (Packed53.rangeOne case8NBound_827_ok)
            (Packed53.rangeOne case8NBound_828_ok))
          (Packed53.rangeSplit 830
            (Packed53.rangeOne case8NBound_829_ok)
            (Packed53.rangeSplit 831
              (Packed53.rangeOne case8NBound_830_ok)
              (Packed53.rangeOne case8NBound_831_ok)))))
      (Packed53.rangeSplit 837
        (Packed53.rangeSplit 834
          (Packed53.rangeSplit 833
            (Packed53.rangeOne case8NBound_832_ok)
            (Packed53.rangeOne case8NBound_833_ok))
          (Packed53.rangeSplit 835
            (Packed53.rangeOne case8NBound_834_ok)
            (Packed53.rangeSplit 836
              (Packed53.rangeOne case8NBound_835_ok)
              (Packed53.rangeOne case8NBound_836_ok))))
        (Packed53.rangeSplit 839
          (Packed53.rangeSplit 838
            (Packed53.rangeOne case8NBound_837_ok)
            (Packed53.rangeOne case8NBound_838_ok))
          (Packed53.rangeSplit 840
            (Packed53.rangeOne case8NBound_839_ok)
            (Packed53.rangeSplit 841
              (Packed53.rangeOne case8NBound_840_ok)
              (Packed53.rangeOne case8NBound_841_ok))))))
    (Packed53.rangeSplit 852
      (Packed53.rangeSplit 847
        (Packed53.rangeSplit 844
          (Packed53.rangeSplit 843
            (Packed53.rangeOne case8NBound_842_ok)
            (Packed53.rangeOne case8NBound_843_ok))
          (Packed53.rangeSplit 845
            (Packed53.rangeOne case8NBound_844_ok)
            (Packed53.rangeSplit 846
              (Packed53.rangeOne case8NBound_845_ok)
              (Packed53.rangeOne case8NBound_846_ok))))
        (Packed53.rangeSplit 849
          (Packed53.rangeSplit 848
            (Packed53.rangeOne case8NBound_847_ok)
            (Packed53.rangeOne case8NBound_848_ok))
          (Packed53.rangeSplit 850
            (Packed53.rangeOne case8NBound_849_ok)
            (Packed53.rangeSplit 851
              (Packed53.rangeOne case8NBound_850_ok)
              (Packed53.rangeOne case8NBound_851_ok)))))
      (Packed53.rangeSplit 857
        (Packed53.rangeSplit 854
          (Packed53.rangeSplit 853
            (Packed53.rangeOne case8NBound_852_ok)
            (Packed53.rangeOne case8NBound_853_ok))
          (Packed53.rangeSplit 855
            (Packed53.rangeOne case8NBound_854_ok)
            (Packed53.rangeSplit 856
              (Packed53.rangeOne case8NBound_855_ok)
              (Packed53.rangeOne case8NBound_856_ok))))
        (Packed53.rangeSplit 860
          (Packed53.rangeSplit 858
            (Packed53.rangeOne case8NBound_857_ok)
            (Packed53.rangeSplit 859
              (Packed53.rangeOne case8NBound_858_ok)
              (Packed53.rangeOne case8NBound_859_ok)))
          (Packed53.rangeSplit 861
            (Packed53.rangeOne case8NBound_860_ok)
            (Packed53.rangeSplit 862
              (Packed53.rangeOne case8NBound_861_ok)
              (Packed53.rangeOne case8NBound_862_ok)))))))

theorem case8MRow_bind_c17 (i : ℕ) (h1 : 822 ≤ i) (h2 : i < 863) :
    case8MRows_17.getD (i - 822) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 842
    (Packed53.rangeSplit 832
      (Packed53.rangeSplit 827
        (Packed53.rangeSplit 824
          (Packed53.rangeSplit 823
            (Packed53.rangeOne case8MRow_822_bind)
            (Packed53.rangeOne case8MRow_823_bind))
          (Packed53.rangeSplit 825
            (Packed53.rangeOne case8MRow_824_bind)
            (Packed53.rangeSplit 826
              (Packed53.rangeOne case8MRow_825_bind)
              (Packed53.rangeOne case8MRow_826_bind))))
        (Packed53.rangeSplit 829
          (Packed53.rangeSplit 828
            (Packed53.rangeOne case8MRow_827_bind)
            (Packed53.rangeOne case8MRow_828_bind))
          (Packed53.rangeSplit 830
            (Packed53.rangeOne case8MRow_829_bind)
            (Packed53.rangeSplit 831
              (Packed53.rangeOne case8MRow_830_bind)
              (Packed53.rangeOne case8MRow_831_bind)))))
      (Packed53.rangeSplit 837
        (Packed53.rangeSplit 834
          (Packed53.rangeSplit 833
            (Packed53.rangeOne case8MRow_832_bind)
            (Packed53.rangeOne case8MRow_833_bind))
          (Packed53.rangeSplit 835
            (Packed53.rangeOne case8MRow_834_bind)
            (Packed53.rangeSplit 836
              (Packed53.rangeOne case8MRow_835_bind)
              (Packed53.rangeOne case8MRow_836_bind))))
        (Packed53.rangeSplit 839
          (Packed53.rangeSplit 838
            (Packed53.rangeOne case8MRow_837_bind)
            (Packed53.rangeOne case8MRow_838_bind))
          (Packed53.rangeSplit 840
            (Packed53.rangeOne case8MRow_839_bind)
            (Packed53.rangeSplit 841
              (Packed53.rangeOne case8MRow_840_bind)
              (Packed53.rangeOne case8MRow_841_bind))))))
    (Packed53.rangeSplit 852
      (Packed53.rangeSplit 847
        (Packed53.rangeSplit 844
          (Packed53.rangeSplit 843
            (Packed53.rangeOne case8MRow_842_bind)
            (Packed53.rangeOne case8MRow_843_bind))
          (Packed53.rangeSplit 845
            (Packed53.rangeOne case8MRow_844_bind)
            (Packed53.rangeSplit 846
              (Packed53.rangeOne case8MRow_845_bind)
              (Packed53.rangeOne case8MRow_846_bind))))
        (Packed53.rangeSplit 849
          (Packed53.rangeSplit 848
            (Packed53.rangeOne case8MRow_847_bind)
            (Packed53.rangeOne case8MRow_848_bind))
          (Packed53.rangeSplit 850
            (Packed53.rangeOne case8MRow_849_bind)
            (Packed53.rangeSplit 851
              (Packed53.rangeOne case8MRow_850_bind)
              (Packed53.rangeOne case8MRow_851_bind)))))
      (Packed53.rangeSplit 857
        (Packed53.rangeSplit 854
          (Packed53.rangeSplit 853
            (Packed53.rangeOne case8MRow_852_bind)
            (Packed53.rangeOne case8MRow_853_bind))
          (Packed53.rangeSplit 855
            (Packed53.rangeOne case8MRow_854_bind)
            (Packed53.rangeSplit 856
              (Packed53.rangeOne case8MRow_855_bind)
              (Packed53.rangeOne case8MRow_856_bind))))
        (Packed53.rangeSplit 860
          (Packed53.rangeSplit 858
            (Packed53.rangeOne case8MRow_857_bind)
            (Packed53.rangeSplit 859
              (Packed53.rangeOne case8MRow_858_bind)
              (Packed53.rangeOne case8MRow_859_bind)))
          (Packed53.rangeSplit 861
            (Packed53.rangeOne case8MRow_860_bind)
            (Packed53.rangeSplit 862
              (Packed53.rangeOne case8MRow_861_bind)
              (Packed53.rangeOne case8MRow_862_bind)))))))

theorem case8Row_ok_c17 (i : ℕ) (h1 : 822 ≤ i) (h2 : i < 863) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MRows_17.getD (i - 822) []) case8NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 842
    (Packed53.rangeSplit 832
      (Packed53.rangeSplit 827
        (Packed53.rangeSplit 824
          (Packed53.rangeSplit 823
            (Packed53.rangeOne case8Row_822_ok)
            (Packed53.rangeOne case8Row_823_ok))
          (Packed53.rangeSplit 825
            (Packed53.rangeOne case8Row_824_ok)
            (Packed53.rangeSplit 826
              (Packed53.rangeOne case8Row_825_ok)
              (Packed53.rangeOne case8Row_826_ok))))
        (Packed53.rangeSplit 829
          (Packed53.rangeSplit 828
            (Packed53.rangeOne case8Row_827_ok)
            (Packed53.rangeOne case8Row_828_ok))
          (Packed53.rangeSplit 830
            (Packed53.rangeOne case8Row_829_ok)
            (Packed53.rangeSplit 831
              (Packed53.rangeOne case8Row_830_ok)
              (Packed53.rangeOne case8Row_831_ok)))))
      (Packed53.rangeSplit 837
        (Packed53.rangeSplit 834
          (Packed53.rangeSplit 833
            (Packed53.rangeOne case8Row_832_ok)
            (Packed53.rangeOne case8Row_833_ok))
          (Packed53.rangeSplit 835
            (Packed53.rangeOne case8Row_834_ok)
            (Packed53.rangeSplit 836
              (Packed53.rangeOne case8Row_835_ok)
              (Packed53.rangeOne case8Row_836_ok))))
        (Packed53.rangeSplit 839
          (Packed53.rangeSplit 838
            (Packed53.rangeOne case8Row_837_ok)
            (Packed53.rangeOne case8Row_838_ok))
          (Packed53.rangeSplit 840
            (Packed53.rangeOne case8Row_839_ok)
            (Packed53.rangeSplit 841
              (Packed53.rangeOne case8Row_840_ok)
              (Packed53.rangeOne case8Row_841_ok))))))
    (Packed53.rangeSplit 852
      (Packed53.rangeSplit 847
        (Packed53.rangeSplit 844
          (Packed53.rangeSplit 843
            (Packed53.rangeOne case8Row_842_ok)
            (Packed53.rangeOne case8Row_843_ok))
          (Packed53.rangeSplit 845
            (Packed53.rangeOne case8Row_844_ok)
            (Packed53.rangeSplit 846
              (Packed53.rangeOne case8Row_845_ok)
              (Packed53.rangeOne case8Row_846_ok))))
        (Packed53.rangeSplit 849
          (Packed53.rangeSplit 848
            (Packed53.rangeOne case8Row_847_ok)
            (Packed53.rangeOne case8Row_848_ok))
          (Packed53.rangeSplit 850
            (Packed53.rangeOne case8Row_849_ok)
            (Packed53.rangeSplit 851
              (Packed53.rangeOne case8Row_850_ok)
              (Packed53.rangeOne case8Row_851_ok)))))
      (Packed53.rangeSplit 857
        (Packed53.rangeSplit 854
          (Packed53.rangeSplit 853
            (Packed53.rangeOne case8Row_852_ok)
            (Packed53.rangeOne case8Row_853_ok))
          (Packed53.rangeSplit 855
            (Packed53.rangeOne case8Row_854_ok)
            (Packed53.rangeSplit 856
              (Packed53.rangeOne case8Row_855_ok)
              (Packed53.rangeOne case8Row_856_ok))))
        (Packed53.rangeSplit 860
          (Packed53.rangeSplit 858
            (Packed53.rangeOne case8Row_857_ok)
            (Packed53.rangeSplit 859
              (Packed53.rangeOne case8Row_858_ok)
              (Packed53.rangeOne case8Row_859_ok)))
          (Packed53.rangeSplit 861
            (Packed53.rangeOne case8Row_860_ok)
            (Packed53.rangeSplit 862
              (Packed53.rangeOne case8Row_861_ok)
              (Packed53.rangeOne case8Row_862_ok)))))))

end Conjectures.Erdos.P931
