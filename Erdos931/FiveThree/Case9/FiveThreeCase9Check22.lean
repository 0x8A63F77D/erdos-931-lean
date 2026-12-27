module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_815 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 815 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_815_bind : case9MRow_815 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 815 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_815_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 815 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_815_ok : checkLimbsB 32 4294967296 1009 1919 815 0 (spComb 0 case9MRow_815 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_816 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 816 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_816_bind : case9MRow_816 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 816 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_816_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 816 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_816_ok : checkLimbsB 32 4294967296 1009 1919 816 0 (spComb 0 case9MRow_816 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_817 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 817 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_817_bind : case9MRow_817 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 817 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_817_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 817 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_817_ok : checkLimbsB 32 4294967296 1009 1919 817 0 (spComb 0 case9MRow_817 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_818 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 818 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_818_bind : case9MRow_818 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 818 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_818_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 818 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_818_ok : checkLimbsB 32 4294967296 1009 1919 818 0 (spComb 0 case9MRow_818 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_819 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 819 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_819_bind : case9MRow_819 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 819 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_819_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 819 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_819_ok : checkLimbsB 32 4294967296 1009 1919 819 0 (spComb 0 case9MRow_819 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_820 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 820 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_820_bind : case9MRow_820 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 820 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_820_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 820 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_820_ok : checkLimbsB 32 4294967296 1009 1919 820 0 (spComb 0 case9MRow_820 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_821 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 821 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_821_bind : case9MRow_821 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 821 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_821_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 821 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_821_ok : checkLimbsB 32 4294967296 1009 1919 821 0 (spComb 0 case9MRow_821 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_822 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 822 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_822_bind : case9MRow_822 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 822 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_822_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 822 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_822_ok : checkLimbsB 32 4294967296 1009 1919 822 0 (spComb 0 case9MRow_822 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_823 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 823 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_823_bind : case9MRow_823 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 823 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_823_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 823 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_823_ok : checkLimbsB 32 4294967296 1009 1919 823 0 (spComb 0 case9MRow_823 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_824 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 824 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_824_bind : case9MRow_824 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 824 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_824_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 824 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_824_ok : checkLimbsB 32 4294967296 1009 1919 824 0 (spComb 0 case9MRow_824 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_825 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 825 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_825_bind : case9MRow_825 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 825 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_825_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 825 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_825_ok : checkLimbsB 32 4294967296 1009 1919 825 0 (spComb 0 case9MRow_825 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_826 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 826 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_826_bind : case9MRow_826 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 826 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_826_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 826 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_826_ok : checkLimbsB 32 4294967296 1009 1919 826 0 (spComb 0 case9MRow_826 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_827 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 827 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_827_bind : case9MRow_827 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 827 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_827_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 827 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_827_ok : checkLimbsB 32 4294967296 1009 1919 827 0 (spComb 0 case9MRow_827 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_828 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 828 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_828_bind : case9MRow_828 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 828 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_828_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 828 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_828_ok : checkLimbsB 32 4294967296 1009 1919 828 0 (spComb 0 case9MRow_828 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_829 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 829 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_829_bind : case9MRow_829 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 829 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_829_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 829 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_829_ok : checkLimbsB 32 4294967296 1009 1919 829 0 (spComb 0 case9MRow_829 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_830 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 830 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_830_bind : case9MRow_830 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 830 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_830_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 830 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_830_ok : checkLimbsB 32 4294967296 1009 1919 830 0 (spComb 0 case9MRow_830 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_831 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 831 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_831_bind : case9MRow_831 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 831 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_831_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 831 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_831_ok : checkLimbsB 32 4294967296 1009 1919 831 0 (spComb 0 case9MRow_831 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_832 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 832 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_832_bind : case9MRow_832 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 832 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_832_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 832 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_832_ok : checkLimbsB 32 4294967296 1009 1919 832 0 (spComb 0 case9MRow_832 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_833 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 833 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_833_bind : case9MRow_833 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 833 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_833_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 833 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_833_ok : checkLimbsB 32 4294967296 1009 1919 833 0 (spComb 0 case9MRow_833 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_834 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 834 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_834_bind : case9MRow_834 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 834 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_834_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 834 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_834_ok : checkLimbsB 32 4294967296 1009 1919 834 0 (spComb 0 case9MRow_834 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_835 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 835 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_835_bind : case9MRow_835 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 835 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_835_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 835 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_835_ok : checkLimbsB 32 4294967296 1009 1919 835 0 (spComb 0 case9MRow_835 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_836 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 836 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_836_bind : case9MRow_836 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 836 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_836_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 836 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_836_ok : checkLimbsB 32 4294967296 1009 1919 836 0 (spComb 0 case9MRow_836 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_837 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 837 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_837_bind : case9MRow_837 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 837 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_837_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 837 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_837_ok : checkLimbsB 32 4294967296 1009 1919 837 0 (spComb 0 case9MRow_837 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_838 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 838 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_838_bind : case9MRow_838 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 838 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_838_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 838 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_838_ok : checkLimbsB 32 4294967296 1009 1919 838 0 (spComb 0 case9MRow_838 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_839 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 839 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_839_bind : case9MRow_839 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 839 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_839_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 839 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_839_ok : checkLimbsB 32 4294967296 1009 1919 839 0 (spComb 0 case9MRow_839 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_840 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 840 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_840_bind : case9MRow_840 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 840 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_840_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 840 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_840_ok : checkLimbsB 32 4294967296 1009 1919 840 0 (spComb 0 case9MRow_840 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_841 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 841 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_841_bind : case9MRow_841 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 841 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_841_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 841 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_841_ok : checkLimbsB 32 4294967296 1009 1919 841 0 (spComb 0 case9MRow_841 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_842 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 842 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_842_bind : case9MRow_842 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 842 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_842_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 842 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_842_ok : checkLimbsB 32 4294967296 1009 1919 842 0 (spComb 0 case9MRow_842 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_843 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 843 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_843_bind : case9MRow_843 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 843 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_843_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 843 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_843_ok : checkLimbsB 32 4294967296 1009 1919 843 0 (spComb 0 case9MRow_843 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_844 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 844 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_844_bind : case9MRow_844 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 844 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_844_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 844 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_844_ok : checkLimbsB 32 4294967296 1009 1919 844 0 (spComb 0 case9MRow_844 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_845 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 845 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_845_bind : case9MRow_845 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 845 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_845_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 845 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_845_ok : checkLimbsB 32 4294967296 1009 1919 845 0 (spComb 0 case9MRow_845 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_846 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 846 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_846_bind : case9MRow_846 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 846 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_846_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 846 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_846_ok : checkLimbsB 32 4294967296 1009 1919 846 0 (spComb 0 case9MRow_846 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_847 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 847 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_847_bind : case9MRow_847 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 847 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_847_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 847 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_847_ok : checkLimbsB 32 4294967296 1009 1919 847 0 (spComb 0 case9MRow_847 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_848 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 848 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_848_bind : case9MRow_848 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 848 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_848_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 848 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_848_ok : checkLimbsB 32 4294967296 1009 1919 848 0 (spComb 0 case9MRow_848 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_849 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 849 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_849_bind : case9MRow_849 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 849 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_849_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 849 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_849_ok : checkLimbsB 32 4294967296 1009 1919 849 0 (spComb 0 case9MRow_849 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_850 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 850 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_850_bind : case9MRow_850 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 850 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_850_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 850 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_850_ok : checkLimbsB 32 4294967296 1009 1919 850 0 (spComb 0 case9MRow_850 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_851 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 851 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_851_bind : case9MRow_851 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 851 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_851_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 851 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_851_ok : checkLimbsB 32 4294967296 1009 1919 851 0 (spComb 0 case9MRow_851 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_852 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 852 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_852_bind : case9MRow_852 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 852 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_852_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 852 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_852_ok : checkLimbsB 32 4294967296 1009 1919 852 0 (spComb 0 case9MRow_852 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_853 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 853 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_853_bind : case9MRow_853 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 853 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_853_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 853 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_853_ok : checkLimbsB 32 4294967296 1009 1919 853 0 (spComb 0 case9MRow_853 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_854 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 854 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_854_bind : case9MRow_854 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 854 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_854_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 854 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_854_ok : checkLimbsB 32 4294967296 1009 1919 854 0 (spComb 0 case9MRow_854 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_855 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 855 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_855_bind : case9MRow_855 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 855 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_855_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 855 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_855_ok : checkLimbsB 32 4294967296 1009 1919 855 0 (spComb 0 case9MRow_855 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_856 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 856 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_856_bind : case9MRow_856 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 856 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_856_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 856 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_856_ok : checkLimbsB 32 4294967296 1009 1919 856 0 (spComb 0 case9MRow_856 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_857 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 857 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_857_bind : case9MRow_857 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 857 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_857_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 857 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_857_ok : checkLimbsB 32 4294967296 1009 1919 857 0 (spComb 0 case9MRow_857 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_858 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 858 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_858_bind : case9MRow_858 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 858 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_858_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 858 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_858_ok : checkLimbsB 32 4294967296 1009 1919 858 0 (spComb 0 case9MRow_858 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_859 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 859 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_859_bind : case9MRow_859 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 859 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_859_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 859 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_859_ok : checkLimbsB 32 4294967296 1009 1919 859 0 (spComb 0 case9MRow_859 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
