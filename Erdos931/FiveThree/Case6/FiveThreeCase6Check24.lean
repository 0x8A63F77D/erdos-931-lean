module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_856 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 856 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_856_bind : case6MRow_856 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 856 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_856_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 856 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_856_ok : checkLimbsB 32 4294967296 1009 1601 856 0 (spComb 0 case6MRow_856 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_857 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 857 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_857_bind : case6MRow_857 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 857 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_857_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 857 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_857_ok : checkLimbsB 32 4294967296 1009 1601 857 0 (spComb 0 case6MRow_857 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_858 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 858 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_858_bind : case6MRow_858 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 858 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_858_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 858 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_858_ok : checkLimbsB 32 4294967296 1009 1601 858 0 (spComb 0 case6MRow_858 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_859 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 859 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_859_bind : case6MRow_859 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 859 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_859_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 859 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_859_ok : checkLimbsB 32 4294967296 1009 1601 859 0 (spComb 0 case6MRow_859 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_860 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 860 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_860_bind : case6MRow_860 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 860 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_860_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 860 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_860_ok : checkLimbsB 32 4294967296 1009 1601 860 0 (spComb 0 case6MRow_860 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_861 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 861 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_861_bind : case6MRow_861 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 861 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_861_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 861 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_861_ok : checkLimbsB 32 4294967296 1009 1601 861 0 (spComb 0 case6MRow_861 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_862 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 862 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_862_bind : case6MRow_862 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 862 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_862_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 862 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_862_ok : checkLimbsB 32 4294967296 1009 1601 862 0 (spComb 0 case6MRow_862 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_863 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 863 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_863_bind : case6MRow_863 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 863 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_863_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 863 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_863_ok : checkLimbsB 32 4294967296 1009 1601 863 0 (spComb 0 case6MRow_863 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_864 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 864 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_864_bind : case6MRow_864 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 864 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_864_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 864 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_864_ok : checkLimbsB 32 4294967296 1009 1601 864 0 (spComb 0 case6MRow_864 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_865 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 865 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_865_bind : case6MRow_865 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 865 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_865_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 865 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_865_ok : checkLimbsB 32 4294967296 1009 1601 865 0 (spComb 0 case6MRow_865 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_866 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 866 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_866_bind : case6MRow_866 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 866 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_866_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 866 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_866_ok : checkLimbsB 32 4294967296 1009 1601 866 0 (spComb 0 case6MRow_866 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_867 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 867 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_867_bind : case6MRow_867 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 867 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_867_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 867 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_867_ok : checkLimbsB 32 4294967296 1009 1601 867 0 (spComb 0 case6MRow_867 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_868 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 868 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_868_bind : case6MRow_868 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 868 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_868_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 868 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_868_ok : checkLimbsB 32 4294967296 1009 1601 868 0 (spComb 0 case6MRow_868 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_869 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 869 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_869_bind : case6MRow_869 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 869 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_869_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 869 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_869_ok : checkLimbsB 32 4294967296 1009 1601 869 0 (spComb 0 case6MRow_869 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_870 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 870 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_870_bind : case6MRow_870 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 870 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_870_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 870 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_870_ok : checkLimbsB 32 4294967296 1009 1601 870 0 (spComb 0 case6MRow_870 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_871 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 871 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_871_bind : case6MRow_871 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 871 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_871_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 871 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_871_ok : checkLimbsB 32 4294967296 1009 1601 871 0 (spComb 0 case6MRow_871 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_872 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 872 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_872_bind : case6MRow_872 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 872 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_872_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 872 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_872_ok : checkLimbsB 32 4294967296 1009 1601 872 0 (spComb 0 case6MRow_872 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_873 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 873 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_873_bind : case6MRow_873 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 873 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_873_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 873 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_873_ok : checkLimbsB 32 4294967296 1009 1601 873 0 (spComb 0 case6MRow_873 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_874 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 874 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_874_bind : case6MRow_874 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 874 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_874_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 874 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_874_ok : checkLimbsB 32 4294967296 1009 1601 874 0 (spComb 0 case6MRow_874 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_875 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 875 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_875_bind : case6MRow_875 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 875 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_875_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 875 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_875_ok : checkLimbsB 32 4294967296 1009 1601 875 0 (spComb 0 case6MRow_875 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_876 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 876 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_876_bind : case6MRow_876 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 876 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_876_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 876 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_876_ok : checkLimbsB 32 4294967296 1009 1601 876 0 (spComb 0 case6MRow_876 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_877 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 877 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_877_bind : case6MRow_877 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 877 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_877_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 877 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_877_ok : checkLimbsB 32 4294967296 1009 1601 877 0 (spComb 0 case6MRow_877 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_878 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 878 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_878_bind : case6MRow_878 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 878 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_878_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 878 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_878_ok : checkLimbsB 32 4294967296 1009 1601 878 0 (spComb 0 case6MRow_878 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_879 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 879 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_879_bind : case6MRow_879 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 879 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_879_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 879 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_879_ok : checkLimbsB 32 4294967296 1009 1601 879 0 (spComb 0 case6MRow_879 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_880 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 880 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_880_bind : case6MRow_880 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 880 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_880_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 880 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_880_ok : checkLimbsB 32 4294967296 1009 1601 880 0 (spComb 0 case6MRow_880 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_881 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 881 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_881_bind : case6MRow_881 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 881 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_881_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 881 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_881_ok : checkLimbsB 32 4294967296 1009 1601 881 0 (spComb 0 case6MRow_881 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_882 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 882 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_882_bind : case6MRow_882 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 882 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_882_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 882 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_882_ok : checkLimbsB 32 4294967296 1009 1601 882 0 (spComb 0 case6MRow_882 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_883 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 883 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_883_bind : case6MRow_883 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 883 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_883_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 883 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_883_ok : checkLimbsB 32 4294967296 1009 1601 883 0 (spComb 0 case6MRow_883 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_884 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 884 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_884_bind : case6MRow_884 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 884 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_884_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 884 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_884_ok : checkLimbsB 32 4294967296 1009 1601 884 0 (spComb 0 case6MRow_884 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_885 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 885 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_885_bind : case6MRow_885 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 885 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_885_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 885 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_885_ok : checkLimbsB 32 4294967296 1009 1601 885 0 (spComb 0 case6MRow_885 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_886 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 886 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_886_bind : case6MRow_886 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 886 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_886_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 886 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_886_ok : checkLimbsB 32 4294967296 1009 1601 886 0 (spComb 0 case6MRow_886 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_887 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 887 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_887_bind : case6MRow_887 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 887 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_887_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 887 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_887_ok : checkLimbsB 32 4294967296 1009 1601 887 0 (spComb 0 case6MRow_887 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_24 : List (List ℕ) := [
  case6MRow_856, case6MRow_857, case6MRow_858, case6MRow_859, case6MRow_860, case6MRow_861, case6MRow_862, case6MRow_863,
  case6MRow_864, case6MRow_865, case6MRow_866, case6MRow_867, case6MRow_868, case6MRow_869, case6MRow_870, case6MRow_871,
  case6MRow_872, case6MRow_873, case6MRow_874, case6MRow_875, case6MRow_876, case6MRow_877, case6MRow_878, case6MRow_879,
  case6MRow_880, case6MRow_881, case6MRow_882, case6MRow_883, case6MRow_884, case6MRow_885, case6MRow_886, case6MRow_887
]
theorem case6MRows_24_len : case6MRows_24.length = 32 := by simp only [case6MRows_24, List.length_cons, List.length_nil]

theorem case6NBound_c24 (i : ℕ) (h1 : 856 ≤ i) (h2 : i < 888) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 872
    (Packed53.rangeSplit 864
      (Packed53.rangeSplit 860
        (Packed53.rangeSplit 858
          (Packed53.rangeSplit 857
            (Packed53.rangeOne case6NBound_856_ok)
            (Packed53.rangeOne case6NBound_857_ok))
          (Packed53.rangeSplit 859
            (Packed53.rangeOne case6NBound_858_ok)
            (Packed53.rangeOne case6NBound_859_ok)))
        (Packed53.rangeSplit 862
          (Packed53.rangeSplit 861
            (Packed53.rangeOne case6NBound_860_ok)
            (Packed53.rangeOne case6NBound_861_ok))
          (Packed53.rangeSplit 863
            (Packed53.rangeOne case6NBound_862_ok)
            (Packed53.rangeOne case6NBound_863_ok))))
      (Packed53.rangeSplit 868
        (Packed53.rangeSplit 866
          (Packed53.rangeSplit 865
            (Packed53.rangeOne case6NBound_864_ok)
            (Packed53.rangeOne case6NBound_865_ok))
          (Packed53.rangeSplit 867
            (Packed53.rangeOne case6NBound_866_ok)
            (Packed53.rangeOne case6NBound_867_ok)))
        (Packed53.rangeSplit 870
          (Packed53.rangeSplit 869
            (Packed53.rangeOne case6NBound_868_ok)
            (Packed53.rangeOne case6NBound_869_ok))
          (Packed53.rangeSplit 871
            (Packed53.rangeOne case6NBound_870_ok)
            (Packed53.rangeOne case6NBound_871_ok)))))
    (Packed53.rangeSplit 880
      (Packed53.rangeSplit 876
        (Packed53.rangeSplit 874
          (Packed53.rangeSplit 873
            (Packed53.rangeOne case6NBound_872_ok)
            (Packed53.rangeOne case6NBound_873_ok))
          (Packed53.rangeSplit 875
            (Packed53.rangeOne case6NBound_874_ok)
            (Packed53.rangeOne case6NBound_875_ok)))
        (Packed53.rangeSplit 878
          (Packed53.rangeSplit 877
            (Packed53.rangeOne case6NBound_876_ok)
            (Packed53.rangeOne case6NBound_877_ok))
          (Packed53.rangeSplit 879
            (Packed53.rangeOne case6NBound_878_ok)
            (Packed53.rangeOne case6NBound_879_ok))))
      (Packed53.rangeSplit 884
        (Packed53.rangeSplit 882
          (Packed53.rangeSplit 881
            (Packed53.rangeOne case6NBound_880_ok)
            (Packed53.rangeOne case6NBound_881_ok))
          (Packed53.rangeSplit 883
            (Packed53.rangeOne case6NBound_882_ok)
            (Packed53.rangeOne case6NBound_883_ok)))
        (Packed53.rangeSplit 886
          (Packed53.rangeSplit 885
            (Packed53.rangeOne case6NBound_884_ok)
            (Packed53.rangeOne case6NBound_885_ok))
          (Packed53.rangeSplit 887
            (Packed53.rangeOne case6NBound_886_ok)
            (Packed53.rangeOne case6NBound_887_ok))))))

theorem case6MRow_bind_c24 (i : ℕ) (h1 : 856 ≤ i) (h2 : i < 888) :
    case6MRows_24.getD (i - 856) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 872
    (Packed53.rangeSplit 864
      (Packed53.rangeSplit 860
        (Packed53.rangeSplit 858
          (Packed53.rangeSplit 857
            (Packed53.rangeOne case6MRow_856_bind)
            (Packed53.rangeOne case6MRow_857_bind))
          (Packed53.rangeSplit 859
            (Packed53.rangeOne case6MRow_858_bind)
            (Packed53.rangeOne case6MRow_859_bind)))
        (Packed53.rangeSplit 862
          (Packed53.rangeSplit 861
            (Packed53.rangeOne case6MRow_860_bind)
            (Packed53.rangeOne case6MRow_861_bind))
          (Packed53.rangeSplit 863
            (Packed53.rangeOne case6MRow_862_bind)
            (Packed53.rangeOne case6MRow_863_bind))))
      (Packed53.rangeSplit 868
        (Packed53.rangeSplit 866
          (Packed53.rangeSplit 865
            (Packed53.rangeOne case6MRow_864_bind)
            (Packed53.rangeOne case6MRow_865_bind))
          (Packed53.rangeSplit 867
            (Packed53.rangeOne case6MRow_866_bind)
            (Packed53.rangeOne case6MRow_867_bind)))
        (Packed53.rangeSplit 870
          (Packed53.rangeSplit 869
            (Packed53.rangeOne case6MRow_868_bind)
            (Packed53.rangeOne case6MRow_869_bind))
          (Packed53.rangeSplit 871
            (Packed53.rangeOne case6MRow_870_bind)
            (Packed53.rangeOne case6MRow_871_bind)))))
    (Packed53.rangeSplit 880
      (Packed53.rangeSplit 876
        (Packed53.rangeSplit 874
          (Packed53.rangeSplit 873
            (Packed53.rangeOne case6MRow_872_bind)
            (Packed53.rangeOne case6MRow_873_bind))
          (Packed53.rangeSplit 875
            (Packed53.rangeOne case6MRow_874_bind)
            (Packed53.rangeOne case6MRow_875_bind)))
        (Packed53.rangeSplit 878
          (Packed53.rangeSplit 877
            (Packed53.rangeOne case6MRow_876_bind)
            (Packed53.rangeOne case6MRow_877_bind))
          (Packed53.rangeSplit 879
            (Packed53.rangeOne case6MRow_878_bind)
            (Packed53.rangeOne case6MRow_879_bind))))
      (Packed53.rangeSplit 884
        (Packed53.rangeSplit 882
          (Packed53.rangeSplit 881
            (Packed53.rangeOne case6MRow_880_bind)
            (Packed53.rangeOne case6MRow_881_bind))
          (Packed53.rangeSplit 883
            (Packed53.rangeOne case6MRow_882_bind)
            (Packed53.rangeOne case6MRow_883_bind)))
        (Packed53.rangeSplit 886
          (Packed53.rangeSplit 885
            (Packed53.rangeOne case6MRow_884_bind)
            (Packed53.rangeOne case6MRow_885_bind))
          (Packed53.rangeSplit 887
            (Packed53.rangeOne case6MRow_886_bind)
            (Packed53.rangeOne case6MRow_887_bind))))))

theorem case6Row_ok_c24 (i : ℕ) (h1 : 856 ≤ i) (h2 : i < 888) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_24.getD (i - 856) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 872
    (Packed53.rangeSplit 864
      (Packed53.rangeSplit 860
        (Packed53.rangeSplit 858
          (Packed53.rangeSplit 857
            (Packed53.rangeOne case6Row_856_ok)
            (Packed53.rangeOne case6Row_857_ok))
          (Packed53.rangeSplit 859
            (Packed53.rangeOne case6Row_858_ok)
            (Packed53.rangeOne case6Row_859_ok)))
        (Packed53.rangeSplit 862
          (Packed53.rangeSplit 861
            (Packed53.rangeOne case6Row_860_ok)
            (Packed53.rangeOne case6Row_861_ok))
          (Packed53.rangeSplit 863
            (Packed53.rangeOne case6Row_862_ok)
            (Packed53.rangeOne case6Row_863_ok))))
      (Packed53.rangeSplit 868
        (Packed53.rangeSplit 866
          (Packed53.rangeSplit 865
            (Packed53.rangeOne case6Row_864_ok)
            (Packed53.rangeOne case6Row_865_ok))
          (Packed53.rangeSplit 867
            (Packed53.rangeOne case6Row_866_ok)
            (Packed53.rangeOne case6Row_867_ok)))
        (Packed53.rangeSplit 870
          (Packed53.rangeSplit 869
            (Packed53.rangeOne case6Row_868_ok)
            (Packed53.rangeOne case6Row_869_ok))
          (Packed53.rangeSplit 871
            (Packed53.rangeOne case6Row_870_ok)
            (Packed53.rangeOne case6Row_871_ok)))))
    (Packed53.rangeSplit 880
      (Packed53.rangeSplit 876
        (Packed53.rangeSplit 874
          (Packed53.rangeSplit 873
            (Packed53.rangeOne case6Row_872_ok)
            (Packed53.rangeOne case6Row_873_ok))
          (Packed53.rangeSplit 875
            (Packed53.rangeOne case6Row_874_ok)
            (Packed53.rangeOne case6Row_875_ok)))
        (Packed53.rangeSplit 878
          (Packed53.rangeSplit 877
            (Packed53.rangeOne case6Row_876_ok)
            (Packed53.rangeOne case6Row_877_ok))
          (Packed53.rangeSplit 879
            (Packed53.rangeOne case6Row_878_ok)
            (Packed53.rangeOne case6Row_879_ok))))
      (Packed53.rangeSplit 884
        (Packed53.rangeSplit 882
          (Packed53.rangeSplit 881
            (Packed53.rangeOne case6Row_880_ok)
            (Packed53.rangeOne case6Row_881_ok))
          (Packed53.rangeSplit 883
            (Packed53.rangeOne case6Row_882_ok)
            (Packed53.rangeOne case6Row_883_ok)))
        (Packed53.rangeSplit 886
          (Packed53.rangeSplit 885
            (Packed53.rangeOne case6Row_884_ok)
            (Packed53.rangeOne case6Row_885_ok))
          (Packed53.rangeSplit 887
            (Packed53.rangeOne case6Row_886_ok)
            (Packed53.rangeOne case6Row_887_ok))))))

end Conjectures.Erdos.P931
