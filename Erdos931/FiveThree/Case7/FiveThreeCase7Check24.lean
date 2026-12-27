module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_854 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 854 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_854_bind : case7MRow_854 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 854 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_854_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 854 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_854_ok : checkLimbsB 32 4294967296 1009 1601 854 0 (spComb 0 case7MRow_854 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_855 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 855 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_855_bind : case7MRow_855 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 855 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_855_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 855 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_855_ok : checkLimbsB 32 4294967296 1009 1601 855 0 (spComb 0 case7MRow_855 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_856 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 856 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_856_bind : case7MRow_856 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 856 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_856_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 856 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_856_ok : checkLimbsB 32 4294967296 1009 1601 856 0 (spComb 0 case7MRow_856 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_857 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 857 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_857_bind : case7MRow_857 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 857 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_857_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 857 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_857_ok : checkLimbsB 32 4294967296 1009 1601 857 0 (spComb 0 case7MRow_857 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_858 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 858 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_858_bind : case7MRow_858 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 858 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_858_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 858 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_858_ok : checkLimbsB 32 4294967296 1009 1601 858 0 (spComb 0 case7MRow_858 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_859 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 859 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_859_bind : case7MRow_859 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 859 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_859_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 859 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_859_ok : checkLimbsB 32 4294967296 1009 1601 859 0 (spComb 0 case7MRow_859 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_860 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 860 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_860_bind : case7MRow_860 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 860 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_860_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 860 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_860_ok : checkLimbsB 32 4294967296 1009 1601 860 0 (spComb 0 case7MRow_860 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_861 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 861 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_861_bind : case7MRow_861 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 861 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_861_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 861 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_861_ok : checkLimbsB 32 4294967296 1009 1601 861 0 (spComb 0 case7MRow_861 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_862 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 862 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_862_bind : case7MRow_862 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 862 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_862_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 862 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_862_ok : checkLimbsB 32 4294967296 1009 1601 862 0 (spComb 0 case7MRow_862 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_863 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 863 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_863_bind : case7MRow_863 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 863 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_863_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 863 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_863_ok : checkLimbsB 32 4294967296 1009 1601 863 0 (spComb 0 case7MRow_863 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_864 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 864 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_864_bind : case7MRow_864 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 864 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_864_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 864 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_864_ok : checkLimbsB 32 4294967296 1009 1601 864 0 (spComb 0 case7MRow_864 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_865 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 865 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_865_bind : case7MRow_865 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 865 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_865_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 865 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_865_ok : checkLimbsB 32 4294967296 1009 1601 865 0 (spComb 0 case7MRow_865 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_866 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 866 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_866_bind : case7MRow_866 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 866 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_866_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 866 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_866_ok : checkLimbsB 32 4294967296 1009 1601 866 0 (spComb 0 case7MRow_866 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_867 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 867 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_867_bind : case7MRow_867 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 867 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_867_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 867 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_867_ok : checkLimbsB 32 4294967296 1009 1601 867 0 (spComb 0 case7MRow_867 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_868 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 868 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_868_bind : case7MRow_868 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 868 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_868_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 868 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_868_ok : checkLimbsB 32 4294967296 1009 1601 868 0 (spComb 0 case7MRow_868 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_869 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 869 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_869_bind : case7MRow_869 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 869 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_869_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 869 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_869_ok : checkLimbsB 32 4294967296 1009 1601 869 0 (spComb 0 case7MRow_869 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_870 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 870 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_870_bind : case7MRow_870 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 870 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_870_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 870 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_870_ok : checkLimbsB 32 4294967296 1009 1601 870 0 (spComb 0 case7MRow_870 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_871 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 871 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_871_bind : case7MRow_871 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 871 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_871_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 871 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_871_ok : checkLimbsB 32 4294967296 1009 1601 871 0 (spComb 0 case7MRow_871 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_872 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 872 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_872_bind : case7MRow_872 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 872 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_872_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 872 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_872_ok : checkLimbsB 32 4294967296 1009 1601 872 0 (spComb 0 case7MRow_872 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_873 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 873 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_873_bind : case7MRow_873 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 873 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_873_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 873 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_873_ok : checkLimbsB 32 4294967296 1009 1601 873 0 (spComb 0 case7MRow_873 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_874 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 874 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_874_bind : case7MRow_874 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 874 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_874_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 874 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_874_ok : checkLimbsB 32 4294967296 1009 1601 874 0 (spComb 0 case7MRow_874 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_875 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 875 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_875_bind : case7MRow_875 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 875 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_875_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 875 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_875_ok : checkLimbsB 32 4294967296 1009 1601 875 0 (spComb 0 case7MRow_875 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_876 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 876 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_876_bind : case7MRow_876 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 876 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_876_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 876 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_876_ok : checkLimbsB 32 4294967296 1009 1601 876 0 (spComb 0 case7MRow_876 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_877 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 877 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_877_bind : case7MRow_877 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 877 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_877_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 877 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_877_ok : checkLimbsB 32 4294967296 1009 1601 877 0 (spComb 0 case7MRow_877 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_878 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 878 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_878_bind : case7MRow_878 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 878 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_878_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 878 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_878_ok : checkLimbsB 32 4294967296 1009 1601 878 0 (spComb 0 case7MRow_878 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_879 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 879 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_879_bind : case7MRow_879 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 879 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_879_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 879 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_879_ok : checkLimbsB 32 4294967296 1009 1601 879 0 (spComb 0 case7MRow_879 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_880 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 880 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_880_bind : case7MRow_880 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 880 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_880_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 880 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_880_ok : checkLimbsB 32 4294967296 1009 1601 880 0 (spComb 0 case7MRow_880 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_881 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 881 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_881_bind : case7MRow_881 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 881 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_881_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 881 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_881_ok : checkLimbsB 32 4294967296 1009 1601 881 0 (spComb 0 case7MRow_881 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_882 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 882 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_882_bind : case7MRow_882 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 882 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_882_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 882 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_882_ok : checkLimbsB 32 4294967296 1009 1601 882 0 (spComb 0 case7MRow_882 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_883 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 883 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_883_bind : case7MRow_883 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 883 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_883_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 883 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_883_ok : checkLimbsB 32 4294967296 1009 1601 883 0 (spComb 0 case7MRow_883 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_884 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 884 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_884_bind : case7MRow_884 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 884 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_884_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 884 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_884_ok : checkLimbsB 32 4294967296 1009 1601 884 0 (spComb 0 case7MRow_884 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_885 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 885 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_885_bind : case7MRow_885 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 885 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_885_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 885 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_885_ok : checkLimbsB 32 4294967296 1009 1601 885 0 (spComb 0 case7MRow_885 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_24 : List (List ℕ) := [
  case7MRow_854, case7MRow_855, case7MRow_856, case7MRow_857, case7MRow_858, case7MRow_859, case7MRow_860, case7MRow_861,
  case7MRow_862, case7MRow_863, case7MRow_864, case7MRow_865, case7MRow_866, case7MRow_867, case7MRow_868, case7MRow_869,
  case7MRow_870, case7MRow_871, case7MRow_872, case7MRow_873, case7MRow_874, case7MRow_875, case7MRow_876, case7MRow_877,
  case7MRow_878, case7MRow_879, case7MRow_880, case7MRow_881, case7MRow_882, case7MRow_883, case7MRow_884, case7MRow_885
]
theorem case7MRows_24_len : case7MRows_24.length = 32 := by simp only [case7MRows_24, List.length_cons, List.length_nil]

theorem case7NBound_c24 (i : ℕ) (h1 : 854 ≤ i) (h2 : i < 886) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 870
    (Packed53.rangeSplit 862
      (Packed53.rangeSplit 858
        (Packed53.rangeSplit 856
          (Packed53.rangeSplit 855
            (Packed53.rangeOne case7NBound_854_ok)
            (Packed53.rangeOne case7NBound_855_ok))
          (Packed53.rangeSplit 857
            (Packed53.rangeOne case7NBound_856_ok)
            (Packed53.rangeOne case7NBound_857_ok)))
        (Packed53.rangeSplit 860
          (Packed53.rangeSplit 859
            (Packed53.rangeOne case7NBound_858_ok)
            (Packed53.rangeOne case7NBound_859_ok))
          (Packed53.rangeSplit 861
            (Packed53.rangeOne case7NBound_860_ok)
            (Packed53.rangeOne case7NBound_861_ok))))
      (Packed53.rangeSplit 866
        (Packed53.rangeSplit 864
          (Packed53.rangeSplit 863
            (Packed53.rangeOne case7NBound_862_ok)
            (Packed53.rangeOne case7NBound_863_ok))
          (Packed53.rangeSplit 865
            (Packed53.rangeOne case7NBound_864_ok)
            (Packed53.rangeOne case7NBound_865_ok)))
        (Packed53.rangeSplit 868
          (Packed53.rangeSplit 867
            (Packed53.rangeOne case7NBound_866_ok)
            (Packed53.rangeOne case7NBound_867_ok))
          (Packed53.rangeSplit 869
            (Packed53.rangeOne case7NBound_868_ok)
            (Packed53.rangeOne case7NBound_869_ok)))))
    (Packed53.rangeSplit 878
      (Packed53.rangeSplit 874
        (Packed53.rangeSplit 872
          (Packed53.rangeSplit 871
            (Packed53.rangeOne case7NBound_870_ok)
            (Packed53.rangeOne case7NBound_871_ok))
          (Packed53.rangeSplit 873
            (Packed53.rangeOne case7NBound_872_ok)
            (Packed53.rangeOne case7NBound_873_ok)))
        (Packed53.rangeSplit 876
          (Packed53.rangeSplit 875
            (Packed53.rangeOne case7NBound_874_ok)
            (Packed53.rangeOne case7NBound_875_ok))
          (Packed53.rangeSplit 877
            (Packed53.rangeOne case7NBound_876_ok)
            (Packed53.rangeOne case7NBound_877_ok))))
      (Packed53.rangeSplit 882
        (Packed53.rangeSplit 880
          (Packed53.rangeSplit 879
            (Packed53.rangeOne case7NBound_878_ok)
            (Packed53.rangeOne case7NBound_879_ok))
          (Packed53.rangeSplit 881
            (Packed53.rangeOne case7NBound_880_ok)
            (Packed53.rangeOne case7NBound_881_ok)))
        (Packed53.rangeSplit 884
          (Packed53.rangeSplit 883
            (Packed53.rangeOne case7NBound_882_ok)
            (Packed53.rangeOne case7NBound_883_ok))
          (Packed53.rangeSplit 885
            (Packed53.rangeOne case7NBound_884_ok)
            (Packed53.rangeOne case7NBound_885_ok))))))

theorem case7MRow_bind_c24 (i : ℕ) (h1 : 854 ≤ i) (h2 : i < 886) :
    case7MRows_24.getD (i - 854) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 870
    (Packed53.rangeSplit 862
      (Packed53.rangeSplit 858
        (Packed53.rangeSplit 856
          (Packed53.rangeSplit 855
            (Packed53.rangeOne case7MRow_854_bind)
            (Packed53.rangeOne case7MRow_855_bind))
          (Packed53.rangeSplit 857
            (Packed53.rangeOne case7MRow_856_bind)
            (Packed53.rangeOne case7MRow_857_bind)))
        (Packed53.rangeSplit 860
          (Packed53.rangeSplit 859
            (Packed53.rangeOne case7MRow_858_bind)
            (Packed53.rangeOne case7MRow_859_bind))
          (Packed53.rangeSplit 861
            (Packed53.rangeOne case7MRow_860_bind)
            (Packed53.rangeOne case7MRow_861_bind))))
      (Packed53.rangeSplit 866
        (Packed53.rangeSplit 864
          (Packed53.rangeSplit 863
            (Packed53.rangeOne case7MRow_862_bind)
            (Packed53.rangeOne case7MRow_863_bind))
          (Packed53.rangeSplit 865
            (Packed53.rangeOne case7MRow_864_bind)
            (Packed53.rangeOne case7MRow_865_bind)))
        (Packed53.rangeSplit 868
          (Packed53.rangeSplit 867
            (Packed53.rangeOne case7MRow_866_bind)
            (Packed53.rangeOne case7MRow_867_bind))
          (Packed53.rangeSplit 869
            (Packed53.rangeOne case7MRow_868_bind)
            (Packed53.rangeOne case7MRow_869_bind)))))
    (Packed53.rangeSplit 878
      (Packed53.rangeSplit 874
        (Packed53.rangeSplit 872
          (Packed53.rangeSplit 871
            (Packed53.rangeOne case7MRow_870_bind)
            (Packed53.rangeOne case7MRow_871_bind))
          (Packed53.rangeSplit 873
            (Packed53.rangeOne case7MRow_872_bind)
            (Packed53.rangeOne case7MRow_873_bind)))
        (Packed53.rangeSplit 876
          (Packed53.rangeSplit 875
            (Packed53.rangeOne case7MRow_874_bind)
            (Packed53.rangeOne case7MRow_875_bind))
          (Packed53.rangeSplit 877
            (Packed53.rangeOne case7MRow_876_bind)
            (Packed53.rangeOne case7MRow_877_bind))))
      (Packed53.rangeSplit 882
        (Packed53.rangeSplit 880
          (Packed53.rangeSplit 879
            (Packed53.rangeOne case7MRow_878_bind)
            (Packed53.rangeOne case7MRow_879_bind))
          (Packed53.rangeSplit 881
            (Packed53.rangeOne case7MRow_880_bind)
            (Packed53.rangeOne case7MRow_881_bind)))
        (Packed53.rangeSplit 884
          (Packed53.rangeSplit 883
            (Packed53.rangeOne case7MRow_882_bind)
            (Packed53.rangeOne case7MRow_883_bind))
          (Packed53.rangeSplit 885
            (Packed53.rangeOne case7MRow_884_bind)
            (Packed53.rangeOne case7MRow_885_bind))))))

theorem case7Row_ok_c24 (i : ℕ) (h1 : 854 ≤ i) (h2 : i < 886) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_24.getD (i - 854) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 870
    (Packed53.rangeSplit 862
      (Packed53.rangeSplit 858
        (Packed53.rangeSplit 856
          (Packed53.rangeSplit 855
            (Packed53.rangeOne case7Row_854_ok)
            (Packed53.rangeOne case7Row_855_ok))
          (Packed53.rangeSplit 857
            (Packed53.rangeOne case7Row_856_ok)
            (Packed53.rangeOne case7Row_857_ok)))
        (Packed53.rangeSplit 860
          (Packed53.rangeSplit 859
            (Packed53.rangeOne case7Row_858_ok)
            (Packed53.rangeOne case7Row_859_ok))
          (Packed53.rangeSplit 861
            (Packed53.rangeOne case7Row_860_ok)
            (Packed53.rangeOne case7Row_861_ok))))
      (Packed53.rangeSplit 866
        (Packed53.rangeSplit 864
          (Packed53.rangeSplit 863
            (Packed53.rangeOne case7Row_862_ok)
            (Packed53.rangeOne case7Row_863_ok))
          (Packed53.rangeSplit 865
            (Packed53.rangeOne case7Row_864_ok)
            (Packed53.rangeOne case7Row_865_ok)))
        (Packed53.rangeSplit 868
          (Packed53.rangeSplit 867
            (Packed53.rangeOne case7Row_866_ok)
            (Packed53.rangeOne case7Row_867_ok))
          (Packed53.rangeSplit 869
            (Packed53.rangeOne case7Row_868_ok)
            (Packed53.rangeOne case7Row_869_ok)))))
    (Packed53.rangeSplit 878
      (Packed53.rangeSplit 874
        (Packed53.rangeSplit 872
          (Packed53.rangeSplit 871
            (Packed53.rangeOne case7Row_870_ok)
            (Packed53.rangeOne case7Row_871_ok))
          (Packed53.rangeSplit 873
            (Packed53.rangeOne case7Row_872_ok)
            (Packed53.rangeOne case7Row_873_ok)))
        (Packed53.rangeSplit 876
          (Packed53.rangeSplit 875
            (Packed53.rangeOne case7Row_874_ok)
            (Packed53.rangeOne case7Row_875_ok))
          (Packed53.rangeSplit 877
            (Packed53.rangeOne case7Row_876_ok)
            (Packed53.rangeOne case7Row_877_ok))))
      (Packed53.rangeSplit 882
        (Packed53.rangeSplit 880
          (Packed53.rangeSplit 879
            (Packed53.rangeOne case7Row_878_ok)
            (Packed53.rangeOne case7Row_879_ok))
          (Packed53.rangeSplit 881
            (Packed53.rangeOne case7Row_880_ok)
            (Packed53.rangeOne case7Row_881_ok)))
        (Packed53.rangeSplit 884
          (Packed53.rangeSplit 883
            (Packed53.rangeOne case7Row_882_ok)
            (Packed53.rangeOne case7Row_883_ok))
          (Packed53.rangeSplit 885
            (Packed53.rangeOne case7Row_884_ok)
            (Packed53.rangeOne case7Row_885_ok))))))

end Conjectures.Erdos.P931
