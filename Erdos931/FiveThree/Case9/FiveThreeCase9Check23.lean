module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_860 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 860 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_860_bind : case9MRow_860 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 860 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_860_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 860 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_860_ok : checkLimbsB 32 4294967296 1009 1919 860 0 (spComb 0 case9MRow_860 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_861 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 861 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_861_bind : case9MRow_861 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 861 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_861_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 861 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_861_ok : checkLimbsB 32 4294967296 1009 1919 861 0 (spComb 0 case9MRow_861 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_862 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 862 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_862_bind : case9MRow_862 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 862 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_862_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 862 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_862_ok : checkLimbsB 32 4294967296 1009 1919 862 0 (spComb 0 case9MRow_862 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_863 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 863 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_863_bind : case9MRow_863 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 863 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_863_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 863 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_863_ok : checkLimbsB 32 4294967296 1009 1919 863 0 (spComb 0 case9MRow_863 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_864 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 864 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_864_bind : case9MRow_864 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 864 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_864_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 864 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_864_ok : checkLimbsB 32 4294967296 1009 1919 864 0 (spComb 0 case9MRow_864 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_865 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 865 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_865_bind : case9MRow_865 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 865 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_865_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 865 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_865_ok : checkLimbsB 32 4294967296 1009 1919 865 0 (spComb 0 case9MRow_865 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_866 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 866 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_866_bind : case9MRow_866 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 866 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_866_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 866 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_866_ok : checkLimbsB 32 4294967296 1009 1919 866 0 (spComb 0 case9MRow_866 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_867 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 867 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_867_bind : case9MRow_867 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 867 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_867_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 867 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_867_ok : checkLimbsB 32 4294967296 1009 1919 867 0 (spComb 0 case9MRow_867 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_868 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 868 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_868_bind : case9MRow_868 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 868 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_868_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 868 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_868_ok : checkLimbsB 32 4294967296 1009 1919 868 0 (spComb 0 case9MRow_868 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_869 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 869 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_869_bind : case9MRow_869 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 869 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_869_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 869 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_869_ok : checkLimbsB 32 4294967296 1009 1919 869 0 (spComb 0 case9MRow_869 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_870 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 870 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_870_bind : case9MRow_870 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 870 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_870_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 870 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_870_ok : checkLimbsB 32 4294967296 1009 1919 870 0 (spComb 0 case9MRow_870 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_871 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 871 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_871_bind : case9MRow_871 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 871 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_871_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 871 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_871_ok : checkLimbsB 32 4294967296 1009 1919 871 0 (spComb 0 case9MRow_871 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_872 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 872 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_872_bind : case9MRow_872 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 872 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_872_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 872 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_872_ok : checkLimbsB 32 4294967296 1009 1919 872 0 (spComb 0 case9MRow_872 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_873 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 873 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_873_bind : case9MRow_873 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 873 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_873_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 873 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_873_ok : checkLimbsB 32 4294967296 1009 1919 873 0 (spComb 0 case9MRow_873 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_874 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 874 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_874_bind : case9MRow_874 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 874 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_874_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 874 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_874_ok : checkLimbsB 32 4294967296 1009 1919 874 0 (spComb 0 case9MRow_874 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_875 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 875 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_875_bind : case9MRow_875 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 875 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_875_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 875 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_875_ok : checkLimbsB 32 4294967296 1009 1919 875 0 (spComb 0 case9MRow_875 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_876 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 876 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_876_bind : case9MRow_876 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 876 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_876_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 876 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_876_ok : checkLimbsB 32 4294967296 1009 1919 876 0 (spComb 0 case9MRow_876 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_877 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 877 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_877_bind : case9MRow_877 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 877 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_877_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 877 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_877_ok : checkLimbsB 32 4294967296 1009 1919 877 0 (spComb 0 case9MRow_877 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_878 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 878 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_878_bind : case9MRow_878 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 878 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_878_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 878 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_878_ok : checkLimbsB 32 4294967296 1009 1919 878 0 (spComb 0 case9MRow_878 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_879 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 879 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_879_bind : case9MRow_879 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 879 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_879_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 879 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_879_ok : checkLimbsB 32 4294967296 1009 1919 879 0 (spComb 0 case9MRow_879 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_880 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 880 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_880_bind : case9MRow_880 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 880 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_880_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 880 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_880_ok : checkLimbsB 32 4294967296 1009 1919 880 0 (spComb 0 case9MRow_880 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_881 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 881 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_881_bind : case9MRow_881 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 881 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_881_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 881 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_881_ok : checkLimbsB 32 4294967296 1009 1919 881 0 (spComb 0 case9MRow_881 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_882 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 882 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_882_bind : case9MRow_882 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 882 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_882_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 882 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_882_ok : checkLimbsB 32 4294967296 1009 1919 882 0 (spComb 0 case9MRow_882 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_883 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 883 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_883_bind : case9MRow_883 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 883 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_883_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 883 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_883_ok : checkLimbsB 32 4294967296 1009 1919 883 0 (spComb 0 case9MRow_883 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_884 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 884 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_884_bind : case9MRow_884 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 884 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_884_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 884 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_884_ok : checkLimbsB 32 4294967296 1009 1919 884 0 (spComb 0 case9MRow_884 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_885 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 885 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_885_bind : case9MRow_885 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 885 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_885_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 885 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_885_ok : checkLimbsB 32 4294967296 1009 1919 885 0 (spComb 0 case9MRow_885 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_886 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 886 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_886_bind : case9MRow_886 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 886 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_886_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 886 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_886_ok : checkLimbsB 32 4294967296 1009 1919 886 0 (spComb 0 case9MRow_886 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_887 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 887 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_887_bind : case9MRow_887 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 887 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_887_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 887 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_887_ok : checkLimbsB 32 4294967296 1009 1919 887 0 (spComb 0 case9MRow_887 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_888 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 888 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_888_bind : case9MRow_888 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 888 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_888_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 888 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_888_ok : checkLimbsB 32 4294967296 1009 1919 888 0 (spComb 0 case9MRow_888 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_889 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 889 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_889_bind : case9MRow_889 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 889 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_889_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 889 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_889_ok : checkLimbsB 32 4294967296 1009 1919 889 0 (spComb 0 case9MRow_889 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_890 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 890 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_890_bind : case9MRow_890 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 890 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_890_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 890 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_890_ok : checkLimbsB 32 4294967296 1009 1919 890 0 (spComb 0 case9MRow_890 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
