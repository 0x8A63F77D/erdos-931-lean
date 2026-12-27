module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case8.FiveThreeCase8NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case8MRow_863 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 863 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_863_bind : case8MRow_863 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 863 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_863_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 863 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_863_ok : checkLimbsB 32 4294967296 1009 1286 863 0 (spComb 0 case8MRow_863 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_864 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 864 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_864_bind : case8MRow_864 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 864 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_864_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 864 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_864_ok : checkLimbsB 32 4294967296 1009 1286 864 0 (spComb 0 case8MRow_864 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_865 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 865 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_865_bind : case8MRow_865 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 865 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_865_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 865 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_865_ok : checkLimbsB 32 4294967296 1009 1286 865 0 (spComb 0 case8MRow_865 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_866 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 866 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_866_bind : case8MRow_866 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 866 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_866_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 866 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_866_ok : checkLimbsB 32 4294967296 1009 1286 866 0 (spComb 0 case8MRow_866 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_867 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 867 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_867_bind : case8MRow_867 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 867 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_867_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 867 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_867_ok : checkLimbsB 32 4294967296 1009 1286 867 0 (spComb 0 case8MRow_867 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_868 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 868 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_868_bind : case8MRow_868 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 868 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_868_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 868 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_868_ok : checkLimbsB 32 4294967296 1009 1286 868 0 (spComb 0 case8MRow_868 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_869 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 869 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_869_bind : case8MRow_869 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 869 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_869_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 869 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_869_ok : checkLimbsB 32 4294967296 1009 1286 869 0 (spComb 0 case8MRow_869 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_870 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 870 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_870_bind : case8MRow_870 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 870 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_870_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 870 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_870_ok : checkLimbsB 32 4294967296 1009 1286 870 0 (spComb 0 case8MRow_870 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_871 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 871 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_871_bind : case8MRow_871 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 871 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_871_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 871 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_871_ok : checkLimbsB 32 4294967296 1009 1286 871 0 (spComb 0 case8MRow_871 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_872 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 872 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_872_bind : case8MRow_872 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 872 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_872_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 872 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_872_ok : checkLimbsB 32 4294967296 1009 1286 872 0 (spComb 0 case8MRow_872 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_873 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 873 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_873_bind : case8MRow_873 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 873 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_873_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 873 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_873_ok : checkLimbsB 32 4294967296 1009 1286 873 0 (spComb 0 case8MRow_873 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_874 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 874 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_874_bind : case8MRow_874 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 874 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_874_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 874 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_874_ok : checkLimbsB 32 4294967296 1009 1286 874 0 (spComb 0 case8MRow_874 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_875 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 875 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_875_bind : case8MRow_875 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 875 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_875_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 875 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_875_ok : checkLimbsB 32 4294967296 1009 1286 875 0 (spComb 0 case8MRow_875 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_876 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 876 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_876_bind : case8MRow_876 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 876 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_876_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 876 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_876_ok : checkLimbsB 32 4294967296 1009 1286 876 0 (spComb 0 case8MRow_876 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_877 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 877 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_877_bind : case8MRow_877 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 877 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_877_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 877 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_877_ok : checkLimbsB 32 4294967296 1009 1286 877 0 (spComb 0 case8MRow_877 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_878 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 878 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_878_bind : case8MRow_878 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 878 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_878_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 878 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_878_ok : checkLimbsB 32 4294967296 1009 1286 878 0 (spComb 0 case8MRow_878 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_879 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 879 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_879_bind : case8MRow_879 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 879 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_879_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 879 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_879_ok : checkLimbsB 32 4294967296 1009 1286 879 0 (spComb 0 case8MRow_879 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_880 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 880 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_880_bind : case8MRow_880 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 880 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_880_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 880 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_880_ok : checkLimbsB 32 4294967296 1009 1286 880 0 (spComb 0 case8MRow_880 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_881 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 881 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_881_bind : case8MRow_881 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 881 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_881_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 881 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_881_ok : checkLimbsB 32 4294967296 1009 1286 881 0 (spComb 0 case8MRow_881 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_882 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 882 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_882_bind : case8MRow_882 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 882 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_882_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 882 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_882_ok : checkLimbsB 32 4294967296 1009 1286 882 0 (spComb 0 case8MRow_882 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_883 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 883 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_883_bind : case8MRow_883 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 883 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_883_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 883 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_883_ok : checkLimbsB 32 4294967296 1009 1286 883 0 (spComb 0 case8MRow_883 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_884 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 884 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_884_bind : case8MRow_884 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 884 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_884_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 884 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_884_ok : checkLimbsB 32 4294967296 1009 1286 884 0 (spComb 0 case8MRow_884 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_885 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 885 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_885_bind : case8MRow_885 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 885 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_885_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 885 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_885_ok : checkLimbsB 32 4294967296 1009 1286 885 0 (spComb 0 case8MRow_885 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_886 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 886 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_886_bind : case8MRow_886 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 886 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_886_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 886 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_886_ok : checkLimbsB 32 4294967296 1009 1286 886 0 (spComb 0 case8MRow_886 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_887 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 887 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_887_bind : case8MRow_887 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 887 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_887_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 887 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_887_ok : checkLimbsB 32 4294967296 1009 1286 887 0 (spComb 0 case8MRow_887 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_888 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 888 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_888_bind : case8MRow_888 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 888 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_888_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 888 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_888_ok : checkLimbsB 32 4294967296 1009 1286 888 0 (spComb 0 case8MRow_888 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_889 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 889 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_889_bind : case8MRow_889 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 889 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_889_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 889 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_889_ok : checkLimbsB 32 4294967296 1009 1286 889 0 (spComb 0 case8MRow_889 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_890 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 890 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_890_bind : case8MRow_890 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 890 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_890_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 890 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_890_ok : checkLimbsB 32 4294967296 1009 1286 890 0 (spComb 0 case8MRow_890 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_891 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 891 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_891_bind : case8MRow_891 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 891 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_891_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 891 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_891_ok : checkLimbsB 32 4294967296 1009 1286 891 0 (spComb 0 case8MRow_891 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_892 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 892 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_892_bind : case8MRow_892 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 892 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_892_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 892 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_892_ok : checkLimbsB 32 4294967296 1009 1286 892 0 (spComb 0 case8MRow_892 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_893 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 893 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_893_bind : case8MRow_893 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 893 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_893_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 893 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_893_ok : checkLimbsB 32 4294967296 1009 1286 893 0 (spComb 0 case8MRow_893 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_894 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 894 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_894_bind : case8MRow_894 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 894 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_894_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 894 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_894_ok : checkLimbsB 32 4294967296 1009 1286 894 0 (spComb 0 case8MRow_894 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRows_18 : List (List ℕ) := [
  case8MRow_863, case8MRow_864, case8MRow_865, case8MRow_866, case8MRow_867, case8MRow_868, case8MRow_869, case8MRow_870,
  case8MRow_871, case8MRow_872, case8MRow_873, case8MRow_874, case8MRow_875, case8MRow_876, case8MRow_877, case8MRow_878,
  case8MRow_879, case8MRow_880, case8MRow_881, case8MRow_882, case8MRow_883, case8MRow_884, case8MRow_885, case8MRow_886,
  case8MRow_887, case8MRow_888, case8MRow_889, case8MRow_890, case8MRow_891, case8MRow_892, case8MRow_893, case8MRow_894
]
theorem case8MRows_18_len : case8MRows_18.length = 32 := by simp only [case8MRows_18, List.length_cons, List.length_nil]

theorem case8NBound_c18 (i : ℕ) (h1 : 863 ≤ i) (h2 : i < 895) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 879
    (Packed53.rangeSplit 871
      (Packed53.rangeSplit 867
        (Packed53.rangeSplit 865
          (Packed53.rangeSplit 864
            (Packed53.rangeOne case8NBound_863_ok)
            (Packed53.rangeOne case8NBound_864_ok))
          (Packed53.rangeSplit 866
            (Packed53.rangeOne case8NBound_865_ok)
            (Packed53.rangeOne case8NBound_866_ok)))
        (Packed53.rangeSplit 869
          (Packed53.rangeSplit 868
            (Packed53.rangeOne case8NBound_867_ok)
            (Packed53.rangeOne case8NBound_868_ok))
          (Packed53.rangeSplit 870
            (Packed53.rangeOne case8NBound_869_ok)
            (Packed53.rangeOne case8NBound_870_ok))))
      (Packed53.rangeSplit 875
        (Packed53.rangeSplit 873
          (Packed53.rangeSplit 872
            (Packed53.rangeOne case8NBound_871_ok)
            (Packed53.rangeOne case8NBound_872_ok))
          (Packed53.rangeSplit 874
            (Packed53.rangeOne case8NBound_873_ok)
            (Packed53.rangeOne case8NBound_874_ok)))
        (Packed53.rangeSplit 877
          (Packed53.rangeSplit 876
            (Packed53.rangeOne case8NBound_875_ok)
            (Packed53.rangeOne case8NBound_876_ok))
          (Packed53.rangeSplit 878
            (Packed53.rangeOne case8NBound_877_ok)
            (Packed53.rangeOne case8NBound_878_ok)))))
    (Packed53.rangeSplit 887
      (Packed53.rangeSplit 883
        (Packed53.rangeSplit 881
          (Packed53.rangeSplit 880
            (Packed53.rangeOne case8NBound_879_ok)
            (Packed53.rangeOne case8NBound_880_ok))
          (Packed53.rangeSplit 882
            (Packed53.rangeOne case8NBound_881_ok)
            (Packed53.rangeOne case8NBound_882_ok)))
        (Packed53.rangeSplit 885
          (Packed53.rangeSplit 884
            (Packed53.rangeOne case8NBound_883_ok)
            (Packed53.rangeOne case8NBound_884_ok))
          (Packed53.rangeSplit 886
            (Packed53.rangeOne case8NBound_885_ok)
            (Packed53.rangeOne case8NBound_886_ok))))
      (Packed53.rangeSplit 891
        (Packed53.rangeSplit 889
          (Packed53.rangeSplit 888
            (Packed53.rangeOne case8NBound_887_ok)
            (Packed53.rangeOne case8NBound_888_ok))
          (Packed53.rangeSplit 890
            (Packed53.rangeOne case8NBound_889_ok)
            (Packed53.rangeOne case8NBound_890_ok)))
        (Packed53.rangeSplit 893
          (Packed53.rangeSplit 892
            (Packed53.rangeOne case8NBound_891_ok)
            (Packed53.rangeOne case8NBound_892_ok))
          (Packed53.rangeSplit 894
            (Packed53.rangeOne case8NBound_893_ok)
            (Packed53.rangeOne case8NBound_894_ok))))))

theorem case8MRow_bind_c18 (i : ℕ) (h1 : 863 ≤ i) (h2 : i < 895) :
    case8MRows_18.getD (i - 863) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 879
    (Packed53.rangeSplit 871
      (Packed53.rangeSplit 867
        (Packed53.rangeSplit 865
          (Packed53.rangeSplit 864
            (Packed53.rangeOne case8MRow_863_bind)
            (Packed53.rangeOne case8MRow_864_bind))
          (Packed53.rangeSplit 866
            (Packed53.rangeOne case8MRow_865_bind)
            (Packed53.rangeOne case8MRow_866_bind)))
        (Packed53.rangeSplit 869
          (Packed53.rangeSplit 868
            (Packed53.rangeOne case8MRow_867_bind)
            (Packed53.rangeOne case8MRow_868_bind))
          (Packed53.rangeSplit 870
            (Packed53.rangeOne case8MRow_869_bind)
            (Packed53.rangeOne case8MRow_870_bind))))
      (Packed53.rangeSplit 875
        (Packed53.rangeSplit 873
          (Packed53.rangeSplit 872
            (Packed53.rangeOne case8MRow_871_bind)
            (Packed53.rangeOne case8MRow_872_bind))
          (Packed53.rangeSplit 874
            (Packed53.rangeOne case8MRow_873_bind)
            (Packed53.rangeOne case8MRow_874_bind)))
        (Packed53.rangeSplit 877
          (Packed53.rangeSplit 876
            (Packed53.rangeOne case8MRow_875_bind)
            (Packed53.rangeOne case8MRow_876_bind))
          (Packed53.rangeSplit 878
            (Packed53.rangeOne case8MRow_877_bind)
            (Packed53.rangeOne case8MRow_878_bind)))))
    (Packed53.rangeSplit 887
      (Packed53.rangeSplit 883
        (Packed53.rangeSplit 881
          (Packed53.rangeSplit 880
            (Packed53.rangeOne case8MRow_879_bind)
            (Packed53.rangeOne case8MRow_880_bind))
          (Packed53.rangeSplit 882
            (Packed53.rangeOne case8MRow_881_bind)
            (Packed53.rangeOne case8MRow_882_bind)))
        (Packed53.rangeSplit 885
          (Packed53.rangeSplit 884
            (Packed53.rangeOne case8MRow_883_bind)
            (Packed53.rangeOne case8MRow_884_bind))
          (Packed53.rangeSplit 886
            (Packed53.rangeOne case8MRow_885_bind)
            (Packed53.rangeOne case8MRow_886_bind))))
      (Packed53.rangeSplit 891
        (Packed53.rangeSplit 889
          (Packed53.rangeSplit 888
            (Packed53.rangeOne case8MRow_887_bind)
            (Packed53.rangeOne case8MRow_888_bind))
          (Packed53.rangeSplit 890
            (Packed53.rangeOne case8MRow_889_bind)
            (Packed53.rangeOne case8MRow_890_bind)))
        (Packed53.rangeSplit 893
          (Packed53.rangeSplit 892
            (Packed53.rangeOne case8MRow_891_bind)
            (Packed53.rangeOne case8MRow_892_bind))
          (Packed53.rangeSplit 894
            (Packed53.rangeOne case8MRow_893_bind)
            (Packed53.rangeOne case8MRow_894_bind))))))

theorem case8Row_ok_c18 (i : ℕ) (h1 : 863 ≤ i) (h2 : i < 895) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MRows_18.getD (i - 863) []) case8NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 879
    (Packed53.rangeSplit 871
      (Packed53.rangeSplit 867
        (Packed53.rangeSplit 865
          (Packed53.rangeSplit 864
            (Packed53.rangeOne case8Row_863_ok)
            (Packed53.rangeOne case8Row_864_ok))
          (Packed53.rangeSplit 866
            (Packed53.rangeOne case8Row_865_ok)
            (Packed53.rangeOne case8Row_866_ok)))
        (Packed53.rangeSplit 869
          (Packed53.rangeSplit 868
            (Packed53.rangeOne case8Row_867_ok)
            (Packed53.rangeOne case8Row_868_ok))
          (Packed53.rangeSplit 870
            (Packed53.rangeOne case8Row_869_ok)
            (Packed53.rangeOne case8Row_870_ok))))
      (Packed53.rangeSplit 875
        (Packed53.rangeSplit 873
          (Packed53.rangeSplit 872
            (Packed53.rangeOne case8Row_871_ok)
            (Packed53.rangeOne case8Row_872_ok))
          (Packed53.rangeSplit 874
            (Packed53.rangeOne case8Row_873_ok)
            (Packed53.rangeOne case8Row_874_ok)))
        (Packed53.rangeSplit 877
          (Packed53.rangeSplit 876
            (Packed53.rangeOne case8Row_875_ok)
            (Packed53.rangeOne case8Row_876_ok))
          (Packed53.rangeSplit 878
            (Packed53.rangeOne case8Row_877_ok)
            (Packed53.rangeOne case8Row_878_ok)))))
    (Packed53.rangeSplit 887
      (Packed53.rangeSplit 883
        (Packed53.rangeSplit 881
          (Packed53.rangeSplit 880
            (Packed53.rangeOne case8Row_879_ok)
            (Packed53.rangeOne case8Row_880_ok))
          (Packed53.rangeSplit 882
            (Packed53.rangeOne case8Row_881_ok)
            (Packed53.rangeOne case8Row_882_ok)))
        (Packed53.rangeSplit 885
          (Packed53.rangeSplit 884
            (Packed53.rangeOne case8Row_883_ok)
            (Packed53.rangeOne case8Row_884_ok))
          (Packed53.rangeSplit 886
            (Packed53.rangeOne case8Row_885_ok)
            (Packed53.rangeOne case8Row_886_ok))))
      (Packed53.rangeSplit 891
        (Packed53.rangeSplit 889
          (Packed53.rangeSplit 888
            (Packed53.rangeOne case8Row_887_ok)
            (Packed53.rangeOne case8Row_888_ok))
          (Packed53.rangeSplit 890
            (Packed53.rangeOne case8Row_889_ok)
            (Packed53.rangeOne case8Row_890_ok)))
        (Packed53.rangeSplit 893
          (Packed53.rangeSplit 892
            (Packed53.rangeOne case8Row_891_ok)
            (Packed53.rangeOne case8Row_892_ok))
          (Packed53.rangeSplit 894
            (Packed53.rangeOne case8Row_893_ok)
            (Packed53.rangeOne case8Row_894_ok))))))

end Conjectures.Erdos.P931
