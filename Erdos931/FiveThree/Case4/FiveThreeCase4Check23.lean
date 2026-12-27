module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_855 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 855 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_855_bind : case4MRow_855 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 855 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_855_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 855 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_855_ok : checkLimbsB 32 4294967296 1009 1664 855 0 (spComb 0 case4MRow_855 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_856 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 856 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_856_bind : case4MRow_856 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 856 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_856_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 856 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_856_ok : checkLimbsB 32 4294967296 1009 1664 856 0 (spComb 0 case4MRow_856 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_857 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 857 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_857_bind : case4MRow_857 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 857 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_857_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 857 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_857_ok : checkLimbsB 32 4294967296 1009 1664 857 0 (spComb 0 case4MRow_857 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_858 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 858 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_858_bind : case4MRow_858 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 858 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_858_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 858 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_858_ok : checkLimbsB 32 4294967296 1009 1664 858 0 (spComb 0 case4MRow_858 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_859 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 859 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_859_bind : case4MRow_859 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 859 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_859_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 859 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_859_ok : checkLimbsB 32 4294967296 1009 1664 859 0 (spComb 0 case4MRow_859 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_860 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 860 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_860_bind : case4MRow_860 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 860 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_860_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 860 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_860_ok : checkLimbsB 32 4294967296 1009 1664 860 0 (spComb 0 case4MRow_860 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_861 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 861 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_861_bind : case4MRow_861 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 861 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_861_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 861 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_861_ok : checkLimbsB 32 4294967296 1009 1664 861 0 (spComb 0 case4MRow_861 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_862 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 862 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_862_bind : case4MRow_862 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 862 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_862_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 862 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_862_ok : checkLimbsB 32 4294967296 1009 1664 862 0 (spComb 0 case4MRow_862 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_863 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 863 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_863_bind : case4MRow_863 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 863 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_863_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 863 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_863_ok : checkLimbsB 32 4294967296 1009 1664 863 0 (spComb 0 case4MRow_863 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_864 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 864 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_864_bind : case4MRow_864 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 864 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_864_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 864 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_864_ok : checkLimbsB 32 4294967296 1009 1664 864 0 (spComb 0 case4MRow_864 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_865 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 865 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_865_bind : case4MRow_865 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 865 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_865_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 865 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_865_ok : checkLimbsB 32 4294967296 1009 1664 865 0 (spComb 0 case4MRow_865 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_866 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 866 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_866_bind : case4MRow_866 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 866 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_866_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 866 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_866_ok : checkLimbsB 32 4294967296 1009 1664 866 0 (spComb 0 case4MRow_866 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_867 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 867 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_867_bind : case4MRow_867 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 867 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_867_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 867 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_867_ok : checkLimbsB 32 4294967296 1009 1664 867 0 (spComb 0 case4MRow_867 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_868 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 868 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_868_bind : case4MRow_868 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 868 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_868_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 868 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_868_ok : checkLimbsB 32 4294967296 1009 1664 868 0 (spComb 0 case4MRow_868 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_869 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 869 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_869_bind : case4MRow_869 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 869 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_869_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 869 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_869_ok : checkLimbsB 32 4294967296 1009 1664 869 0 (spComb 0 case4MRow_869 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_870 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 870 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_870_bind : case4MRow_870 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 870 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_870_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 870 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_870_ok : checkLimbsB 32 4294967296 1009 1664 870 0 (spComb 0 case4MRow_870 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_871 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 871 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_871_bind : case4MRow_871 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 871 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_871_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 871 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_871_ok : checkLimbsB 32 4294967296 1009 1664 871 0 (spComb 0 case4MRow_871 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_872 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 872 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_872_bind : case4MRow_872 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 872 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_872_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 872 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_872_ok : checkLimbsB 32 4294967296 1009 1664 872 0 (spComb 0 case4MRow_872 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_873 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 873 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_873_bind : case4MRow_873 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 873 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_873_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 873 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_873_ok : checkLimbsB 32 4294967296 1009 1664 873 0 (spComb 0 case4MRow_873 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_874 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 874 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_874_bind : case4MRow_874 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 874 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_874_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 874 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_874_ok : checkLimbsB 32 4294967296 1009 1664 874 0 (spComb 0 case4MRow_874 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_875 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 875 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_875_bind : case4MRow_875 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 875 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_875_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 875 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_875_ok : checkLimbsB 32 4294967296 1009 1664 875 0 (spComb 0 case4MRow_875 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_876 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 876 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_876_bind : case4MRow_876 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 876 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_876_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 876 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_876_ok : checkLimbsB 32 4294967296 1009 1664 876 0 (spComb 0 case4MRow_876 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_877 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 877 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_877_bind : case4MRow_877 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 877 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_877_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 877 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_877_ok : checkLimbsB 32 4294967296 1009 1664 877 0 (spComb 0 case4MRow_877 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_878 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 878 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_878_bind : case4MRow_878 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 878 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_878_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 878 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_878_ok : checkLimbsB 32 4294967296 1009 1664 878 0 (spComb 0 case4MRow_878 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_879 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 879 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_879_bind : case4MRow_879 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 879 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_879_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 879 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_879_ok : checkLimbsB 32 4294967296 1009 1664 879 0 (spComb 0 case4MRow_879 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_880 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 880 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_880_bind : case4MRow_880 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 880 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_880_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 880 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_880_ok : checkLimbsB 32 4294967296 1009 1664 880 0 (spComb 0 case4MRow_880 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_23 : List (List ℕ) := [
  case4MRow_855, case4MRow_856, case4MRow_857, case4MRow_858, case4MRow_859, case4MRow_860, case4MRow_861, case4MRow_862,
  case4MRow_863, case4MRow_864, case4MRow_865, case4MRow_866, case4MRow_867, case4MRow_868, case4MRow_869, case4MRow_870,
  case4MRow_871, case4MRow_872, case4MRow_873, case4MRow_874, case4MRow_875, case4MRow_876, case4MRow_877, case4MRow_878,
  case4MRow_879, case4MRow_880
]
theorem case4MRows_23_len : case4MRows_23.length = 26 := by simp only [case4MRows_23, List.length_cons, List.length_nil]

theorem case4NBound_c23 (i : ℕ) (h1 : 855 ≤ i) (h2 : i < 881) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 868
    (Packed53.rangeSplit 861
      (Packed53.rangeSplit 858
        (Packed53.rangeSplit 856
          (Packed53.rangeOne case4NBound_855_ok)
          (Packed53.rangeSplit 857
            (Packed53.rangeOne case4NBound_856_ok)
            (Packed53.rangeOne case4NBound_857_ok)))
        (Packed53.rangeSplit 859
          (Packed53.rangeOne case4NBound_858_ok)
          (Packed53.rangeSplit 860
            (Packed53.rangeOne case4NBound_859_ok)
            (Packed53.rangeOne case4NBound_860_ok))))
      (Packed53.rangeSplit 864
        (Packed53.rangeSplit 862
          (Packed53.rangeOne case4NBound_861_ok)
          (Packed53.rangeSplit 863
            (Packed53.rangeOne case4NBound_862_ok)
            (Packed53.rangeOne case4NBound_863_ok)))
        (Packed53.rangeSplit 866
          (Packed53.rangeSplit 865
            (Packed53.rangeOne case4NBound_864_ok)
            (Packed53.rangeOne case4NBound_865_ok))
          (Packed53.rangeSplit 867
            (Packed53.rangeOne case4NBound_866_ok)
            (Packed53.rangeOne case4NBound_867_ok)))))
    (Packed53.rangeSplit 874
      (Packed53.rangeSplit 871
        (Packed53.rangeSplit 869
          (Packed53.rangeOne case4NBound_868_ok)
          (Packed53.rangeSplit 870
            (Packed53.rangeOne case4NBound_869_ok)
            (Packed53.rangeOne case4NBound_870_ok)))
        (Packed53.rangeSplit 872
          (Packed53.rangeOne case4NBound_871_ok)
          (Packed53.rangeSplit 873
            (Packed53.rangeOne case4NBound_872_ok)
            (Packed53.rangeOne case4NBound_873_ok))))
      (Packed53.rangeSplit 877
        (Packed53.rangeSplit 875
          (Packed53.rangeOne case4NBound_874_ok)
          (Packed53.rangeSplit 876
            (Packed53.rangeOne case4NBound_875_ok)
            (Packed53.rangeOne case4NBound_876_ok)))
        (Packed53.rangeSplit 879
          (Packed53.rangeSplit 878
            (Packed53.rangeOne case4NBound_877_ok)
            (Packed53.rangeOne case4NBound_878_ok))
          (Packed53.rangeSplit 880
            (Packed53.rangeOne case4NBound_879_ok)
            (Packed53.rangeOne case4NBound_880_ok))))))

theorem case4MRow_bind_c23 (i : ℕ) (h1 : 855 ≤ i) (h2 : i < 881) :
    case4MRows_23.getD (i - 855) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 868
    (Packed53.rangeSplit 861
      (Packed53.rangeSplit 858
        (Packed53.rangeSplit 856
          (Packed53.rangeOne case4MRow_855_bind)
          (Packed53.rangeSplit 857
            (Packed53.rangeOne case4MRow_856_bind)
            (Packed53.rangeOne case4MRow_857_bind)))
        (Packed53.rangeSplit 859
          (Packed53.rangeOne case4MRow_858_bind)
          (Packed53.rangeSplit 860
            (Packed53.rangeOne case4MRow_859_bind)
            (Packed53.rangeOne case4MRow_860_bind))))
      (Packed53.rangeSplit 864
        (Packed53.rangeSplit 862
          (Packed53.rangeOne case4MRow_861_bind)
          (Packed53.rangeSplit 863
            (Packed53.rangeOne case4MRow_862_bind)
            (Packed53.rangeOne case4MRow_863_bind)))
        (Packed53.rangeSplit 866
          (Packed53.rangeSplit 865
            (Packed53.rangeOne case4MRow_864_bind)
            (Packed53.rangeOne case4MRow_865_bind))
          (Packed53.rangeSplit 867
            (Packed53.rangeOne case4MRow_866_bind)
            (Packed53.rangeOne case4MRow_867_bind)))))
    (Packed53.rangeSplit 874
      (Packed53.rangeSplit 871
        (Packed53.rangeSplit 869
          (Packed53.rangeOne case4MRow_868_bind)
          (Packed53.rangeSplit 870
            (Packed53.rangeOne case4MRow_869_bind)
            (Packed53.rangeOne case4MRow_870_bind)))
        (Packed53.rangeSplit 872
          (Packed53.rangeOne case4MRow_871_bind)
          (Packed53.rangeSplit 873
            (Packed53.rangeOne case4MRow_872_bind)
            (Packed53.rangeOne case4MRow_873_bind))))
      (Packed53.rangeSplit 877
        (Packed53.rangeSplit 875
          (Packed53.rangeOne case4MRow_874_bind)
          (Packed53.rangeSplit 876
            (Packed53.rangeOne case4MRow_875_bind)
            (Packed53.rangeOne case4MRow_876_bind)))
        (Packed53.rangeSplit 879
          (Packed53.rangeSplit 878
            (Packed53.rangeOne case4MRow_877_bind)
            (Packed53.rangeOne case4MRow_878_bind))
          (Packed53.rangeSplit 880
            (Packed53.rangeOne case4MRow_879_bind)
            (Packed53.rangeOne case4MRow_880_bind))))))

theorem case4Row_ok_c23 (i : ℕ) (h1 : 855 ≤ i) (h2 : i < 881) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_23.getD (i - 855) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 868
    (Packed53.rangeSplit 861
      (Packed53.rangeSplit 858
        (Packed53.rangeSplit 856
          (Packed53.rangeOne case4Row_855_ok)
          (Packed53.rangeSplit 857
            (Packed53.rangeOne case4Row_856_ok)
            (Packed53.rangeOne case4Row_857_ok)))
        (Packed53.rangeSplit 859
          (Packed53.rangeOne case4Row_858_ok)
          (Packed53.rangeSplit 860
            (Packed53.rangeOne case4Row_859_ok)
            (Packed53.rangeOne case4Row_860_ok))))
      (Packed53.rangeSplit 864
        (Packed53.rangeSplit 862
          (Packed53.rangeOne case4Row_861_ok)
          (Packed53.rangeSplit 863
            (Packed53.rangeOne case4Row_862_ok)
            (Packed53.rangeOne case4Row_863_ok)))
        (Packed53.rangeSplit 866
          (Packed53.rangeSplit 865
            (Packed53.rangeOne case4Row_864_ok)
            (Packed53.rangeOne case4Row_865_ok))
          (Packed53.rangeSplit 867
            (Packed53.rangeOne case4Row_866_ok)
            (Packed53.rangeOne case4Row_867_ok)))))
    (Packed53.rangeSplit 874
      (Packed53.rangeSplit 871
        (Packed53.rangeSplit 869
          (Packed53.rangeOne case4Row_868_ok)
          (Packed53.rangeSplit 870
            (Packed53.rangeOne case4Row_869_ok)
            (Packed53.rangeOne case4Row_870_ok)))
        (Packed53.rangeSplit 872
          (Packed53.rangeOne case4Row_871_ok)
          (Packed53.rangeSplit 873
            (Packed53.rangeOne case4Row_872_ok)
            (Packed53.rangeOne case4Row_873_ok))))
      (Packed53.rangeSplit 877
        (Packed53.rangeSplit 875
          (Packed53.rangeOne case4Row_874_ok)
          (Packed53.rangeSplit 876
            (Packed53.rangeOne case4Row_875_ok)
            (Packed53.rangeOne case4Row_876_ok)))
        (Packed53.rangeSplit 879
          (Packed53.rangeSplit 878
            (Packed53.rangeOne case4Row_877_ok)
            (Packed53.rangeOne case4Row_878_ok))
          (Packed53.rangeSplit 880
            (Packed53.rangeOne case4Row_879_ok)
            (Packed53.rangeOne case4Row_880_ok))))))

end Conjectures.Erdos.P931
