module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_886 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 886 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_886_bind : case7MRow_886 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 886 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_886_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 886 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_886_ok : checkLimbsB 32 4294967296 1009 1601 886 0 (spComb 0 case7MRow_886 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_887 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 887 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_887_bind : case7MRow_887 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 887 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_887_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 887 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_887_ok : checkLimbsB 32 4294967296 1009 1601 887 0 (spComb 0 case7MRow_887 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_888 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 888 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_888_bind : case7MRow_888 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 888 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_888_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 888 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_888_ok : checkLimbsB 32 4294967296 1009 1601 888 0 (spComb 0 case7MRow_888 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_889 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 889 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_889_bind : case7MRow_889 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 889 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_889_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 889 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_889_ok : checkLimbsB 32 4294967296 1009 1601 889 0 (spComb 0 case7MRow_889 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_890 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 890 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_890_bind : case7MRow_890 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 890 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_890_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 890 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_890_ok : checkLimbsB 32 4294967296 1009 1601 890 0 (spComb 0 case7MRow_890 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_891 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 891 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_891_bind : case7MRow_891 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 891 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_891_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 891 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_891_ok : checkLimbsB 32 4294967296 1009 1601 891 0 (spComb 0 case7MRow_891 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_892 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 892 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_892_bind : case7MRow_892 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 892 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_892_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 892 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_892_ok : checkLimbsB 32 4294967296 1009 1601 892 0 (spComb 0 case7MRow_892 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_893 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 893 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_893_bind : case7MRow_893 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 893 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_893_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 893 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_893_ok : checkLimbsB 32 4294967296 1009 1601 893 0 (spComb 0 case7MRow_893 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_894 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 894 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_894_bind : case7MRow_894 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 894 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_894_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 894 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_894_ok : checkLimbsB 32 4294967296 1009 1601 894 0 (spComb 0 case7MRow_894 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_895 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 895 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_895_bind : case7MRow_895 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 895 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_895_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 895 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_895_ok : checkLimbsB 32 4294967296 1009 1601 895 0 (spComb 0 case7MRow_895 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_896 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 896 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_896_bind : case7MRow_896 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 896 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_896_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 896 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_896_ok : checkLimbsB 32 4294967296 1009 1601 896 0 (spComb 0 case7MRow_896 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_897 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 897 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_897_bind : case7MRow_897 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 897 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_897_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 897 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_897_ok : checkLimbsB 32 4294967296 1009 1601 897 0 (spComb 0 case7MRow_897 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_898 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 898 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_898_bind : case7MRow_898 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 898 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_898_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 898 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_898_ok : checkLimbsB 32 4294967296 1009 1601 898 0 (spComb 0 case7MRow_898 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_899 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 899 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_899_bind : case7MRow_899 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 899 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_899_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 899 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_899_ok : checkLimbsB 32 4294967296 1009 1601 899 0 (spComb 0 case7MRow_899 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_900 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 900 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_900_bind : case7MRow_900 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 900 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_900_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 900 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_900_ok : checkLimbsB 32 4294967296 1009 1601 900 0 (spComb 0 case7MRow_900 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_901 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 901 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_901_bind : case7MRow_901 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 901 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_901_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 901 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_901_ok : checkLimbsB 32 4294967296 1009 1601 901 0 (spComb 0 case7MRow_901 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_902 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 902 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_902_bind : case7MRow_902 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 902 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_902_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 902 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_902_ok : checkLimbsB 32 4294967296 1009 1601 902 0 (spComb 0 case7MRow_902 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_903 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 903 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_903_bind : case7MRow_903 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 903 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_903_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 903 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_903_ok : checkLimbsB 32 4294967296 1009 1601 903 0 (spComb 0 case7MRow_903 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_904 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 904 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_904_bind : case7MRow_904 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 904 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_904_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 904 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_904_ok : checkLimbsB 32 4294967296 1009 1601 904 0 (spComb 0 case7MRow_904 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_905 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 905 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_905_bind : case7MRow_905 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 905 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_905_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 905 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_905_ok : checkLimbsB 32 4294967296 1009 1601 905 0 (spComb 0 case7MRow_905 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_906 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 906 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_906_bind : case7MRow_906 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 906 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_906_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 906 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_906_ok : checkLimbsB 32 4294967296 1009 1601 906 0 (spComb 0 case7MRow_906 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_907 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 907 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_907_bind : case7MRow_907 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 907 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_907_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 907 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_907_ok : checkLimbsB 32 4294967296 1009 1601 907 0 (spComb 0 case7MRow_907 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_908 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 908 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_908_bind : case7MRow_908 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 908 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_908_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 908 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_908_ok : checkLimbsB 32 4294967296 1009 1601 908 0 (spComb 0 case7MRow_908 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_909 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 909 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_909_bind : case7MRow_909 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 909 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_909_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 909 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_909_ok : checkLimbsB 32 4294967296 1009 1601 909 0 (spComb 0 case7MRow_909 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_910 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 910 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_910_bind : case7MRow_910 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 910 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_910_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 910 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_910_ok : checkLimbsB 32 4294967296 1009 1601 910 0 (spComb 0 case7MRow_910 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_911 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 911 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_911_bind : case7MRow_911 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 911 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_911_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 911 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_911_ok : checkLimbsB 32 4294967296 1009 1601 911 0 (spComb 0 case7MRow_911 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_912 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 912 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_912_bind : case7MRow_912 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 912 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_912_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 912 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_912_ok : checkLimbsB 32 4294967296 1009 1601 912 0 (spComb 0 case7MRow_912 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_913 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 913 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_913_bind : case7MRow_913 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 913 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_913_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 913 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_913_ok : checkLimbsB 32 4294967296 1009 1601 913 0 (spComb 0 case7MRow_913 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_914 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 914 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_914_bind : case7MRow_914 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 914 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_914_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 914 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_914_ok : checkLimbsB 32 4294967296 1009 1601 914 0 (spComb 0 case7MRow_914 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_915 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 915 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_915_bind : case7MRow_915 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 915 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_915_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 915 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_915_ok : checkLimbsB 32 4294967296 1009 1601 915 0 (spComb 0 case7MRow_915 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_916 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 916 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_916_bind : case7MRow_916 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 916 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_916_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 916 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_916_ok : checkLimbsB 32 4294967296 1009 1601 916 0 (spComb 0 case7MRow_916 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_917 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 917 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_917_bind : case7MRow_917 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 917 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_917_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 917 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_917_ok : checkLimbsB 32 4294967296 1009 1601 917 0 (spComb 0 case7MRow_917 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_918 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 918 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_918_bind : case7MRow_918 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 918 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_918_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 918 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_918_ok : checkLimbsB 32 4294967296 1009 1601 918 0 (spComb 0 case7MRow_918 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_25 : List (List ℕ) := [
  case7MRow_886, case7MRow_887, case7MRow_888, case7MRow_889, case7MRow_890, case7MRow_891, case7MRow_892, case7MRow_893,
  case7MRow_894, case7MRow_895, case7MRow_896, case7MRow_897, case7MRow_898, case7MRow_899, case7MRow_900, case7MRow_901,
  case7MRow_902, case7MRow_903, case7MRow_904, case7MRow_905, case7MRow_906, case7MRow_907, case7MRow_908, case7MRow_909,
  case7MRow_910, case7MRow_911, case7MRow_912, case7MRow_913, case7MRow_914, case7MRow_915, case7MRow_916, case7MRow_917,
  case7MRow_918
]
theorem case7MRows_25_len : case7MRows_25.length = 33 := by simp only [case7MRows_25, List.length_cons, List.length_nil]

theorem case7NBound_c25 (i : ℕ) (h1 : 886 ≤ i) (h2 : i < 919) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 902
    (Packed53.rangeSplit 894
      (Packed53.rangeSplit 890
        (Packed53.rangeSplit 888
          (Packed53.rangeSplit 887
            (Packed53.rangeOne case7NBound_886_ok)
            (Packed53.rangeOne case7NBound_887_ok))
          (Packed53.rangeSplit 889
            (Packed53.rangeOne case7NBound_888_ok)
            (Packed53.rangeOne case7NBound_889_ok)))
        (Packed53.rangeSplit 892
          (Packed53.rangeSplit 891
            (Packed53.rangeOne case7NBound_890_ok)
            (Packed53.rangeOne case7NBound_891_ok))
          (Packed53.rangeSplit 893
            (Packed53.rangeOne case7NBound_892_ok)
            (Packed53.rangeOne case7NBound_893_ok))))
      (Packed53.rangeSplit 898
        (Packed53.rangeSplit 896
          (Packed53.rangeSplit 895
            (Packed53.rangeOne case7NBound_894_ok)
            (Packed53.rangeOne case7NBound_895_ok))
          (Packed53.rangeSplit 897
            (Packed53.rangeOne case7NBound_896_ok)
            (Packed53.rangeOne case7NBound_897_ok)))
        (Packed53.rangeSplit 900
          (Packed53.rangeSplit 899
            (Packed53.rangeOne case7NBound_898_ok)
            (Packed53.rangeOne case7NBound_899_ok))
          (Packed53.rangeSplit 901
            (Packed53.rangeOne case7NBound_900_ok)
            (Packed53.rangeOne case7NBound_901_ok)))))
    (Packed53.rangeSplit 910
      (Packed53.rangeSplit 906
        (Packed53.rangeSplit 904
          (Packed53.rangeSplit 903
            (Packed53.rangeOne case7NBound_902_ok)
            (Packed53.rangeOne case7NBound_903_ok))
          (Packed53.rangeSplit 905
            (Packed53.rangeOne case7NBound_904_ok)
            (Packed53.rangeOne case7NBound_905_ok)))
        (Packed53.rangeSplit 908
          (Packed53.rangeSplit 907
            (Packed53.rangeOne case7NBound_906_ok)
            (Packed53.rangeOne case7NBound_907_ok))
          (Packed53.rangeSplit 909
            (Packed53.rangeOne case7NBound_908_ok)
            (Packed53.rangeOne case7NBound_909_ok))))
      (Packed53.rangeSplit 914
        (Packed53.rangeSplit 912
          (Packed53.rangeSplit 911
            (Packed53.rangeOne case7NBound_910_ok)
            (Packed53.rangeOne case7NBound_911_ok))
          (Packed53.rangeSplit 913
            (Packed53.rangeOne case7NBound_912_ok)
            (Packed53.rangeOne case7NBound_913_ok)))
        (Packed53.rangeSplit 916
          (Packed53.rangeSplit 915
            (Packed53.rangeOne case7NBound_914_ok)
            (Packed53.rangeOne case7NBound_915_ok))
          (Packed53.rangeSplit 917
            (Packed53.rangeOne case7NBound_916_ok)
            (Packed53.rangeSplit 918
              (Packed53.rangeOne case7NBound_917_ok)
              (Packed53.rangeOne case7NBound_918_ok)))))))

theorem case7MRow_bind_c25 (i : ℕ) (h1 : 886 ≤ i) (h2 : i < 919) :
    case7MRows_25.getD (i - 886) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 902
    (Packed53.rangeSplit 894
      (Packed53.rangeSplit 890
        (Packed53.rangeSplit 888
          (Packed53.rangeSplit 887
            (Packed53.rangeOne case7MRow_886_bind)
            (Packed53.rangeOne case7MRow_887_bind))
          (Packed53.rangeSplit 889
            (Packed53.rangeOne case7MRow_888_bind)
            (Packed53.rangeOne case7MRow_889_bind)))
        (Packed53.rangeSplit 892
          (Packed53.rangeSplit 891
            (Packed53.rangeOne case7MRow_890_bind)
            (Packed53.rangeOne case7MRow_891_bind))
          (Packed53.rangeSplit 893
            (Packed53.rangeOne case7MRow_892_bind)
            (Packed53.rangeOne case7MRow_893_bind))))
      (Packed53.rangeSplit 898
        (Packed53.rangeSplit 896
          (Packed53.rangeSplit 895
            (Packed53.rangeOne case7MRow_894_bind)
            (Packed53.rangeOne case7MRow_895_bind))
          (Packed53.rangeSplit 897
            (Packed53.rangeOne case7MRow_896_bind)
            (Packed53.rangeOne case7MRow_897_bind)))
        (Packed53.rangeSplit 900
          (Packed53.rangeSplit 899
            (Packed53.rangeOne case7MRow_898_bind)
            (Packed53.rangeOne case7MRow_899_bind))
          (Packed53.rangeSplit 901
            (Packed53.rangeOne case7MRow_900_bind)
            (Packed53.rangeOne case7MRow_901_bind)))))
    (Packed53.rangeSplit 910
      (Packed53.rangeSplit 906
        (Packed53.rangeSplit 904
          (Packed53.rangeSplit 903
            (Packed53.rangeOne case7MRow_902_bind)
            (Packed53.rangeOne case7MRow_903_bind))
          (Packed53.rangeSplit 905
            (Packed53.rangeOne case7MRow_904_bind)
            (Packed53.rangeOne case7MRow_905_bind)))
        (Packed53.rangeSplit 908
          (Packed53.rangeSplit 907
            (Packed53.rangeOne case7MRow_906_bind)
            (Packed53.rangeOne case7MRow_907_bind))
          (Packed53.rangeSplit 909
            (Packed53.rangeOne case7MRow_908_bind)
            (Packed53.rangeOne case7MRow_909_bind))))
      (Packed53.rangeSplit 914
        (Packed53.rangeSplit 912
          (Packed53.rangeSplit 911
            (Packed53.rangeOne case7MRow_910_bind)
            (Packed53.rangeOne case7MRow_911_bind))
          (Packed53.rangeSplit 913
            (Packed53.rangeOne case7MRow_912_bind)
            (Packed53.rangeOne case7MRow_913_bind)))
        (Packed53.rangeSplit 916
          (Packed53.rangeSplit 915
            (Packed53.rangeOne case7MRow_914_bind)
            (Packed53.rangeOne case7MRow_915_bind))
          (Packed53.rangeSplit 917
            (Packed53.rangeOne case7MRow_916_bind)
            (Packed53.rangeSplit 918
              (Packed53.rangeOne case7MRow_917_bind)
              (Packed53.rangeOne case7MRow_918_bind)))))))

theorem case7Row_ok_c25 (i : ℕ) (h1 : 886 ≤ i) (h2 : i < 919) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_25.getD (i - 886) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 902
    (Packed53.rangeSplit 894
      (Packed53.rangeSplit 890
        (Packed53.rangeSplit 888
          (Packed53.rangeSplit 887
            (Packed53.rangeOne case7Row_886_ok)
            (Packed53.rangeOne case7Row_887_ok))
          (Packed53.rangeSplit 889
            (Packed53.rangeOne case7Row_888_ok)
            (Packed53.rangeOne case7Row_889_ok)))
        (Packed53.rangeSplit 892
          (Packed53.rangeSplit 891
            (Packed53.rangeOne case7Row_890_ok)
            (Packed53.rangeOne case7Row_891_ok))
          (Packed53.rangeSplit 893
            (Packed53.rangeOne case7Row_892_ok)
            (Packed53.rangeOne case7Row_893_ok))))
      (Packed53.rangeSplit 898
        (Packed53.rangeSplit 896
          (Packed53.rangeSplit 895
            (Packed53.rangeOne case7Row_894_ok)
            (Packed53.rangeOne case7Row_895_ok))
          (Packed53.rangeSplit 897
            (Packed53.rangeOne case7Row_896_ok)
            (Packed53.rangeOne case7Row_897_ok)))
        (Packed53.rangeSplit 900
          (Packed53.rangeSplit 899
            (Packed53.rangeOne case7Row_898_ok)
            (Packed53.rangeOne case7Row_899_ok))
          (Packed53.rangeSplit 901
            (Packed53.rangeOne case7Row_900_ok)
            (Packed53.rangeOne case7Row_901_ok)))))
    (Packed53.rangeSplit 910
      (Packed53.rangeSplit 906
        (Packed53.rangeSplit 904
          (Packed53.rangeSplit 903
            (Packed53.rangeOne case7Row_902_ok)
            (Packed53.rangeOne case7Row_903_ok))
          (Packed53.rangeSplit 905
            (Packed53.rangeOne case7Row_904_ok)
            (Packed53.rangeOne case7Row_905_ok)))
        (Packed53.rangeSplit 908
          (Packed53.rangeSplit 907
            (Packed53.rangeOne case7Row_906_ok)
            (Packed53.rangeOne case7Row_907_ok))
          (Packed53.rangeSplit 909
            (Packed53.rangeOne case7Row_908_ok)
            (Packed53.rangeOne case7Row_909_ok))))
      (Packed53.rangeSplit 914
        (Packed53.rangeSplit 912
          (Packed53.rangeSplit 911
            (Packed53.rangeOne case7Row_910_ok)
            (Packed53.rangeOne case7Row_911_ok))
          (Packed53.rangeSplit 913
            (Packed53.rangeOne case7Row_912_ok)
            (Packed53.rangeOne case7Row_913_ok)))
        (Packed53.rangeSplit 916
          (Packed53.rangeSplit 915
            (Packed53.rangeOne case7Row_914_ok)
            (Packed53.rangeOne case7Row_915_ok))
          (Packed53.rangeSplit 917
            (Packed53.rangeOne case7Row_916_ok)
            (Packed53.rangeSplit 918
              (Packed53.rangeOne case7Row_917_ok)
              (Packed53.rangeOne case7Row_918_ok)))))))

end Conjectures.Erdos.P931
