module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_888 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 888 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_888_bind : case6MRow_888 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 888 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_888_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 888 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_888_ok : checkLimbsB 32 4294967296 1009 1601 888 0 (spComb 0 case6MRow_888 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_889 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 889 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_889_bind : case6MRow_889 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 889 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_889_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 889 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_889_ok : checkLimbsB 32 4294967296 1009 1601 889 0 (spComb 0 case6MRow_889 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_890 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 890 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_890_bind : case6MRow_890 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 890 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_890_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 890 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_890_ok : checkLimbsB 32 4294967296 1009 1601 890 0 (spComb 0 case6MRow_890 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_891 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 891 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_891_bind : case6MRow_891 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 891 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_891_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 891 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_891_ok : checkLimbsB 32 4294967296 1009 1601 891 0 (spComb 0 case6MRow_891 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_892 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 892 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_892_bind : case6MRow_892 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 892 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_892_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 892 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_892_ok : checkLimbsB 32 4294967296 1009 1601 892 0 (spComb 0 case6MRow_892 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_893 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 893 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_893_bind : case6MRow_893 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 893 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_893_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 893 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_893_ok : checkLimbsB 32 4294967296 1009 1601 893 0 (spComb 0 case6MRow_893 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_894 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 894 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_894_bind : case6MRow_894 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 894 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_894_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 894 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_894_ok : checkLimbsB 32 4294967296 1009 1601 894 0 (spComb 0 case6MRow_894 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_895 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 895 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_895_bind : case6MRow_895 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 895 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_895_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 895 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_895_ok : checkLimbsB 32 4294967296 1009 1601 895 0 (spComb 0 case6MRow_895 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_896 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 896 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_896_bind : case6MRow_896 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 896 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_896_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 896 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_896_ok : checkLimbsB 32 4294967296 1009 1601 896 0 (spComb 0 case6MRow_896 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_897 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 897 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_897_bind : case6MRow_897 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 897 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_897_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 897 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_897_ok : checkLimbsB 32 4294967296 1009 1601 897 0 (spComb 0 case6MRow_897 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_898 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 898 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_898_bind : case6MRow_898 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 898 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_898_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 898 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_898_ok : checkLimbsB 32 4294967296 1009 1601 898 0 (spComb 0 case6MRow_898 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_899 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 899 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_899_bind : case6MRow_899 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 899 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_899_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 899 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_899_ok : checkLimbsB 32 4294967296 1009 1601 899 0 (spComb 0 case6MRow_899 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_900 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 900 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_900_bind : case6MRow_900 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 900 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_900_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 900 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_900_ok : checkLimbsB 32 4294967296 1009 1601 900 0 (spComb 0 case6MRow_900 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_901 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 901 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_901_bind : case6MRow_901 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 901 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_901_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 901 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_901_ok : checkLimbsB 32 4294967296 1009 1601 901 0 (spComb 0 case6MRow_901 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_902 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 902 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_902_bind : case6MRow_902 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 902 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_902_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 902 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_902_ok : checkLimbsB 32 4294967296 1009 1601 902 0 (spComb 0 case6MRow_902 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_903 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 903 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_903_bind : case6MRow_903 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 903 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_903_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 903 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_903_ok : checkLimbsB 32 4294967296 1009 1601 903 0 (spComb 0 case6MRow_903 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_904 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 904 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_904_bind : case6MRow_904 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 904 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_904_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 904 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_904_ok : checkLimbsB 32 4294967296 1009 1601 904 0 (spComb 0 case6MRow_904 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_905 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 905 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_905_bind : case6MRow_905 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 905 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_905_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 905 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_905_ok : checkLimbsB 32 4294967296 1009 1601 905 0 (spComb 0 case6MRow_905 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_906 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 906 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_906_bind : case6MRow_906 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 906 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_906_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 906 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_906_ok : checkLimbsB 32 4294967296 1009 1601 906 0 (spComb 0 case6MRow_906 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_907 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 907 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_907_bind : case6MRow_907 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 907 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_907_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 907 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_907_ok : checkLimbsB 32 4294967296 1009 1601 907 0 (spComb 0 case6MRow_907 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_908 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 908 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_908_bind : case6MRow_908 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 908 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_908_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 908 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_908_ok : checkLimbsB 32 4294967296 1009 1601 908 0 (spComb 0 case6MRow_908 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_909 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 909 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_909_bind : case6MRow_909 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 909 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_909_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 909 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_909_ok : checkLimbsB 32 4294967296 1009 1601 909 0 (spComb 0 case6MRow_909 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_910 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 910 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_910_bind : case6MRow_910 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 910 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_910_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 910 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_910_ok : checkLimbsB 32 4294967296 1009 1601 910 0 (spComb 0 case6MRow_910 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_911 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 911 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_911_bind : case6MRow_911 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 911 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_911_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 911 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_911_ok : checkLimbsB 32 4294967296 1009 1601 911 0 (spComb 0 case6MRow_911 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_912 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 912 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_912_bind : case6MRow_912 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 912 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_912_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 912 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_912_ok : checkLimbsB 32 4294967296 1009 1601 912 0 (spComb 0 case6MRow_912 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_913 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 913 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_913_bind : case6MRow_913 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 913 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_913_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 913 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_913_ok : checkLimbsB 32 4294967296 1009 1601 913 0 (spComb 0 case6MRow_913 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_914 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 914 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_914_bind : case6MRow_914 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 914 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_914_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 914 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_914_ok : checkLimbsB 32 4294967296 1009 1601 914 0 (spComb 0 case6MRow_914 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_915 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 915 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_915_bind : case6MRow_915 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 915 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_915_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 915 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_915_ok : checkLimbsB 32 4294967296 1009 1601 915 0 (spComb 0 case6MRow_915 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_916 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 916 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_916_bind : case6MRow_916 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 916 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_916_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 916 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_916_ok : checkLimbsB 32 4294967296 1009 1601 916 0 (spComb 0 case6MRow_916 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_917 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 917 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_917_bind : case6MRow_917 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 917 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_917_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 917 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_917_ok : checkLimbsB 32 4294967296 1009 1601 917 0 (spComb 0 case6MRow_917 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_918 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 918 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_918_bind : case6MRow_918 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 918 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_918_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 918 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_918_ok : checkLimbsB 32 4294967296 1009 1601 918 0 (spComb 0 case6MRow_918 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_919 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 919 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_919_bind : case6MRow_919 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 919 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_919_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 919 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_919_ok : checkLimbsB 32 4294967296 1009 1601 919 0 (spComb 0 case6MRow_919 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_920 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 920 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_920_bind : case6MRow_920 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 920 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_920_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 920 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_920_ok : checkLimbsB 32 4294967296 1009 1601 920 0 (spComb 0 case6MRow_920 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_921 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 921 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_921_bind : case6MRow_921 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 921 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_921_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 921 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_921_ok : checkLimbsB 32 4294967296 1009 1601 921 0 (spComb 0 case6MRow_921 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_25 : List (List ℕ) := [
  case6MRow_888, case6MRow_889, case6MRow_890, case6MRow_891, case6MRow_892, case6MRow_893, case6MRow_894, case6MRow_895,
  case6MRow_896, case6MRow_897, case6MRow_898, case6MRow_899, case6MRow_900, case6MRow_901, case6MRow_902, case6MRow_903,
  case6MRow_904, case6MRow_905, case6MRow_906, case6MRow_907, case6MRow_908, case6MRow_909, case6MRow_910, case6MRow_911,
  case6MRow_912, case6MRow_913, case6MRow_914, case6MRow_915, case6MRow_916, case6MRow_917, case6MRow_918, case6MRow_919,
  case6MRow_920, case6MRow_921
]
theorem case6MRows_25_len : case6MRows_25.length = 34 := by simp only [case6MRows_25, List.length_cons, List.length_nil]

theorem case6NBound_c25 (i : ℕ) (h1 : 888 ≤ i) (h2 : i < 922) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 905
    (Packed53.rangeSplit 896
      (Packed53.rangeSplit 892
        (Packed53.rangeSplit 890
          (Packed53.rangeSplit 889
            (Packed53.rangeOne case6NBound_888_ok)
            (Packed53.rangeOne case6NBound_889_ok))
          (Packed53.rangeSplit 891
            (Packed53.rangeOne case6NBound_890_ok)
            (Packed53.rangeOne case6NBound_891_ok)))
        (Packed53.rangeSplit 894
          (Packed53.rangeSplit 893
            (Packed53.rangeOne case6NBound_892_ok)
            (Packed53.rangeOne case6NBound_893_ok))
          (Packed53.rangeSplit 895
            (Packed53.rangeOne case6NBound_894_ok)
            (Packed53.rangeOne case6NBound_895_ok))))
      (Packed53.rangeSplit 900
        (Packed53.rangeSplit 898
          (Packed53.rangeSplit 897
            (Packed53.rangeOne case6NBound_896_ok)
            (Packed53.rangeOne case6NBound_897_ok))
          (Packed53.rangeSplit 899
            (Packed53.rangeOne case6NBound_898_ok)
            (Packed53.rangeOne case6NBound_899_ok)))
        (Packed53.rangeSplit 902
          (Packed53.rangeSplit 901
            (Packed53.rangeOne case6NBound_900_ok)
            (Packed53.rangeOne case6NBound_901_ok))
          (Packed53.rangeSplit 903
            (Packed53.rangeOne case6NBound_902_ok)
            (Packed53.rangeSplit 904
              (Packed53.rangeOne case6NBound_903_ok)
              (Packed53.rangeOne case6NBound_904_ok))))))
    (Packed53.rangeSplit 913
      (Packed53.rangeSplit 909
        (Packed53.rangeSplit 907
          (Packed53.rangeSplit 906
            (Packed53.rangeOne case6NBound_905_ok)
            (Packed53.rangeOne case6NBound_906_ok))
          (Packed53.rangeSplit 908
            (Packed53.rangeOne case6NBound_907_ok)
            (Packed53.rangeOne case6NBound_908_ok)))
        (Packed53.rangeSplit 911
          (Packed53.rangeSplit 910
            (Packed53.rangeOne case6NBound_909_ok)
            (Packed53.rangeOne case6NBound_910_ok))
          (Packed53.rangeSplit 912
            (Packed53.rangeOne case6NBound_911_ok)
            (Packed53.rangeOne case6NBound_912_ok))))
      (Packed53.rangeSplit 917
        (Packed53.rangeSplit 915
          (Packed53.rangeSplit 914
            (Packed53.rangeOne case6NBound_913_ok)
            (Packed53.rangeOne case6NBound_914_ok))
          (Packed53.rangeSplit 916
            (Packed53.rangeOne case6NBound_915_ok)
            (Packed53.rangeOne case6NBound_916_ok)))
        (Packed53.rangeSplit 919
          (Packed53.rangeSplit 918
            (Packed53.rangeOne case6NBound_917_ok)
            (Packed53.rangeOne case6NBound_918_ok))
          (Packed53.rangeSplit 920
            (Packed53.rangeOne case6NBound_919_ok)
            (Packed53.rangeSplit 921
              (Packed53.rangeOne case6NBound_920_ok)
              (Packed53.rangeOne case6NBound_921_ok)))))))

theorem case6MRow_bind_c25 (i : ℕ) (h1 : 888 ≤ i) (h2 : i < 922) :
    case6MRows_25.getD (i - 888) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 905
    (Packed53.rangeSplit 896
      (Packed53.rangeSplit 892
        (Packed53.rangeSplit 890
          (Packed53.rangeSplit 889
            (Packed53.rangeOne case6MRow_888_bind)
            (Packed53.rangeOne case6MRow_889_bind))
          (Packed53.rangeSplit 891
            (Packed53.rangeOne case6MRow_890_bind)
            (Packed53.rangeOne case6MRow_891_bind)))
        (Packed53.rangeSplit 894
          (Packed53.rangeSplit 893
            (Packed53.rangeOne case6MRow_892_bind)
            (Packed53.rangeOne case6MRow_893_bind))
          (Packed53.rangeSplit 895
            (Packed53.rangeOne case6MRow_894_bind)
            (Packed53.rangeOne case6MRow_895_bind))))
      (Packed53.rangeSplit 900
        (Packed53.rangeSplit 898
          (Packed53.rangeSplit 897
            (Packed53.rangeOne case6MRow_896_bind)
            (Packed53.rangeOne case6MRow_897_bind))
          (Packed53.rangeSplit 899
            (Packed53.rangeOne case6MRow_898_bind)
            (Packed53.rangeOne case6MRow_899_bind)))
        (Packed53.rangeSplit 902
          (Packed53.rangeSplit 901
            (Packed53.rangeOne case6MRow_900_bind)
            (Packed53.rangeOne case6MRow_901_bind))
          (Packed53.rangeSplit 903
            (Packed53.rangeOne case6MRow_902_bind)
            (Packed53.rangeSplit 904
              (Packed53.rangeOne case6MRow_903_bind)
              (Packed53.rangeOne case6MRow_904_bind))))))
    (Packed53.rangeSplit 913
      (Packed53.rangeSplit 909
        (Packed53.rangeSplit 907
          (Packed53.rangeSplit 906
            (Packed53.rangeOne case6MRow_905_bind)
            (Packed53.rangeOne case6MRow_906_bind))
          (Packed53.rangeSplit 908
            (Packed53.rangeOne case6MRow_907_bind)
            (Packed53.rangeOne case6MRow_908_bind)))
        (Packed53.rangeSplit 911
          (Packed53.rangeSplit 910
            (Packed53.rangeOne case6MRow_909_bind)
            (Packed53.rangeOne case6MRow_910_bind))
          (Packed53.rangeSplit 912
            (Packed53.rangeOne case6MRow_911_bind)
            (Packed53.rangeOne case6MRow_912_bind))))
      (Packed53.rangeSplit 917
        (Packed53.rangeSplit 915
          (Packed53.rangeSplit 914
            (Packed53.rangeOne case6MRow_913_bind)
            (Packed53.rangeOne case6MRow_914_bind))
          (Packed53.rangeSplit 916
            (Packed53.rangeOne case6MRow_915_bind)
            (Packed53.rangeOne case6MRow_916_bind)))
        (Packed53.rangeSplit 919
          (Packed53.rangeSplit 918
            (Packed53.rangeOne case6MRow_917_bind)
            (Packed53.rangeOne case6MRow_918_bind))
          (Packed53.rangeSplit 920
            (Packed53.rangeOne case6MRow_919_bind)
            (Packed53.rangeSplit 921
              (Packed53.rangeOne case6MRow_920_bind)
              (Packed53.rangeOne case6MRow_921_bind)))))))

theorem case6Row_ok_c25 (i : ℕ) (h1 : 888 ≤ i) (h2 : i < 922) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_25.getD (i - 888) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 905
    (Packed53.rangeSplit 896
      (Packed53.rangeSplit 892
        (Packed53.rangeSplit 890
          (Packed53.rangeSplit 889
            (Packed53.rangeOne case6Row_888_ok)
            (Packed53.rangeOne case6Row_889_ok))
          (Packed53.rangeSplit 891
            (Packed53.rangeOne case6Row_890_ok)
            (Packed53.rangeOne case6Row_891_ok)))
        (Packed53.rangeSplit 894
          (Packed53.rangeSplit 893
            (Packed53.rangeOne case6Row_892_ok)
            (Packed53.rangeOne case6Row_893_ok))
          (Packed53.rangeSplit 895
            (Packed53.rangeOne case6Row_894_ok)
            (Packed53.rangeOne case6Row_895_ok))))
      (Packed53.rangeSplit 900
        (Packed53.rangeSplit 898
          (Packed53.rangeSplit 897
            (Packed53.rangeOne case6Row_896_ok)
            (Packed53.rangeOne case6Row_897_ok))
          (Packed53.rangeSplit 899
            (Packed53.rangeOne case6Row_898_ok)
            (Packed53.rangeOne case6Row_899_ok)))
        (Packed53.rangeSplit 902
          (Packed53.rangeSplit 901
            (Packed53.rangeOne case6Row_900_ok)
            (Packed53.rangeOne case6Row_901_ok))
          (Packed53.rangeSplit 903
            (Packed53.rangeOne case6Row_902_ok)
            (Packed53.rangeSplit 904
              (Packed53.rangeOne case6Row_903_ok)
              (Packed53.rangeOne case6Row_904_ok))))))
    (Packed53.rangeSplit 913
      (Packed53.rangeSplit 909
        (Packed53.rangeSplit 907
          (Packed53.rangeSplit 906
            (Packed53.rangeOne case6Row_905_ok)
            (Packed53.rangeOne case6Row_906_ok))
          (Packed53.rangeSplit 908
            (Packed53.rangeOne case6Row_907_ok)
            (Packed53.rangeOne case6Row_908_ok)))
        (Packed53.rangeSplit 911
          (Packed53.rangeSplit 910
            (Packed53.rangeOne case6Row_909_ok)
            (Packed53.rangeOne case6Row_910_ok))
          (Packed53.rangeSplit 912
            (Packed53.rangeOne case6Row_911_ok)
            (Packed53.rangeOne case6Row_912_ok))))
      (Packed53.rangeSplit 917
        (Packed53.rangeSplit 915
          (Packed53.rangeSplit 914
            (Packed53.rangeOne case6Row_913_ok)
            (Packed53.rangeOne case6Row_914_ok))
          (Packed53.rangeSplit 916
            (Packed53.rangeOne case6Row_915_ok)
            (Packed53.rangeOne case6Row_916_ok)))
        (Packed53.rangeSplit 919
          (Packed53.rangeSplit 918
            (Packed53.rangeOne case6Row_917_ok)
            (Packed53.rangeOne case6Row_918_ok))
          (Packed53.rangeSplit 920
            (Packed53.rangeOne case6Row_919_ok)
            (Packed53.rangeSplit 921
              (Packed53.rangeOne case6Row_920_ok)
              (Packed53.rangeOne case6Row_921_ok)))))))

end Conjectures.Erdos.P931
