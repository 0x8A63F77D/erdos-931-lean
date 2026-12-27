module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_891 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 891 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_891_bind : case9MRow_891 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 891 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_891_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 891 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_891_ok : checkLimbsB 32 4294967296 1009 1919 891 0 (spComb 0 case9MRow_891 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_892 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 892 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_892_bind : case9MRow_892 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 892 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_892_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 892 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_892_ok : checkLimbsB 32 4294967296 1009 1919 892 0 (spComb 0 case9MRow_892 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_893 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 893 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_893_bind : case9MRow_893 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 893 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_893_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 893 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_893_ok : checkLimbsB 32 4294967296 1009 1919 893 0 (spComb 0 case9MRow_893 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_894 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 894 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_894_bind : case9MRow_894 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 894 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_894_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 894 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_894_ok : checkLimbsB 32 4294967296 1009 1919 894 0 (spComb 0 case9MRow_894 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_895 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 895 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_895_bind : case9MRow_895 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 895 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_895_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 895 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_895_ok : checkLimbsB 32 4294967296 1009 1919 895 0 (spComb 0 case9MRow_895 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_896 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 896 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_896_bind : case9MRow_896 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 896 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_896_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 896 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_896_ok : checkLimbsB 32 4294967296 1009 1919 896 0 (spComb 0 case9MRow_896 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_897 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 897 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_897_bind : case9MRow_897 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 897 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_897_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 897 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_897_ok : checkLimbsB 32 4294967296 1009 1919 897 0 (spComb 0 case9MRow_897 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_898 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 898 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_898_bind : case9MRow_898 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 898 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_898_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 898 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_898_ok : checkLimbsB 32 4294967296 1009 1919 898 0 (spComb 0 case9MRow_898 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_899 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 899 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_899_bind : case9MRow_899 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 899 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_899_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 899 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_899_ok : checkLimbsB 32 4294967296 1009 1919 899 0 (spComb 0 case9MRow_899 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_900 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 900 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_900_bind : case9MRow_900 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 900 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_900_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 900 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_900_ok : checkLimbsB 32 4294967296 1009 1919 900 0 (spComb 0 case9MRow_900 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_901 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 901 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_901_bind : case9MRow_901 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 901 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_901_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 901 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_901_ok : checkLimbsB 32 4294967296 1009 1919 901 0 (spComb 0 case9MRow_901 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_902 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 902 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_902_bind : case9MRow_902 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 902 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_902_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 902 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_902_ok : checkLimbsB 32 4294967296 1009 1919 902 0 (spComb 0 case9MRow_902 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_903 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 903 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_903_bind : case9MRow_903 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 903 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_903_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 903 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_903_ok : checkLimbsB 32 4294967296 1009 1919 903 0 (spComb 0 case9MRow_903 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_904 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 904 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_904_bind : case9MRow_904 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 904 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_904_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 904 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_904_ok : checkLimbsB 32 4294967296 1009 1919 904 0 (spComb 0 case9MRow_904 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_905 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 905 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_905_bind : case9MRow_905 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 905 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_905_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 905 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_905_ok : checkLimbsB 32 4294967296 1009 1919 905 0 (spComb 0 case9MRow_905 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_906 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 906 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_906_bind : case9MRow_906 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 906 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_906_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 906 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_906_ok : checkLimbsB 32 4294967296 1009 1919 906 0 (spComb 0 case9MRow_906 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_907 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 907 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_907_bind : case9MRow_907 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 907 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_907_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 907 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_907_ok : checkLimbsB 32 4294967296 1009 1919 907 0 (spComb 0 case9MRow_907 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_908 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 908 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_908_bind : case9MRow_908 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 908 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_908_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 908 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_908_ok : checkLimbsB 32 4294967296 1009 1919 908 0 (spComb 0 case9MRow_908 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_909 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 909 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_909_bind : case9MRow_909 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 909 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_909_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 909 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_909_ok : checkLimbsB 32 4294967296 1009 1919 909 0 (spComb 0 case9MRow_909 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_910 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 910 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_910_bind : case9MRow_910 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 910 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_910_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 910 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_910_ok : checkLimbsB 32 4294967296 1009 1919 910 0 (spComb 0 case9MRow_910 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_911 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 911 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_911_bind : case9MRow_911 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 911 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_911_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 911 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_911_ok : checkLimbsB 32 4294967296 1009 1919 911 0 (spComb 0 case9MRow_911 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
