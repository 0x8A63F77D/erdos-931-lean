module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case10.FiveThreeCase10NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case10MRow_900 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 900 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_900_bind : case10MRow_900 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 900 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_900_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 900 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_900_ok : checkLimbsB 32 4294967296 1009 1017 900 0 (spComb 0 case10MRow_900 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_901 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 901 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_901_bind : case10MRow_901 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 901 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_901_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 901 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_901_ok : checkLimbsB 32 4294967296 1009 1017 901 0 (spComb 0 case10MRow_901 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_902 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 902 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_902_bind : case10MRow_902 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 902 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_902_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 902 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_902_ok : checkLimbsB 32 4294967296 1009 1017 902 0 (spComb 0 case10MRow_902 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_903 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 903 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_903_bind : case10MRow_903 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 903 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_903_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 903 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_903_ok : checkLimbsB 32 4294967296 1009 1017 903 0 (spComb 0 case10MRow_903 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_904 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 904 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_904_bind : case10MRow_904 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 904 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_904_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 904 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_904_ok : checkLimbsB 32 4294967296 1009 1017 904 0 (spComb 0 case10MRow_904 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_905 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 905 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_905_bind : case10MRow_905 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 905 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_905_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 905 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_905_ok : checkLimbsB 32 4294967296 1009 1017 905 0 (spComb 0 case10MRow_905 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_906 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 906 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_906_bind : case10MRow_906 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 906 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_906_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 906 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_906_ok : checkLimbsB 32 4294967296 1009 1017 906 0 (spComb 0 case10MRow_906 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_907 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 907 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_907_bind : case10MRow_907 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 907 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_907_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 907 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_907_ok : checkLimbsB 32 4294967296 1009 1017 907 0 (spComb 0 case10MRow_907 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_908 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 908 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_908_bind : case10MRow_908 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 908 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_908_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 908 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_908_ok : checkLimbsB 32 4294967296 1009 1017 908 0 (spComb 0 case10MRow_908 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_909 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 909 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_909_bind : case10MRow_909 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 909 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_909_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 909 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_909_ok : checkLimbsB 32 4294967296 1009 1017 909 0 (spComb 0 case10MRow_909 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_910 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 910 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_910_bind : case10MRow_910 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 910 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_910_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 910 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_910_ok : checkLimbsB 32 4294967296 1009 1017 910 0 (spComb 0 case10MRow_910 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_911 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 911 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_911_bind : case10MRow_911 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 911 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_911_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 911 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_911_ok : checkLimbsB 32 4294967296 1009 1017 911 0 (spComb 0 case10MRow_911 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_912 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 912 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_912_bind : case10MRow_912 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 912 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_912_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 912 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_912_ok : checkLimbsB 32 4294967296 1009 1017 912 0 (spComb 0 case10MRow_912 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_913 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 913 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_913_bind : case10MRow_913 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 913 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_913_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 913 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_913_ok : checkLimbsB 32 4294967296 1009 1017 913 0 (spComb 0 case10MRow_913 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_914 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 914 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_914_bind : case10MRow_914 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 914 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_914_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 914 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_914_ok : checkLimbsB 32 4294967296 1009 1017 914 0 (spComb 0 case10MRow_914 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_915 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 915 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_915_bind : case10MRow_915 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 915 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_915_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 915 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_915_ok : checkLimbsB 32 4294967296 1009 1017 915 0 (spComb 0 case10MRow_915 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_916 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 916 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_916_bind : case10MRow_916 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 916 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_916_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 916 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_916_ok : checkLimbsB 32 4294967296 1009 1017 916 0 (spComb 0 case10MRow_916 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_917 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 917 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_917_bind : case10MRow_917 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 917 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_917_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 917 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_917_ok : checkLimbsB 32 4294967296 1009 1017 917 0 (spComb 0 case10MRow_917 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_918 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 918 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_918_bind : case10MRow_918 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 918 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_918_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 918 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_918_ok : checkLimbsB 32 4294967296 1009 1017 918 0 (spComb 0 case10MRow_918 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_919 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 919 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_919_bind : case10MRow_919 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 919 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_919_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 919 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_919_ok : checkLimbsB 32 4294967296 1009 1017 919 0 (spComb 0 case10MRow_919 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_920 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 920 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_920_bind : case10MRow_920 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 920 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_920_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 920 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_920_ok : checkLimbsB 32 4294967296 1009 1017 920 0 (spComb 0 case10MRow_920 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_921 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 921 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_921_bind : case10MRow_921 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 921 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_921_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 921 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_921_ok : checkLimbsB 32 4294967296 1009 1017 921 0 (spComb 0 case10MRow_921 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_922 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 922 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_922_bind : case10MRow_922 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 922 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_922_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 922 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_922_ok : checkLimbsB 32 4294967296 1009 1017 922 0 (spComb 0 case10MRow_922 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_923 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 923 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_923_bind : case10MRow_923 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 923 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_923_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 923 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_923_ok : checkLimbsB 32 4294967296 1009 1017 923 0 (spComb 0 case10MRow_923 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_924 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 924 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_924_bind : case10MRow_924 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 924 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_924_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 924 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_924_ok : checkLimbsB 32 4294967296 1009 1017 924 0 (spComb 0 case10MRow_924 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_925 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 925 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_925_bind : case10MRow_925 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 925 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_925_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 925 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_925_ok : checkLimbsB 32 4294967296 1009 1017 925 0 (spComb 0 case10MRow_925 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_926 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 926 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_926_bind : case10MRow_926 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 926 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_926_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 926 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_926_ok : checkLimbsB 32 4294967296 1009 1017 926 0 (spComb 0 case10MRow_926 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_927 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 927 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_927_bind : case10MRow_927 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 927 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_927_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 927 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_927_ok : checkLimbsB 32 4294967296 1009 1017 927 0 (spComb 0 case10MRow_927 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_928 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 928 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_928_bind : case10MRow_928 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 928 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_928_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 928 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_928_ok : checkLimbsB 32 4294967296 1009 1017 928 0 (spComb 0 case10MRow_928 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_929 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 929 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_929_bind : case10MRow_929 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 929 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_929_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 929 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_929_ok : checkLimbsB 32 4294967296 1009 1017 929 0 (spComb 0 case10MRow_929 case10NPacked) = true := case10Product (by decide +kernel)

end Conjectures.Erdos.P931
