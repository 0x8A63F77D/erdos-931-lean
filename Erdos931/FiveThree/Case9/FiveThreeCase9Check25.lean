module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_912 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 912 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_912_bind : case9MRow_912 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 912 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_912_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 912 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_912_ok : checkLimbsB 32 4294967296 1009 1919 912 0 (spComb 0 case9MRow_912 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_913 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 913 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_913_bind : case9MRow_913 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 913 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_913_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 913 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_913_ok : checkLimbsB 32 4294967296 1009 1919 913 0 (spComb 0 case9MRow_913 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_914 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 914 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_914_bind : case9MRow_914 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 914 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_914_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 914 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_914_ok : checkLimbsB 32 4294967296 1009 1919 914 0 (spComb 0 case9MRow_914 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_915 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 915 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_915_bind : case9MRow_915 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 915 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_915_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 915 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_915_ok : checkLimbsB 32 4294967296 1009 1919 915 0 (spComb 0 case9MRow_915 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_916 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 916 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_916_bind : case9MRow_916 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 916 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_916_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 916 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_916_ok : checkLimbsB 32 4294967296 1009 1919 916 0 (spComb 0 case9MRow_916 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_917 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 917 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_917_bind : case9MRow_917 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 917 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_917_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 917 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_917_ok : checkLimbsB 32 4294967296 1009 1919 917 0 (spComb 0 case9MRow_917 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_918 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 918 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_918_bind : case9MRow_918 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 918 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_918_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 918 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_918_ok : checkLimbsB 32 4294967296 1009 1919 918 0 (spComb 0 case9MRow_918 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_919 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 919 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_919_bind : case9MRow_919 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 919 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_919_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 919 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_919_ok : checkLimbsB 32 4294967296 1009 1919 919 0 (spComb 0 case9MRow_919 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_920 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 920 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_920_bind : case9MRow_920 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 920 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_920_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 920 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_920_ok : checkLimbsB 32 4294967296 1009 1919 920 0 (spComb 0 case9MRow_920 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_921 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 921 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_921_bind : case9MRow_921 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 921 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_921_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 921 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_921_ok : checkLimbsB 32 4294967296 1009 1919 921 0 (spComb 0 case9MRow_921 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_922 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 922 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_922_bind : case9MRow_922 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 922 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_922_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 922 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_922_ok : checkLimbsB 32 4294967296 1009 1919 922 0 (spComb 0 case9MRow_922 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_923 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 923 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_923_bind : case9MRow_923 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 923 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_923_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 923 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_923_ok : checkLimbsB 32 4294967296 1009 1919 923 0 (spComb 0 case9MRow_923 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_924 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 924 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_924_bind : case9MRow_924 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 924 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_924_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 924 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_924_ok : checkLimbsB 32 4294967296 1009 1919 924 0 (spComb 0 case9MRow_924 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_925 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 925 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_925_bind : case9MRow_925 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 925 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_925_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 925 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_925_ok : checkLimbsB 32 4294967296 1009 1919 925 0 (spComb 0 case9MRow_925 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_926 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 926 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_926_bind : case9MRow_926 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 926 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_926_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 926 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_926_ok : checkLimbsB 32 4294967296 1009 1919 926 0 (spComb 0 case9MRow_926 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_927 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 927 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_927_bind : case9MRow_927 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 927 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_927_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 927 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_927_ok : checkLimbsB 32 4294967296 1009 1919 927 0 (spComb 0 case9MRow_927 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_928 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 928 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_928_bind : case9MRow_928 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 928 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_928_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 928 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_928_ok : checkLimbsB 32 4294967296 1009 1919 928 0 (spComb 0 case9MRow_928 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_929 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 929 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_929_bind : case9MRow_929 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 929 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_929_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 929 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_929_ok : checkLimbsB 32 4294967296 1009 1919 929 0 (spComb 0 case9MRow_929 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_930 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 930 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_930_bind : case9MRow_930 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 930 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_930_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 930 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_930_ok : checkLimbsB 32 4294967296 1009 1919 930 0 (spComb 0 case9MRow_930 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
