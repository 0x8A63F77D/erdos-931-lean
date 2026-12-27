module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_904 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 904 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_904_bind : case3MRow_904 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 904 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_904_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 904 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_904_ok : checkLimbsB 32 4294967296 1009 1649 904 0 (spComb 0 case3MRow_904 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_905 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 905 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_905_bind : case3MRow_905 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 905 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_905_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 905 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_905_ok : checkLimbsB 32 4294967296 1009 1649 905 0 (spComb 0 case3MRow_905 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_906 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 906 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_906_bind : case3MRow_906 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 906 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_906_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 906 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_906_ok : checkLimbsB 32 4294967296 1009 1649 906 0 (spComb 0 case3MRow_906 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_907 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 907 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_907_bind : case3MRow_907 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 907 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_907_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 907 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_907_ok : checkLimbsB 32 4294967296 1009 1649 907 0 (spComb 0 case3MRow_907 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_908 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 908 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_908_bind : case3MRow_908 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 908 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_908_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 908 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_908_ok : checkLimbsB 32 4294967296 1009 1649 908 0 (spComb 0 case3MRow_908 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_909 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 909 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_909_bind : case3MRow_909 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 909 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_909_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 909 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_909_ok : checkLimbsB 32 4294967296 1009 1649 909 0 (spComb 0 case3MRow_909 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_910 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 910 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_910_bind : case3MRow_910 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 910 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_910_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 910 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_910_ok : checkLimbsB 32 4294967296 1009 1649 910 0 (spComb 0 case3MRow_910 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_911 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 911 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_911_bind : case3MRow_911 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 911 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_911_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 911 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_911_ok : checkLimbsB 32 4294967296 1009 1649 911 0 (spComb 0 case3MRow_911 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_912 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 912 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_912_bind : case3MRow_912 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 912 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_912_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 912 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_912_ok : checkLimbsB 32 4294967296 1009 1649 912 0 (spComb 0 case3MRow_912 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_913 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 913 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_913_bind : case3MRow_913 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 913 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_913_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 913 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_913_ok : checkLimbsB 32 4294967296 1009 1649 913 0 (spComb 0 case3MRow_913 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_914 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 914 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_914_bind : case3MRow_914 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 914 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_914_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 914 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_914_ok : checkLimbsB 32 4294967296 1009 1649 914 0 (spComb 0 case3MRow_914 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_915 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 915 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_915_bind : case3MRow_915 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 915 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_915_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 915 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_915_ok : checkLimbsB 32 4294967296 1009 1649 915 0 (spComb 0 case3MRow_915 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_916 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 916 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_916_bind : case3MRow_916 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 916 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_916_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 916 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_916_ok : checkLimbsB 32 4294967296 1009 1649 916 0 (spComb 0 case3MRow_916 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_917 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 917 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_917_bind : case3MRow_917 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 917 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_917_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 917 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_917_ok : checkLimbsB 32 4294967296 1009 1649 917 0 (spComb 0 case3MRow_917 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_918 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 918 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_918_bind : case3MRow_918 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 918 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_918_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 918 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_918_ok : checkLimbsB 32 4294967296 1009 1649 918 0 (spComb 0 case3MRow_918 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_919 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 919 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_919_bind : case3MRow_919 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 919 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_919_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 919 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_919_ok : checkLimbsB 32 4294967296 1009 1649 919 0 (spComb 0 case3MRow_919 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_920 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 920 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_920_bind : case3MRow_920 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 920 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_920_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 920 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_920_ok : checkLimbsB 32 4294967296 1009 1649 920 0 (spComb 0 case3MRow_920 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_921 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 921 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_921_bind : case3MRow_921 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 921 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_921_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 921 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_921_ok : checkLimbsB 32 4294967296 1009 1649 921 0 (spComb 0 case3MRow_921 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_922 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 922 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_922_bind : case3MRow_922 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 922 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_922_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 922 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_922_ok : checkLimbsB 32 4294967296 1009 1649 922 0 (spComb 0 case3MRow_922 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_923 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 923 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_923_bind : case3MRow_923 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 923 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_923_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 923 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_923_ok : checkLimbsB 32 4294967296 1009 1649 923 0 (spComb 0 case3MRow_923 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_924 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 924 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_924_bind : case3MRow_924 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 924 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_924_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 924 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_924_ok : checkLimbsB 32 4294967296 1009 1649 924 0 (spComb 0 case3MRow_924 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_925 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 925 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_925_bind : case3MRow_925 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 925 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_925_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 925 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_925_ok : checkLimbsB 32 4294967296 1009 1649 925 0 (spComb 0 case3MRow_925 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_926 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 926 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_926_bind : case3MRow_926 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 926 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_926_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 926 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_926_ok : checkLimbsB 32 4294967296 1009 1649 926 0 (spComb 0 case3MRow_926 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_927 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 927 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_927_bind : case3MRow_927 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 927 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_927_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 927 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_927_ok : checkLimbsB 32 4294967296 1009 1649 927 0 (spComb 0 case3MRow_927 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_928 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 928 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_928_bind : case3MRow_928 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 928 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_928_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 928 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_928_ok : checkLimbsB 32 4294967296 1009 1649 928 0 (spComb 0 case3MRow_928 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_929 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 929 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_929_bind : case3MRow_929 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 929 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_929_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 929 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_929_ok : checkLimbsB 32 4294967296 1009 1649 929 0 (spComb 0 case3MRow_929 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_930 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 930 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_930_bind : case3MRow_930 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 930 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_930_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 930 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_930_ok : checkLimbsB 32 4294967296 1009 1649 930 0 (spComb 0 case3MRow_930 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_931 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 931 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_931_bind : case3MRow_931 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 931 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_931_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 931 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_931_ok : checkLimbsB 32 4294967296 1009 1649 931 0 (spComb 0 case3MRow_931 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_932 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 932 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_932_bind : case3MRow_932 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 932 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_932_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 932 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_932_ok : checkLimbsB 32 4294967296 1009 1649 932 0 (spComb 0 case3MRow_932 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_933 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 933 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_933_bind : case3MRow_933 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 933 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_933_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 933 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_933_ok : checkLimbsB 32 4294967296 1009 1649 933 0 (spComb 0 case3MRow_933 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_934 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 934 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_934_bind : case3MRow_934 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 934 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_934_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 934 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_934_ok : checkLimbsB 32 4294967296 1009 1649 934 0 (spComb 0 case3MRow_934 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_27 : List (List ℕ) := [
  case3MRow_904, case3MRow_905, case3MRow_906, case3MRow_907, case3MRow_908, case3MRow_909, case3MRow_910, case3MRow_911,
  case3MRow_912, case3MRow_913, case3MRow_914, case3MRow_915, case3MRow_916, case3MRow_917, case3MRow_918, case3MRow_919,
  case3MRow_920, case3MRow_921, case3MRow_922, case3MRow_923, case3MRow_924, case3MRow_925, case3MRow_926, case3MRow_927,
  case3MRow_928, case3MRow_929, case3MRow_930, case3MRow_931, case3MRow_932, case3MRow_933, case3MRow_934
]
theorem case3MRows_27_len : case3MRows_27.length = 31 := by simp only [case3MRows_27, List.length_cons, List.length_nil]

theorem case3NBound_c27 (i : ℕ) (h1 : 904 ≤ i) (h2 : i < 935) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 919
    (Packed53.rangeSplit 911
      (Packed53.rangeSplit 907
        (Packed53.rangeSplit 905
          (Packed53.rangeOne case3NBound_904_ok)
          (Packed53.rangeSplit 906
            (Packed53.rangeOne case3NBound_905_ok)
            (Packed53.rangeOne case3NBound_906_ok)))
        (Packed53.rangeSplit 909
          (Packed53.rangeSplit 908
            (Packed53.rangeOne case3NBound_907_ok)
            (Packed53.rangeOne case3NBound_908_ok))
          (Packed53.rangeSplit 910
            (Packed53.rangeOne case3NBound_909_ok)
            (Packed53.rangeOne case3NBound_910_ok))))
      (Packed53.rangeSplit 915
        (Packed53.rangeSplit 913
          (Packed53.rangeSplit 912
            (Packed53.rangeOne case3NBound_911_ok)
            (Packed53.rangeOne case3NBound_912_ok))
          (Packed53.rangeSplit 914
            (Packed53.rangeOne case3NBound_913_ok)
            (Packed53.rangeOne case3NBound_914_ok)))
        (Packed53.rangeSplit 917
          (Packed53.rangeSplit 916
            (Packed53.rangeOne case3NBound_915_ok)
            (Packed53.rangeOne case3NBound_916_ok))
          (Packed53.rangeSplit 918
            (Packed53.rangeOne case3NBound_917_ok)
            (Packed53.rangeOne case3NBound_918_ok)))))
    (Packed53.rangeSplit 927
      (Packed53.rangeSplit 923
        (Packed53.rangeSplit 921
          (Packed53.rangeSplit 920
            (Packed53.rangeOne case3NBound_919_ok)
            (Packed53.rangeOne case3NBound_920_ok))
          (Packed53.rangeSplit 922
            (Packed53.rangeOne case3NBound_921_ok)
            (Packed53.rangeOne case3NBound_922_ok)))
        (Packed53.rangeSplit 925
          (Packed53.rangeSplit 924
            (Packed53.rangeOne case3NBound_923_ok)
            (Packed53.rangeOne case3NBound_924_ok))
          (Packed53.rangeSplit 926
            (Packed53.rangeOne case3NBound_925_ok)
            (Packed53.rangeOne case3NBound_926_ok))))
      (Packed53.rangeSplit 931
        (Packed53.rangeSplit 929
          (Packed53.rangeSplit 928
            (Packed53.rangeOne case3NBound_927_ok)
            (Packed53.rangeOne case3NBound_928_ok))
          (Packed53.rangeSplit 930
            (Packed53.rangeOne case3NBound_929_ok)
            (Packed53.rangeOne case3NBound_930_ok)))
        (Packed53.rangeSplit 933
          (Packed53.rangeSplit 932
            (Packed53.rangeOne case3NBound_931_ok)
            (Packed53.rangeOne case3NBound_932_ok))
          (Packed53.rangeSplit 934
            (Packed53.rangeOne case3NBound_933_ok)
            (Packed53.rangeOne case3NBound_934_ok))))))

theorem case3MRow_bind_c27 (i : ℕ) (h1 : 904 ≤ i) (h2 : i < 935) :
    case3MRows_27.getD (i - 904) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 919
    (Packed53.rangeSplit 911
      (Packed53.rangeSplit 907
        (Packed53.rangeSplit 905
          (Packed53.rangeOne case3MRow_904_bind)
          (Packed53.rangeSplit 906
            (Packed53.rangeOne case3MRow_905_bind)
            (Packed53.rangeOne case3MRow_906_bind)))
        (Packed53.rangeSplit 909
          (Packed53.rangeSplit 908
            (Packed53.rangeOne case3MRow_907_bind)
            (Packed53.rangeOne case3MRow_908_bind))
          (Packed53.rangeSplit 910
            (Packed53.rangeOne case3MRow_909_bind)
            (Packed53.rangeOne case3MRow_910_bind))))
      (Packed53.rangeSplit 915
        (Packed53.rangeSplit 913
          (Packed53.rangeSplit 912
            (Packed53.rangeOne case3MRow_911_bind)
            (Packed53.rangeOne case3MRow_912_bind))
          (Packed53.rangeSplit 914
            (Packed53.rangeOne case3MRow_913_bind)
            (Packed53.rangeOne case3MRow_914_bind)))
        (Packed53.rangeSplit 917
          (Packed53.rangeSplit 916
            (Packed53.rangeOne case3MRow_915_bind)
            (Packed53.rangeOne case3MRow_916_bind))
          (Packed53.rangeSplit 918
            (Packed53.rangeOne case3MRow_917_bind)
            (Packed53.rangeOne case3MRow_918_bind)))))
    (Packed53.rangeSplit 927
      (Packed53.rangeSplit 923
        (Packed53.rangeSplit 921
          (Packed53.rangeSplit 920
            (Packed53.rangeOne case3MRow_919_bind)
            (Packed53.rangeOne case3MRow_920_bind))
          (Packed53.rangeSplit 922
            (Packed53.rangeOne case3MRow_921_bind)
            (Packed53.rangeOne case3MRow_922_bind)))
        (Packed53.rangeSplit 925
          (Packed53.rangeSplit 924
            (Packed53.rangeOne case3MRow_923_bind)
            (Packed53.rangeOne case3MRow_924_bind))
          (Packed53.rangeSplit 926
            (Packed53.rangeOne case3MRow_925_bind)
            (Packed53.rangeOne case3MRow_926_bind))))
      (Packed53.rangeSplit 931
        (Packed53.rangeSplit 929
          (Packed53.rangeSplit 928
            (Packed53.rangeOne case3MRow_927_bind)
            (Packed53.rangeOne case3MRow_928_bind))
          (Packed53.rangeSplit 930
            (Packed53.rangeOne case3MRow_929_bind)
            (Packed53.rangeOne case3MRow_930_bind)))
        (Packed53.rangeSplit 933
          (Packed53.rangeSplit 932
            (Packed53.rangeOne case3MRow_931_bind)
            (Packed53.rangeOne case3MRow_932_bind))
          (Packed53.rangeSplit 934
            (Packed53.rangeOne case3MRow_933_bind)
            (Packed53.rangeOne case3MRow_934_bind))))))

theorem case3Row_ok_c27 (i : ℕ) (h1 : 904 ≤ i) (h2 : i < 935) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_27.getD (i - 904) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 919
    (Packed53.rangeSplit 911
      (Packed53.rangeSplit 907
        (Packed53.rangeSplit 905
          (Packed53.rangeOne case3Row_904_ok)
          (Packed53.rangeSplit 906
            (Packed53.rangeOne case3Row_905_ok)
            (Packed53.rangeOne case3Row_906_ok)))
        (Packed53.rangeSplit 909
          (Packed53.rangeSplit 908
            (Packed53.rangeOne case3Row_907_ok)
            (Packed53.rangeOne case3Row_908_ok))
          (Packed53.rangeSplit 910
            (Packed53.rangeOne case3Row_909_ok)
            (Packed53.rangeOne case3Row_910_ok))))
      (Packed53.rangeSplit 915
        (Packed53.rangeSplit 913
          (Packed53.rangeSplit 912
            (Packed53.rangeOne case3Row_911_ok)
            (Packed53.rangeOne case3Row_912_ok))
          (Packed53.rangeSplit 914
            (Packed53.rangeOne case3Row_913_ok)
            (Packed53.rangeOne case3Row_914_ok)))
        (Packed53.rangeSplit 917
          (Packed53.rangeSplit 916
            (Packed53.rangeOne case3Row_915_ok)
            (Packed53.rangeOne case3Row_916_ok))
          (Packed53.rangeSplit 918
            (Packed53.rangeOne case3Row_917_ok)
            (Packed53.rangeOne case3Row_918_ok)))))
    (Packed53.rangeSplit 927
      (Packed53.rangeSplit 923
        (Packed53.rangeSplit 921
          (Packed53.rangeSplit 920
            (Packed53.rangeOne case3Row_919_ok)
            (Packed53.rangeOne case3Row_920_ok))
          (Packed53.rangeSplit 922
            (Packed53.rangeOne case3Row_921_ok)
            (Packed53.rangeOne case3Row_922_ok)))
        (Packed53.rangeSplit 925
          (Packed53.rangeSplit 924
            (Packed53.rangeOne case3Row_923_ok)
            (Packed53.rangeOne case3Row_924_ok))
          (Packed53.rangeSplit 926
            (Packed53.rangeOne case3Row_925_ok)
            (Packed53.rangeOne case3Row_926_ok))))
      (Packed53.rangeSplit 931
        (Packed53.rangeSplit 929
          (Packed53.rangeSplit 928
            (Packed53.rangeOne case3Row_927_ok)
            (Packed53.rangeOne case3Row_928_ok))
          (Packed53.rangeSplit 930
            (Packed53.rangeOne case3Row_929_ok)
            (Packed53.rangeOne case3Row_930_ok)))
        (Packed53.rangeSplit 933
          (Packed53.rangeSplit 932
            (Packed53.rangeOne case3Row_931_ok)
            (Packed53.rangeOne case3Row_932_ok))
          (Packed53.rangeSplit 934
            (Packed53.rangeOne case3Row_933_ok)
            (Packed53.rangeOne case3Row_934_ok))))))

end Conjectures.Erdos.P931
