module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case2.FiveThreeCase2NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case2MRow_910 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 910 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_910_bind : case2MRow_910 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 910 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_910_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 910 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_910_ok : checkLimbsB 32 4294967296 1009 1050 910 0 (spComb 0 case2MRow_910 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_911 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 911 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_911_bind : case2MRow_911 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 911 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_911_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 911 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_911_ok : checkLimbsB 32 4294967296 1009 1050 911 0 (spComb 0 case2MRow_911 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_912 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 912 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_912_bind : case2MRow_912 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 912 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_912_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 912 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_912_ok : checkLimbsB 32 4294967296 1009 1050 912 0 (spComb 0 case2MRow_912 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_913 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 913 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_913_bind : case2MRow_913 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 913 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_913_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 913 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_913_ok : checkLimbsB 32 4294967296 1009 1050 913 0 (spComb 0 case2MRow_913 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_914 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 914 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_914_bind : case2MRow_914 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 914 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_914_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 914 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_914_ok : checkLimbsB 32 4294967296 1009 1050 914 0 (spComb 0 case2MRow_914 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_915 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 915 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_915_bind : case2MRow_915 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 915 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_915_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 915 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_915_ok : checkLimbsB 32 4294967296 1009 1050 915 0 (spComb 0 case2MRow_915 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_916 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 916 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_916_bind : case2MRow_916 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 916 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_916_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 916 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_916_ok : checkLimbsB 32 4294967296 1009 1050 916 0 (spComb 0 case2MRow_916 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_917 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 917 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_917_bind : case2MRow_917 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 917 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_917_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 917 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_917_ok : checkLimbsB 32 4294967296 1009 1050 917 0 (spComb 0 case2MRow_917 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_918 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 918 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_918_bind : case2MRow_918 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 918 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_918_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 918 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_918_ok : checkLimbsB 32 4294967296 1009 1050 918 0 (spComb 0 case2MRow_918 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_919 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 919 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_919_bind : case2MRow_919 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 919 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_919_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 919 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_919_ok : checkLimbsB 32 4294967296 1009 1050 919 0 (spComb 0 case2MRow_919 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_920 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 920 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_920_bind : case2MRow_920 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 920 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_920_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 920 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_920_ok : checkLimbsB 32 4294967296 1009 1050 920 0 (spComb 0 case2MRow_920 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_921 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 921 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_921_bind : case2MRow_921 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 921 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_921_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 921 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_921_ok : checkLimbsB 32 4294967296 1009 1050 921 0 (spComb 0 case2MRow_921 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_922 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 922 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_922_bind : case2MRow_922 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 922 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_922_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 922 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_922_ok : checkLimbsB 32 4294967296 1009 1050 922 0 (spComb 0 case2MRow_922 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_923 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 923 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_923_bind : case2MRow_923 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 923 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_923_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 923 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_923_ok : checkLimbsB 32 4294967296 1009 1050 923 0 (spComb 0 case2MRow_923 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_924 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 924 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_924_bind : case2MRow_924 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 924 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_924_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 924 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_924_ok : checkLimbsB 32 4294967296 1009 1050 924 0 (spComb 0 case2MRow_924 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_925 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 925 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_925_bind : case2MRow_925 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 925 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_925_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 925 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_925_ok : checkLimbsB 32 4294967296 1009 1050 925 0 (spComb 0 case2MRow_925 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_926 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 926 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_926_bind : case2MRow_926 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 926 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_926_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 926 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_926_ok : checkLimbsB 32 4294967296 1009 1050 926 0 (spComb 0 case2MRow_926 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_927 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 927 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_927_bind : case2MRow_927 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 927 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_927_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 927 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_927_ok : checkLimbsB 32 4294967296 1009 1050 927 0 (spComb 0 case2MRow_927 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_928 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 928 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_928_bind : case2MRow_928 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 928 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_928_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 928 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_928_ok : checkLimbsB 32 4294967296 1009 1050 928 0 (spComb 0 case2MRow_928 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_929 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 929 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_929_bind : case2MRow_929 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 929 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_929_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 929 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_929_ok : checkLimbsB 32 4294967296 1009 1050 929 0 (spComb 0 case2MRow_929 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_930 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 930 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_930_bind : case2MRow_930 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 930 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_930_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 930 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_930_ok : checkLimbsB 32 4294967296 1009 1050 930 0 (spComb 0 case2MRow_930 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_931 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 931 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_931_bind : case2MRow_931 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 931 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_931_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 931 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_931_ok : checkLimbsB 32 4294967296 1009 1050 931 0 (spComb 0 case2MRow_931 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_932 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 932 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_932_bind : case2MRow_932 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 932 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_932_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 932 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_932_ok : checkLimbsB 32 4294967296 1009 1050 932 0 (spComb 0 case2MRow_932 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_933 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 933 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_933_bind : case2MRow_933 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 933 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_933_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 933 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_933_ok : checkLimbsB 32 4294967296 1009 1050 933 0 (spComb 0 case2MRow_933 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_934 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 934 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_934_bind : case2MRow_934 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 934 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_934_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 934 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_934_ok : checkLimbsB 32 4294967296 1009 1050 934 0 (spComb 0 case2MRow_934 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_935 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 935 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_935_bind : case2MRow_935 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 935 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_935_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 935 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_935_ok : checkLimbsB 32 4294967296 1009 1050 935 0 (spComb 0 case2MRow_935 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_936 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 936 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_936_bind : case2MRow_936 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 936 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_936_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 936 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_936_ok : checkLimbsB 32 4294967296 1009 1050 936 0 (spComb 0 case2MRow_936 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_937 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 937 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_937_bind : case2MRow_937 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 937 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_937_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 937 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_937_ok : checkLimbsB 32 4294967296 1009 1050 937 0 (spComb 0 case2MRow_937 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_938 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 938 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_938_bind : case2MRow_938 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 938 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_938_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 938 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_938_ok : checkLimbsB 32 4294967296 1009 1050 938 0 (spComb 0 case2MRow_938 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_939 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 939 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_939_bind : case2MRow_939 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 939 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_939_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 939 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_939_ok : checkLimbsB 32 4294967296 1009 1050 939 0 (spComb 0 case2MRow_939 case2NPacked) = true := case2Product (by decide +kernel)

end Conjectures.Erdos.P931
