module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_914 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 914 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_914_bind : case4MRow_914 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 914 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_914_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 914 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_914_ok : checkLimbsB 32 4294967296 1009 1664 914 0 (spComb 0 case4MRow_914 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_915 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 915 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_915_bind : case4MRow_915 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 915 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_915_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 915 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_915_ok : checkLimbsB 32 4294967296 1009 1664 915 0 (spComb 0 case4MRow_915 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_916 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 916 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_916_bind : case4MRow_916 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 916 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_916_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 916 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_916_ok : checkLimbsB 32 4294967296 1009 1664 916 0 (spComb 0 case4MRow_916 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_917 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 917 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_917_bind : case4MRow_917 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 917 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_917_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 917 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_917_ok : checkLimbsB 32 4294967296 1009 1664 917 0 (spComb 0 case4MRow_917 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_918 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 918 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_918_bind : case4MRow_918 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 918 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_918_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 918 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_918_ok : checkLimbsB 32 4294967296 1009 1664 918 0 (spComb 0 case4MRow_918 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_919 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 919 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_919_bind : case4MRow_919 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 919 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_919_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 919 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_919_ok : checkLimbsB 32 4294967296 1009 1664 919 0 (spComb 0 case4MRow_919 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_920 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 920 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_920_bind : case4MRow_920 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 920 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_920_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 920 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_920_ok : checkLimbsB 32 4294967296 1009 1664 920 0 (spComb 0 case4MRow_920 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_921 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 921 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_921_bind : case4MRow_921 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 921 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_921_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 921 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_921_ok : checkLimbsB 32 4294967296 1009 1664 921 0 (spComb 0 case4MRow_921 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_922 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 922 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_922_bind : case4MRow_922 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 922 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_922_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 922 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_922_ok : checkLimbsB 32 4294967296 1009 1664 922 0 (spComb 0 case4MRow_922 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_923 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 923 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_923_bind : case4MRow_923 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 923 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_923_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 923 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_923_ok : checkLimbsB 32 4294967296 1009 1664 923 0 (spComb 0 case4MRow_923 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_924 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 924 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_924_bind : case4MRow_924 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 924 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_924_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 924 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_924_ok : checkLimbsB 32 4294967296 1009 1664 924 0 (spComb 0 case4MRow_924 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_925 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 925 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_925_bind : case4MRow_925 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 925 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_925_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 925 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_925_ok : checkLimbsB 32 4294967296 1009 1664 925 0 (spComb 0 case4MRow_925 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_926 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 926 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_926_bind : case4MRow_926 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 926 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_926_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 926 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_926_ok : checkLimbsB 32 4294967296 1009 1664 926 0 (spComb 0 case4MRow_926 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_927 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 927 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_927_bind : case4MRow_927 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 927 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_927_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 927 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_927_ok : checkLimbsB 32 4294967296 1009 1664 927 0 (spComb 0 case4MRow_927 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_928 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 928 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_928_bind : case4MRow_928 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 928 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_928_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 928 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_928_ok : checkLimbsB 32 4294967296 1009 1664 928 0 (spComb 0 case4MRow_928 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_929 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 929 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_929_bind : case4MRow_929 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 929 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_929_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 929 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_929_ok : checkLimbsB 32 4294967296 1009 1664 929 0 (spComb 0 case4MRow_929 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_930 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 930 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_930_bind : case4MRow_930 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 930 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_930_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 930 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_930_ok : checkLimbsB 32 4294967296 1009 1664 930 0 (spComb 0 case4MRow_930 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_931 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 931 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_931_bind : case4MRow_931 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 931 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_931_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 931 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_931_ok : checkLimbsB 32 4294967296 1009 1664 931 0 (spComb 0 case4MRow_931 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_932 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 932 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_932_bind : case4MRow_932 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 932 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_932_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 932 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_932_ok : checkLimbsB 32 4294967296 1009 1664 932 0 (spComb 0 case4MRow_932 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_933 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 933 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_933_bind : case4MRow_933 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 933 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_933_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 933 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_933_ok : checkLimbsB 32 4294967296 1009 1664 933 0 (spComb 0 case4MRow_933 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_934 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 934 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_934_bind : case4MRow_934 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 934 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_934_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 934 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_934_ok : checkLimbsB 32 4294967296 1009 1664 934 0 (spComb 0 case4MRow_934 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_935 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 935 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_935_bind : case4MRow_935 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 935 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_935_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 935 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_935_ok : checkLimbsB 32 4294967296 1009 1664 935 0 (spComb 0 case4MRow_935 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_936 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 936 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_936_bind : case4MRow_936 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 936 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_936_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 936 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_936_ok : checkLimbsB 32 4294967296 1009 1664 936 0 (spComb 0 case4MRow_936 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_937 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 937 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_937_bind : case4MRow_937 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 937 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_937_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 937 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_937_ok : checkLimbsB 32 4294967296 1009 1664 937 0 (spComb 0 case4MRow_937 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_938 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 938 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_938_bind : case4MRow_938 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 938 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_938_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 938 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_938_ok : checkLimbsB 32 4294967296 1009 1664 938 0 (spComb 0 case4MRow_938 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_939 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 939 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_939_bind : case4MRow_939 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 939 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_939_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 939 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_939_ok : checkLimbsB 32 4294967296 1009 1664 939 0 (spComb 0 case4MRow_939 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_940 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 940 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_940_bind : case4MRow_940 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 940 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_940_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 940 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_940_ok : checkLimbsB 32 4294967296 1009 1664 940 0 (spComb 0 case4MRow_940 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_941 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 941 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_941_bind : case4MRow_941 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 941 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_941_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 941 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_941_ok : checkLimbsB 32 4294967296 1009 1664 941 0 (spComb 0 case4MRow_941 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_942 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 942 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_942_bind : case4MRow_942 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 942 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_942_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 942 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_942_ok : checkLimbsB 32 4294967296 1009 1664 942 0 (spComb 0 case4MRow_942 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_943 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 943 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_943_bind : case4MRow_943 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 943 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_943_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 943 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_943_ok : checkLimbsB 32 4294967296 1009 1664 943 0 (spComb 0 case4MRow_943 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_944 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 944 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_944_bind : case4MRow_944 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 944 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_944_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 944 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_944_ok : checkLimbsB 32 4294967296 1009 1664 944 0 (spComb 0 case4MRow_944 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_945 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 945 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_945_bind : case4MRow_945 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 945 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_945_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 945 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_945_ok : checkLimbsB 32 4294967296 1009 1664 945 0 (spComb 0 case4MRow_945 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_946 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 946 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_946_bind : case4MRow_946 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 946 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_946_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 946 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_946_ok : checkLimbsB 32 4294967296 1009 1664 946 0 (spComb 0 case4MRow_946 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_25 : List (List ℕ) := [
  case4MRow_914, case4MRow_915, case4MRow_916, case4MRow_917, case4MRow_918, case4MRow_919, case4MRow_920, case4MRow_921,
  case4MRow_922, case4MRow_923, case4MRow_924, case4MRow_925, case4MRow_926, case4MRow_927, case4MRow_928, case4MRow_929,
  case4MRow_930, case4MRow_931, case4MRow_932, case4MRow_933, case4MRow_934, case4MRow_935, case4MRow_936, case4MRow_937,
  case4MRow_938, case4MRow_939, case4MRow_940, case4MRow_941, case4MRow_942, case4MRow_943, case4MRow_944, case4MRow_945,
  case4MRow_946
]
theorem case4MRows_25_len : case4MRows_25.length = 33 := by simp only [case4MRows_25, List.length_cons, List.length_nil]

theorem case4NBound_c25 (i : ℕ) (h1 : 914 ≤ i) (h2 : i < 947) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 930
    (Packed53.rangeSplit 922
      (Packed53.rangeSplit 918
        (Packed53.rangeSplit 916
          (Packed53.rangeSplit 915
            (Packed53.rangeOne case4NBound_914_ok)
            (Packed53.rangeOne case4NBound_915_ok))
          (Packed53.rangeSplit 917
            (Packed53.rangeOne case4NBound_916_ok)
            (Packed53.rangeOne case4NBound_917_ok)))
        (Packed53.rangeSplit 920
          (Packed53.rangeSplit 919
            (Packed53.rangeOne case4NBound_918_ok)
            (Packed53.rangeOne case4NBound_919_ok))
          (Packed53.rangeSplit 921
            (Packed53.rangeOne case4NBound_920_ok)
            (Packed53.rangeOne case4NBound_921_ok))))
      (Packed53.rangeSplit 926
        (Packed53.rangeSplit 924
          (Packed53.rangeSplit 923
            (Packed53.rangeOne case4NBound_922_ok)
            (Packed53.rangeOne case4NBound_923_ok))
          (Packed53.rangeSplit 925
            (Packed53.rangeOne case4NBound_924_ok)
            (Packed53.rangeOne case4NBound_925_ok)))
        (Packed53.rangeSplit 928
          (Packed53.rangeSplit 927
            (Packed53.rangeOne case4NBound_926_ok)
            (Packed53.rangeOne case4NBound_927_ok))
          (Packed53.rangeSplit 929
            (Packed53.rangeOne case4NBound_928_ok)
            (Packed53.rangeOne case4NBound_929_ok)))))
    (Packed53.rangeSplit 938
      (Packed53.rangeSplit 934
        (Packed53.rangeSplit 932
          (Packed53.rangeSplit 931
            (Packed53.rangeOne case4NBound_930_ok)
            (Packed53.rangeOne case4NBound_931_ok))
          (Packed53.rangeSplit 933
            (Packed53.rangeOne case4NBound_932_ok)
            (Packed53.rangeOne case4NBound_933_ok)))
        (Packed53.rangeSplit 936
          (Packed53.rangeSplit 935
            (Packed53.rangeOne case4NBound_934_ok)
            (Packed53.rangeOne case4NBound_935_ok))
          (Packed53.rangeSplit 937
            (Packed53.rangeOne case4NBound_936_ok)
            (Packed53.rangeOne case4NBound_937_ok))))
      (Packed53.rangeSplit 942
        (Packed53.rangeSplit 940
          (Packed53.rangeSplit 939
            (Packed53.rangeOne case4NBound_938_ok)
            (Packed53.rangeOne case4NBound_939_ok))
          (Packed53.rangeSplit 941
            (Packed53.rangeOne case4NBound_940_ok)
            (Packed53.rangeOne case4NBound_941_ok)))
        (Packed53.rangeSplit 944
          (Packed53.rangeSplit 943
            (Packed53.rangeOne case4NBound_942_ok)
            (Packed53.rangeOne case4NBound_943_ok))
          (Packed53.rangeSplit 945
            (Packed53.rangeOne case4NBound_944_ok)
            (Packed53.rangeSplit 946
              (Packed53.rangeOne case4NBound_945_ok)
              (Packed53.rangeOne case4NBound_946_ok)))))))

theorem case4MRow_bind_c25 (i : ℕ) (h1 : 914 ≤ i) (h2 : i < 947) :
    case4MRows_25.getD (i - 914) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 930
    (Packed53.rangeSplit 922
      (Packed53.rangeSplit 918
        (Packed53.rangeSplit 916
          (Packed53.rangeSplit 915
            (Packed53.rangeOne case4MRow_914_bind)
            (Packed53.rangeOne case4MRow_915_bind))
          (Packed53.rangeSplit 917
            (Packed53.rangeOne case4MRow_916_bind)
            (Packed53.rangeOne case4MRow_917_bind)))
        (Packed53.rangeSplit 920
          (Packed53.rangeSplit 919
            (Packed53.rangeOne case4MRow_918_bind)
            (Packed53.rangeOne case4MRow_919_bind))
          (Packed53.rangeSplit 921
            (Packed53.rangeOne case4MRow_920_bind)
            (Packed53.rangeOne case4MRow_921_bind))))
      (Packed53.rangeSplit 926
        (Packed53.rangeSplit 924
          (Packed53.rangeSplit 923
            (Packed53.rangeOne case4MRow_922_bind)
            (Packed53.rangeOne case4MRow_923_bind))
          (Packed53.rangeSplit 925
            (Packed53.rangeOne case4MRow_924_bind)
            (Packed53.rangeOne case4MRow_925_bind)))
        (Packed53.rangeSplit 928
          (Packed53.rangeSplit 927
            (Packed53.rangeOne case4MRow_926_bind)
            (Packed53.rangeOne case4MRow_927_bind))
          (Packed53.rangeSplit 929
            (Packed53.rangeOne case4MRow_928_bind)
            (Packed53.rangeOne case4MRow_929_bind)))))
    (Packed53.rangeSplit 938
      (Packed53.rangeSplit 934
        (Packed53.rangeSplit 932
          (Packed53.rangeSplit 931
            (Packed53.rangeOne case4MRow_930_bind)
            (Packed53.rangeOne case4MRow_931_bind))
          (Packed53.rangeSplit 933
            (Packed53.rangeOne case4MRow_932_bind)
            (Packed53.rangeOne case4MRow_933_bind)))
        (Packed53.rangeSplit 936
          (Packed53.rangeSplit 935
            (Packed53.rangeOne case4MRow_934_bind)
            (Packed53.rangeOne case4MRow_935_bind))
          (Packed53.rangeSplit 937
            (Packed53.rangeOne case4MRow_936_bind)
            (Packed53.rangeOne case4MRow_937_bind))))
      (Packed53.rangeSplit 942
        (Packed53.rangeSplit 940
          (Packed53.rangeSplit 939
            (Packed53.rangeOne case4MRow_938_bind)
            (Packed53.rangeOne case4MRow_939_bind))
          (Packed53.rangeSplit 941
            (Packed53.rangeOne case4MRow_940_bind)
            (Packed53.rangeOne case4MRow_941_bind)))
        (Packed53.rangeSplit 944
          (Packed53.rangeSplit 943
            (Packed53.rangeOne case4MRow_942_bind)
            (Packed53.rangeOne case4MRow_943_bind))
          (Packed53.rangeSplit 945
            (Packed53.rangeOne case4MRow_944_bind)
            (Packed53.rangeSplit 946
              (Packed53.rangeOne case4MRow_945_bind)
              (Packed53.rangeOne case4MRow_946_bind)))))))

theorem case4Row_ok_c25 (i : ℕ) (h1 : 914 ≤ i) (h2 : i < 947) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_25.getD (i - 914) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 930
    (Packed53.rangeSplit 922
      (Packed53.rangeSplit 918
        (Packed53.rangeSplit 916
          (Packed53.rangeSplit 915
            (Packed53.rangeOne case4Row_914_ok)
            (Packed53.rangeOne case4Row_915_ok))
          (Packed53.rangeSplit 917
            (Packed53.rangeOne case4Row_916_ok)
            (Packed53.rangeOne case4Row_917_ok)))
        (Packed53.rangeSplit 920
          (Packed53.rangeSplit 919
            (Packed53.rangeOne case4Row_918_ok)
            (Packed53.rangeOne case4Row_919_ok))
          (Packed53.rangeSplit 921
            (Packed53.rangeOne case4Row_920_ok)
            (Packed53.rangeOne case4Row_921_ok))))
      (Packed53.rangeSplit 926
        (Packed53.rangeSplit 924
          (Packed53.rangeSplit 923
            (Packed53.rangeOne case4Row_922_ok)
            (Packed53.rangeOne case4Row_923_ok))
          (Packed53.rangeSplit 925
            (Packed53.rangeOne case4Row_924_ok)
            (Packed53.rangeOne case4Row_925_ok)))
        (Packed53.rangeSplit 928
          (Packed53.rangeSplit 927
            (Packed53.rangeOne case4Row_926_ok)
            (Packed53.rangeOne case4Row_927_ok))
          (Packed53.rangeSplit 929
            (Packed53.rangeOne case4Row_928_ok)
            (Packed53.rangeOne case4Row_929_ok)))))
    (Packed53.rangeSplit 938
      (Packed53.rangeSplit 934
        (Packed53.rangeSplit 932
          (Packed53.rangeSplit 931
            (Packed53.rangeOne case4Row_930_ok)
            (Packed53.rangeOne case4Row_931_ok))
          (Packed53.rangeSplit 933
            (Packed53.rangeOne case4Row_932_ok)
            (Packed53.rangeOne case4Row_933_ok)))
        (Packed53.rangeSplit 936
          (Packed53.rangeSplit 935
            (Packed53.rangeOne case4Row_934_ok)
            (Packed53.rangeOne case4Row_935_ok))
          (Packed53.rangeSplit 937
            (Packed53.rangeOne case4Row_936_ok)
            (Packed53.rangeOne case4Row_937_ok))))
      (Packed53.rangeSplit 942
        (Packed53.rangeSplit 940
          (Packed53.rangeSplit 939
            (Packed53.rangeOne case4Row_938_ok)
            (Packed53.rangeOne case4Row_939_ok))
          (Packed53.rangeSplit 941
            (Packed53.rangeOne case4Row_940_ok)
            (Packed53.rangeOne case4Row_941_ok)))
        (Packed53.rangeSplit 944
          (Packed53.rangeSplit 943
            (Packed53.rangeOne case4Row_942_ok)
            (Packed53.rangeOne case4Row_943_ok))
          (Packed53.rangeSplit 945
            (Packed53.rangeOne case4Row_944_ok)
            (Packed53.rangeSplit 946
              (Packed53.rangeOne case4Row_945_ok)
              (Packed53.rangeOne case4Row_946_ok)))))))

end Conjectures.Erdos.P931
