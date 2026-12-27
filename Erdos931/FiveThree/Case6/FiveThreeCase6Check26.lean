module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_922 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 922 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_922_bind : case6MRow_922 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 922 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_922_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 922 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_922_ok : checkLimbsB 32 4294967296 1009 1601 922 0 (spComb 0 case6MRow_922 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_923 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 923 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_923_bind : case6MRow_923 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 923 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_923_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 923 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_923_ok : checkLimbsB 32 4294967296 1009 1601 923 0 (spComb 0 case6MRow_923 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_924 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 924 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_924_bind : case6MRow_924 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 924 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_924_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 924 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_924_ok : checkLimbsB 32 4294967296 1009 1601 924 0 (spComb 0 case6MRow_924 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_925 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 925 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_925_bind : case6MRow_925 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 925 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_925_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 925 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_925_ok : checkLimbsB 32 4294967296 1009 1601 925 0 (spComb 0 case6MRow_925 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_926 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 926 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_926_bind : case6MRow_926 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 926 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_926_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 926 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_926_ok : checkLimbsB 32 4294967296 1009 1601 926 0 (spComb 0 case6MRow_926 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_927 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 927 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_927_bind : case6MRow_927 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 927 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_927_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 927 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_927_ok : checkLimbsB 32 4294967296 1009 1601 927 0 (spComb 0 case6MRow_927 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_928 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 928 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_928_bind : case6MRow_928 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 928 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_928_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 928 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_928_ok : checkLimbsB 32 4294967296 1009 1601 928 0 (spComb 0 case6MRow_928 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_929 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 929 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_929_bind : case6MRow_929 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 929 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_929_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 929 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_929_ok : checkLimbsB 32 4294967296 1009 1601 929 0 (spComb 0 case6MRow_929 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_930 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 930 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_930_bind : case6MRow_930 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 930 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_930_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 930 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_930_ok : checkLimbsB 32 4294967296 1009 1601 930 0 (spComb 0 case6MRow_930 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_931 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 931 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_931_bind : case6MRow_931 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 931 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_931_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 931 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_931_ok : checkLimbsB 32 4294967296 1009 1601 931 0 (spComb 0 case6MRow_931 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_932 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 932 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_932_bind : case6MRow_932 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 932 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_932_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 932 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_932_ok : checkLimbsB 32 4294967296 1009 1601 932 0 (spComb 0 case6MRow_932 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_933 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 933 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_933_bind : case6MRow_933 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 933 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_933_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 933 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_933_ok : checkLimbsB 32 4294967296 1009 1601 933 0 (spComb 0 case6MRow_933 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_934 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 934 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_934_bind : case6MRow_934 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 934 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_934_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 934 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_934_ok : checkLimbsB 32 4294967296 1009 1601 934 0 (spComb 0 case6MRow_934 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_935 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 935 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_935_bind : case6MRow_935 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 935 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_935_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 935 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_935_ok : checkLimbsB 32 4294967296 1009 1601 935 0 (spComb 0 case6MRow_935 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_936 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 936 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_936_bind : case6MRow_936 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 936 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_936_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 936 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_936_ok : checkLimbsB 32 4294967296 1009 1601 936 0 (spComb 0 case6MRow_936 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_937 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 937 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_937_bind : case6MRow_937 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 937 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_937_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 937 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_937_ok : checkLimbsB 32 4294967296 1009 1601 937 0 (spComb 0 case6MRow_937 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_938 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 938 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_938_bind : case6MRow_938 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 938 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_938_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 938 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_938_ok : checkLimbsB 32 4294967296 1009 1601 938 0 (spComb 0 case6MRow_938 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_939 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 939 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_939_bind : case6MRow_939 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 939 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_939_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 939 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_939_ok : checkLimbsB 32 4294967296 1009 1601 939 0 (spComb 0 case6MRow_939 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_940 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 940 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_940_bind : case6MRow_940 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 940 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_940_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 940 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_940_ok : checkLimbsB 32 4294967296 1009 1601 940 0 (spComb 0 case6MRow_940 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_941 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 941 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_941_bind : case6MRow_941 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 941 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_941_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 941 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_941_ok : checkLimbsB 32 4294967296 1009 1601 941 0 (spComb 0 case6MRow_941 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_942 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 942 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_942_bind : case6MRow_942 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 942 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_942_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 942 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_942_ok : checkLimbsB 32 4294967296 1009 1601 942 0 (spComb 0 case6MRow_942 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_943 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 943 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_943_bind : case6MRow_943 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 943 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_943_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 943 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_943_ok : checkLimbsB 32 4294967296 1009 1601 943 0 (spComb 0 case6MRow_943 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_944 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 944 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_944_bind : case6MRow_944 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 944 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_944_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 944 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_944_ok : checkLimbsB 32 4294967296 1009 1601 944 0 (spComb 0 case6MRow_944 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_945 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 945 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_945_bind : case6MRow_945 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 945 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_945_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 945 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_945_ok : checkLimbsB 32 4294967296 1009 1601 945 0 (spComb 0 case6MRow_945 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_946 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 946 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_946_bind : case6MRow_946 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 946 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_946_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 946 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_946_ok : checkLimbsB 32 4294967296 1009 1601 946 0 (spComb 0 case6MRow_946 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_947 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 947 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_947_bind : case6MRow_947 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 947 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_947_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 947 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_947_ok : checkLimbsB 32 4294967296 1009 1601 947 0 (spComb 0 case6MRow_947 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_948 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 948 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_948_bind : case6MRow_948 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 948 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_948_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 948 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_948_ok : checkLimbsB 32 4294967296 1009 1601 948 0 (spComb 0 case6MRow_948 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_949 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 949 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_949_bind : case6MRow_949 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 949 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_949_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 949 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_949_ok : checkLimbsB 32 4294967296 1009 1601 949 0 (spComb 0 case6MRow_949 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_950 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 950 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_950_bind : case6MRow_950 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 950 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_950_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 950 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_950_ok : checkLimbsB 32 4294967296 1009 1601 950 0 (spComb 0 case6MRow_950 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_951 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 951 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_951_bind : case6MRow_951 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 951 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_951_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 951 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_951_ok : checkLimbsB 32 4294967296 1009 1601 951 0 (spComb 0 case6MRow_951 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_952 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 952 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_952_bind : case6MRow_952 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 952 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_952_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 952 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_952_ok : checkLimbsB 32 4294967296 1009 1601 952 0 (spComb 0 case6MRow_952 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_953 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 953 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_953_bind : case6MRow_953 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 953 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_953_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 953 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_953_ok : checkLimbsB 32 4294967296 1009 1601 953 0 (spComb 0 case6MRow_953 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_954 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 954 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_954_bind : case6MRow_954 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 954 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_954_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 954 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_954_ok : checkLimbsB 32 4294967296 1009 1601 954 0 (spComb 0 case6MRow_954 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_955 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 955 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_955_bind : case6MRow_955 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 955 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_955_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 955 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_955_ok : checkLimbsB 32 4294967296 1009 1601 955 0 (spComb 0 case6MRow_955 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_956 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 956 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_956_bind : case6MRow_956 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 956 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_956_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 956 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_956_ok : checkLimbsB 32 4294967296 1009 1601 956 0 (spComb 0 case6MRow_956 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_957 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 957 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_957_bind : case6MRow_957 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 957 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_957_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 957 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_957_ok : checkLimbsB 32 4294967296 1009 1601 957 0 (spComb 0 case6MRow_957 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_958 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 958 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_958_bind : case6MRow_958 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 958 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_958_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 958 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_958_ok : checkLimbsB 32 4294967296 1009 1601 958 0 (spComb 0 case6MRow_958 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_959 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 959 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_959_bind : case6MRow_959 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 959 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_959_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 959 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_959_ok : checkLimbsB 32 4294967296 1009 1601 959 0 (spComb 0 case6MRow_959 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_960 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 960 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_960_bind : case6MRow_960 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 960 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_960_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 960 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_960_ok : checkLimbsB 32 4294967296 1009 1601 960 0 (spComb 0 case6MRow_960 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_961 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 961 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_961_bind : case6MRow_961 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 961 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_961_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 961 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_961_ok : checkLimbsB 32 4294967296 1009 1601 961 0 (spComb 0 case6MRow_961 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_962 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 962 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_962_bind : case6MRow_962 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 962 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_962_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 962 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_962_ok : checkLimbsB 32 4294967296 1009 1601 962 0 (spComb 0 case6MRow_962 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_963 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 963 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_963_bind : case6MRow_963 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 963 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_963_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 963 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_963_ok : checkLimbsB 32 4294967296 1009 1601 963 0 (spComb 0 case6MRow_963 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_964 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 964 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_964_bind : case6MRow_964 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 964 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_964_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 964 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_964_ok : checkLimbsB 32 4294967296 1009 1601 964 0 (spComb 0 case6MRow_964 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_965 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 965 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_965_bind : case6MRow_965 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 965 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_965_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 965 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_965_ok : checkLimbsB 32 4294967296 1009 1601 965 0 (spComb 0 case6MRow_965 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_966 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 966 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_966_bind : case6MRow_966 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 966 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_966_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 966 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_966_ok : checkLimbsB 32 4294967296 1009 1601 966 0 (spComb 0 case6MRow_966 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_26 : List (List ℕ) := [
  case6MRow_922, case6MRow_923, case6MRow_924, case6MRow_925, case6MRow_926, case6MRow_927, case6MRow_928, case6MRow_929,
  case6MRow_930, case6MRow_931, case6MRow_932, case6MRow_933, case6MRow_934, case6MRow_935, case6MRow_936, case6MRow_937,
  case6MRow_938, case6MRow_939, case6MRow_940, case6MRow_941, case6MRow_942, case6MRow_943, case6MRow_944, case6MRow_945,
  case6MRow_946, case6MRow_947, case6MRow_948, case6MRow_949, case6MRow_950, case6MRow_951, case6MRow_952, case6MRow_953,
  case6MRow_954, case6MRow_955, case6MRow_956, case6MRow_957, case6MRow_958, case6MRow_959, case6MRow_960, case6MRow_961,
  case6MRow_962, case6MRow_963, case6MRow_964, case6MRow_965, case6MRow_966
]
theorem case6MRows_26_len : case6MRows_26.length = 45 := by simp only [case6MRows_26, List.length_cons, List.length_nil]

theorem case6NBound_c26 (i : ℕ) (h1 : 922 ≤ i) (h2 : i < 967) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 944
    (Packed53.rangeSplit 933
      (Packed53.rangeSplit 927
        (Packed53.rangeSplit 924
          (Packed53.rangeSplit 923
            (Packed53.rangeOne case6NBound_922_ok)
            (Packed53.rangeOne case6NBound_923_ok))
          (Packed53.rangeSplit 925
            (Packed53.rangeOne case6NBound_924_ok)
            (Packed53.rangeSplit 926
              (Packed53.rangeOne case6NBound_925_ok)
              (Packed53.rangeOne case6NBound_926_ok))))
        (Packed53.rangeSplit 930
          (Packed53.rangeSplit 928
            (Packed53.rangeOne case6NBound_927_ok)
            (Packed53.rangeSplit 929
              (Packed53.rangeOne case6NBound_928_ok)
              (Packed53.rangeOne case6NBound_929_ok)))
          (Packed53.rangeSplit 931
            (Packed53.rangeOne case6NBound_930_ok)
            (Packed53.rangeSplit 932
              (Packed53.rangeOne case6NBound_931_ok)
              (Packed53.rangeOne case6NBound_932_ok)))))
      (Packed53.rangeSplit 938
        (Packed53.rangeSplit 935
          (Packed53.rangeSplit 934
            (Packed53.rangeOne case6NBound_933_ok)
            (Packed53.rangeOne case6NBound_934_ok))
          (Packed53.rangeSplit 936
            (Packed53.rangeOne case6NBound_935_ok)
            (Packed53.rangeSplit 937
              (Packed53.rangeOne case6NBound_936_ok)
              (Packed53.rangeOne case6NBound_937_ok))))
        (Packed53.rangeSplit 941
          (Packed53.rangeSplit 939
            (Packed53.rangeOne case6NBound_938_ok)
            (Packed53.rangeSplit 940
              (Packed53.rangeOne case6NBound_939_ok)
              (Packed53.rangeOne case6NBound_940_ok)))
          (Packed53.rangeSplit 942
            (Packed53.rangeOne case6NBound_941_ok)
            (Packed53.rangeSplit 943
              (Packed53.rangeOne case6NBound_942_ok)
              (Packed53.rangeOne case6NBound_943_ok))))))
    (Packed53.rangeSplit 955
      (Packed53.rangeSplit 949
        (Packed53.rangeSplit 946
          (Packed53.rangeSplit 945
            (Packed53.rangeOne case6NBound_944_ok)
            (Packed53.rangeOne case6NBound_945_ok))
          (Packed53.rangeSplit 947
            (Packed53.rangeOne case6NBound_946_ok)
            (Packed53.rangeSplit 948
              (Packed53.rangeOne case6NBound_947_ok)
              (Packed53.rangeOne case6NBound_948_ok))))
        (Packed53.rangeSplit 952
          (Packed53.rangeSplit 950
            (Packed53.rangeOne case6NBound_949_ok)
            (Packed53.rangeSplit 951
              (Packed53.rangeOne case6NBound_950_ok)
              (Packed53.rangeOne case6NBound_951_ok)))
          (Packed53.rangeSplit 953
            (Packed53.rangeOne case6NBound_952_ok)
            (Packed53.rangeSplit 954
              (Packed53.rangeOne case6NBound_953_ok)
              (Packed53.rangeOne case6NBound_954_ok)))))
      (Packed53.rangeSplit 961
        (Packed53.rangeSplit 958
          (Packed53.rangeSplit 956
            (Packed53.rangeOne case6NBound_955_ok)
            (Packed53.rangeSplit 957
              (Packed53.rangeOne case6NBound_956_ok)
              (Packed53.rangeOne case6NBound_957_ok)))
          (Packed53.rangeSplit 959
            (Packed53.rangeOne case6NBound_958_ok)
            (Packed53.rangeSplit 960
              (Packed53.rangeOne case6NBound_959_ok)
              (Packed53.rangeOne case6NBound_960_ok))))
        (Packed53.rangeSplit 964
          (Packed53.rangeSplit 962
            (Packed53.rangeOne case6NBound_961_ok)
            (Packed53.rangeSplit 963
              (Packed53.rangeOne case6NBound_962_ok)
              (Packed53.rangeOne case6NBound_963_ok)))
          (Packed53.rangeSplit 965
            (Packed53.rangeOne case6NBound_964_ok)
            (Packed53.rangeSplit 966
              (Packed53.rangeOne case6NBound_965_ok)
              (Packed53.rangeOne case6NBound_966_ok)))))))

theorem case6MRow_bind_c26 (i : ℕ) (h1 : 922 ≤ i) (h2 : i < 967) :
    case6MRows_26.getD (i - 922) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 944
    (Packed53.rangeSplit 933
      (Packed53.rangeSplit 927
        (Packed53.rangeSplit 924
          (Packed53.rangeSplit 923
            (Packed53.rangeOne case6MRow_922_bind)
            (Packed53.rangeOne case6MRow_923_bind))
          (Packed53.rangeSplit 925
            (Packed53.rangeOne case6MRow_924_bind)
            (Packed53.rangeSplit 926
              (Packed53.rangeOne case6MRow_925_bind)
              (Packed53.rangeOne case6MRow_926_bind))))
        (Packed53.rangeSplit 930
          (Packed53.rangeSplit 928
            (Packed53.rangeOne case6MRow_927_bind)
            (Packed53.rangeSplit 929
              (Packed53.rangeOne case6MRow_928_bind)
              (Packed53.rangeOne case6MRow_929_bind)))
          (Packed53.rangeSplit 931
            (Packed53.rangeOne case6MRow_930_bind)
            (Packed53.rangeSplit 932
              (Packed53.rangeOne case6MRow_931_bind)
              (Packed53.rangeOne case6MRow_932_bind)))))
      (Packed53.rangeSplit 938
        (Packed53.rangeSplit 935
          (Packed53.rangeSplit 934
            (Packed53.rangeOne case6MRow_933_bind)
            (Packed53.rangeOne case6MRow_934_bind))
          (Packed53.rangeSplit 936
            (Packed53.rangeOne case6MRow_935_bind)
            (Packed53.rangeSplit 937
              (Packed53.rangeOne case6MRow_936_bind)
              (Packed53.rangeOne case6MRow_937_bind))))
        (Packed53.rangeSplit 941
          (Packed53.rangeSplit 939
            (Packed53.rangeOne case6MRow_938_bind)
            (Packed53.rangeSplit 940
              (Packed53.rangeOne case6MRow_939_bind)
              (Packed53.rangeOne case6MRow_940_bind)))
          (Packed53.rangeSplit 942
            (Packed53.rangeOne case6MRow_941_bind)
            (Packed53.rangeSplit 943
              (Packed53.rangeOne case6MRow_942_bind)
              (Packed53.rangeOne case6MRow_943_bind))))))
    (Packed53.rangeSplit 955
      (Packed53.rangeSplit 949
        (Packed53.rangeSplit 946
          (Packed53.rangeSplit 945
            (Packed53.rangeOne case6MRow_944_bind)
            (Packed53.rangeOne case6MRow_945_bind))
          (Packed53.rangeSplit 947
            (Packed53.rangeOne case6MRow_946_bind)
            (Packed53.rangeSplit 948
              (Packed53.rangeOne case6MRow_947_bind)
              (Packed53.rangeOne case6MRow_948_bind))))
        (Packed53.rangeSplit 952
          (Packed53.rangeSplit 950
            (Packed53.rangeOne case6MRow_949_bind)
            (Packed53.rangeSplit 951
              (Packed53.rangeOne case6MRow_950_bind)
              (Packed53.rangeOne case6MRow_951_bind)))
          (Packed53.rangeSplit 953
            (Packed53.rangeOne case6MRow_952_bind)
            (Packed53.rangeSplit 954
              (Packed53.rangeOne case6MRow_953_bind)
              (Packed53.rangeOne case6MRow_954_bind)))))
      (Packed53.rangeSplit 961
        (Packed53.rangeSplit 958
          (Packed53.rangeSplit 956
            (Packed53.rangeOne case6MRow_955_bind)
            (Packed53.rangeSplit 957
              (Packed53.rangeOne case6MRow_956_bind)
              (Packed53.rangeOne case6MRow_957_bind)))
          (Packed53.rangeSplit 959
            (Packed53.rangeOne case6MRow_958_bind)
            (Packed53.rangeSplit 960
              (Packed53.rangeOne case6MRow_959_bind)
              (Packed53.rangeOne case6MRow_960_bind))))
        (Packed53.rangeSplit 964
          (Packed53.rangeSplit 962
            (Packed53.rangeOne case6MRow_961_bind)
            (Packed53.rangeSplit 963
              (Packed53.rangeOne case6MRow_962_bind)
              (Packed53.rangeOne case6MRow_963_bind)))
          (Packed53.rangeSplit 965
            (Packed53.rangeOne case6MRow_964_bind)
            (Packed53.rangeSplit 966
              (Packed53.rangeOne case6MRow_965_bind)
              (Packed53.rangeOne case6MRow_966_bind)))))))

theorem case6Row_ok_c26 (i : ℕ) (h1 : 922 ≤ i) (h2 : i < 967) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_26.getD (i - 922) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 944
    (Packed53.rangeSplit 933
      (Packed53.rangeSplit 927
        (Packed53.rangeSplit 924
          (Packed53.rangeSplit 923
            (Packed53.rangeOne case6Row_922_ok)
            (Packed53.rangeOne case6Row_923_ok))
          (Packed53.rangeSplit 925
            (Packed53.rangeOne case6Row_924_ok)
            (Packed53.rangeSplit 926
              (Packed53.rangeOne case6Row_925_ok)
              (Packed53.rangeOne case6Row_926_ok))))
        (Packed53.rangeSplit 930
          (Packed53.rangeSplit 928
            (Packed53.rangeOne case6Row_927_ok)
            (Packed53.rangeSplit 929
              (Packed53.rangeOne case6Row_928_ok)
              (Packed53.rangeOne case6Row_929_ok)))
          (Packed53.rangeSplit 931
            (Packed53.rangeOne case6Row_930_ok)
            (Packed53.rangeSplit 932
              (Packed53.rangeOne case6Row_931_ok)
              (Packed53.rangeOne case6Row_932_ok)))))
      (Packed53.rangeSplit 938
        (Packed53.rangeSplit 935
          (Packed53.rangeSplit 934
            (Packed53.rangeOne case6Row_933_ok)
            (Packed53.rangeOne case6Row_934_ok))
          (Packed53.rangeSplit 936
            (Packed53.rangeOne case6Row_935_ok)
            (Packed53.rangeSplit 937
              (Packed53.rangeOne case6Row_936_ok)
              (Packed53.rangeOne case6Row_937_ok))))
        (Packed53.rangeSplit 941
          (Packed53.rangeSplit 939
            (Packed53.rangeOne case6Row_938_ok)
            (Packed53.rangeSplit 940
              (Packed53.rangeOne case6Row_939_ok)
              (Packed53.rangeOne case6Row_940_ok)))
          (Packed53.rangeSplit 942
            (Packed53.rangeOne case6Row_941_ok)
            (Packed53.rangeSplit 943
              (Packed53.rangeOne case6Row_942_ok)
              (Packed53.rangeOne case6Row_943_ok))))))
    (Packed53.rangeSplit 955
      (Packed53.rangeSplit 949
        (Packed53.rangeSplit 946
          (Packed53.rangeSplit 945
            (Packed53.rangeOne case6Row_944_ok)
            (Packed53.rangeOne case6Row_945_ok))
          (Packed53.rangeSplit 947
            (Packed53.rangeOne case6Row_946_ok)
            (Packed53.rangeSplit 948
              (Packed53.rangeOne case6Row_947_ok)
              (Packed53.rangeOne case6Row_948_ok))))
        (Packed53.rangeSplit 952
          (Packed53.rangeSplit 950
            (Packed53.rangeOne case6Row_949_ok)
            (Packed53.rangeSplit 951
              (Packed53.rangeOne case6Row_950_ok)
              (Packed53.rangeOne case6Row_951_ok)))
          (Packed53.rangeSplit 953
            (Packed53.rangeOne case6Row_952_ok)
            (Packed53.rangeSplit 954
              (Packed53.rangeOne case6Row_953_ok)
              (Packed53.rangeOne case6Row_954_ok)))))
      (Packed53.rangeSplit 961
        (Packed53.rangeSplit 958
          (Packed53.rangeSplit 956
            (Packed53.rangeOne case6Row_955_ok)
            (Packed53.rangeSplit 957
              (Packed53.rangeOne case6Row_956_ok)
              (Packed53.rangeOne case6Row_957_ok)))
          (Packed53.rangeSplit 959
            (Packed53.rangeOne case6Row_958_ok)
            (Packed53.rangeSplit 960
              (Packed53.rangeOne case6Row_959_ok)
              (Packed53.rangeOne case6Row_960_ok))))
        (Packed53.rangeSplit 964
          (Packed53.rangeSplit 962
            (Packed53.rangeOne case6Row_961_ok)
            (Packed53.rangeSplit 963
              (Packed53.rangeOne case6Row_962_ok)
              (Packed53.rangeOne case6Row_963_ok)))
          (Packed53.rangeSplit 965
            (Packed53.rangeOne case6Row_964_ok)
            (Packed53.rangeSplit 966
              (Packed53.rangeOne case6Row_965_ok)
              (Packed53.rangeOne case6Row_966_ok)))))))

end Conjectures.Erdos.P931
