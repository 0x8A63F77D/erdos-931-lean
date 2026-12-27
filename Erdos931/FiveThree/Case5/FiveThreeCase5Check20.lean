module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_924 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 924 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_924_bind : case5MRow_924 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 924 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_924_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 924 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_924_ok : checkLimbsB 32 4294967296 1009 1397 924 0 (spComb 0 case5MRow_924 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_925 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 925 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_925_bind : case5MRow_925 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 925 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_925_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 925 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_925_ok : checkLimbsB 32 4294967296 1009 1397 925 0 (spComb 0 case5MRow_925 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_926 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 926 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_926_bind : case5MRow_926 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 926 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_926_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 926 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_926_ok : checkLimbsB 32 4294967296 1009 1397 926 0 (spComb 0 case5MRow_926 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_927 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 927 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_927_bind : case5MRow_927 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 927 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_927_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 927 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_927_ok : checkLimbsB 32 4294967296 1009 1397 927 0 (spComb 0 case5MRow_927 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_928 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 928 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_928_bind : case5MRow_928 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 928 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_928_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 928 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_928_ok : checkLimbsB 32 4294967296 1009 1397 928 0 (spComb 0 case5MRow_928 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_929 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 929 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_929_bind : case5MRow_929 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 929 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_929_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 929 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_929_ok : checkLimbsB 32 4294967296 1009 1397 929 0 (spComb 0 case5MRow_929 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_930 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 930 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_930_bind : case5MRow_930 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 930 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_930_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 930 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_930_ok : checkLimbsB 32 4294967296 1009 1397 930 0 (spComb 0 case5MRow_930 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_931 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 931 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_931_bind : case5MRow_931 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 931 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_931_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 931 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_931_ok : checkLimbsB 32 4294967296 1009 1397 931 0 (spComb 0 case5MRow_931 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_932 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 932 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_932_bind : case5MRow_932 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 932 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_932_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 932 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_932_ok : checkLimbsB 32 4294967296 1009 1397 932 0 (spComb 0 case5MRow_932 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_933 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 933 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_933_bind : case5MRow_933 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 933 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_933_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 933 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_933_ok : checkLimbsB 32 4294967296 1009 1397 933 0 (spComb 0 case5MRow_933 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_934 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 934 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_934_bind : case5MRow_934 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 934 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_934_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 934 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_934_ok : checkLimbsB 32 4294967296 1009 1397 934 0 (spComb 0 case5MRow_934 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_935 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 935 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_935_bind : case5MRow_935 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 935 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_935_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 935 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_935_ok : checkLimbsB 32 4294967296 1009 1397 935 0 (spComb 0 case5MRow_935 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_936 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 936 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_936_bind : case5MRow_936 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 936 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_936_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 936 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_936_ok : checkLimbsB 32 4294967296 1009 1397 936 0 (spComb 0 case5MRow_936 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_937 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 937 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_937_bind : case5MRow_937 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 937 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_937_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 937 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_937_ok : checkLimbsB 32 4294967296 1009 1397 937 0 (spComb 0 case5MRow_937 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_938 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 938 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_938_bind : case5MRow_938 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 938 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_938_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 938 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_938_ok : checkLimbsB 32 4294967296 1009 1397 938 0 (spComb 0 case5MRow_938 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_939 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 939 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_939_bind : case5MRow_939 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 939 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_939_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 939 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_939_ok : checkLimbsB 32 4294967296 1009 1397 939 0 (spComb 0 case5MRow_939 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_940 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 940 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_940_bind : case5MRow_940 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 940 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_940_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 940 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_940_ok : checkLimbsB 32 4294967296 1009 1397 940 0 (spComb 0 case5MRow_940 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_941 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 941 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_941_bind : case5MRow_941 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 941 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_941_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 941 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_941_ok : checkLimbsB 32 4294967296 1009 1397 941 0 (spComb 0 case5MRow_941 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_942 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 942 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_942_bind : case5MRow_942 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 942 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_942_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 942 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_942_ok : checkLimbsB 32 4294967296 1009 1397 942 0 (spComb 0 case5MRow_942 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_943 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 943 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_943_bind : case5MRow_943 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 943 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_943_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 943 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_943_ok : checkLimbsB 32 4294967296 1009 1397 943 0 (spComb 0 case5MRow_943 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_944 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 944 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_944_bind : case5MRow_944 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 944 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_944_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 944 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_944_ok : checkLimbsB 32 4294967296 1009 1397 944 0 (spComb 0 case5MRow_944 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_945 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 945 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_945_bind : case5MRow_945 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 945 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_945_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 945 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_945_ok : checkLimbsB 32 4294967296 1009 1397 945 0 (spComb 0 case5MRow_945 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_946 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 946 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_946_bind : case5MRow_946 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 946 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_946_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 946 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_946_ok : checkLimbsB 32 4294967296 1009 1397 946 0 (spComb 0 case5MRow_946 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_947 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 947 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_947_bind : case5MRow_947 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 947 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_947_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 947 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_947_ok : checkLimbsB 32 4294967296 1009 1397 947 0 (spComb 0 case5MRow_947 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_948 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 948 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_948_bind : case5MRow_948 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 948 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_948_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 948 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_948_ok : checkLimbsB 32 4294967296 1009 1397 948 0 (spComb 0 case5MRow_948 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_949 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 949 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_949_bind : case5MRow_949 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 949 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_949_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 949 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_949_ok : checkLimbsB 32 4294967296 1009 1397 949 0 (spComb 0 case5MRow_949 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_950 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 950 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_950_bind : case5MRow_950 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 950 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_950_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 950 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_950_ok : checkLimbsB 32 4294967296 1009 1397 950 0 (spComb 0 case5MRow_950 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_951 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 951 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_951_bind : case5MRow_951 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 951 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_951_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 951 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_951_ok : checkLimbsB 32 4294967296 1009 1397 951 0 (spComb 0 case5MRow_951 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_952 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 952 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_952_bind : case5MRow_952 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 952 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_952_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 952 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_952_ok : checkLimbsB 32 4294967296 1009 1397 952 0 (spComb 0 case5MRow_952 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_953 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 953 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_953_bind : case5MRow_953 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 953 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_953_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 953 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_953_ok : checkLimbsB 32 4294967296 1009 1397 953 0 (spComb 0 case5MRow_953 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_20 : List (List ℕ) := [
  case5MRow_924, case5MRow_925, case5MRow_926, case5MRow_927, case5MRow_928, case5MRow_929, case5MRow_930, case5MRow_931,
  case5MRow_932, case5MRow_933, case5MRow_934, case5MRow_935, case5MRow_936, case5MRow_937, case5MRow_938, case5MRow_939,
  case5MRow_940, case5MRow_941, case5MRow_942, case5MRow_943, case5MRow_944, case5MRow_945, case5MRow_946, case5MRow_947,
  case5MRow_948, case5MRow_949, case5MRow_950, case5MRow_951, case5MRow_952, case5MRow_953
]
theorem case5MRows_20_len : case5MRows_20.length = 30 := by simp only [case5MRows_20, List.length_cons, List.length_nil]

theorem case5NBound_c20 (i : ℕ) (h1 : 924 ≤ i) (h2 : i < 954) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 939
    (Packed53.rangeSplit 931
      (Packed53.rangeSplit 927
        (Packed53.rangeSplit 925
          (Packed53.rangeOne case5NBound_924_ok)
          (Packed53.rangeSplit 926
            (Packed53.rangeOne case5NBound_925_ok)
            (Packed53.rangeOne case5NBound_926_ok)))
        (Packed53.rangeSplit 929
          (Packed53.rangeSplit 928
            (Packed53.rangeOne case5NBound_927_ok)
            (Packed53.rangeOne case5NBound_928_ok))
          (Packed53.rangeSplit 930
            (Packed53.rangeOne case5NBound_929_ok)
            (Packed53.rangeOne case5NBound_930_ok))))
      (Packed53.rangeSplit 935
        (Packed53.rangeSplit 933
          (Packed53.rangeSplit 932
            (Packed53.rangeOne case5NBound_931_ok)
            (Packed53.rangeOne case5NBound_932_ok))
          (Packed53.rangeSplit 934
            (Packed53.rangeOne case5NBound_933_ok)
            (Packed53.rangeOne case5NBound_934_ok)))
        (Packed53.rangeSplit 937
          (Packed53.rangeSplit 936
            (Packed53.rangeOne case5NBound_935_ok)
            (Packed53.rangeOne case5NBound_936_ok))
          (Packed53.rangeSplit 938
            (Packed53.rangeOne case5NBound_937_ok)
            (Packed53.rangeOne case5NBound_938_ok)))))
    (Packed53.rangeSplit 946
      (Packed53.rangeSplit 942
        (Packed53.rangeSplit 940
          (Packed53.rangeOne case5NBound_939_ok)
          (Packed53.rangeSplit 941
            (Packed53.rangeOne case5NBound_940_ok)
            (Packed53.rangeOne case5NBound_941_ok)))
        (Packed53.rangeSplit 944
          (Packed53.rangeSplit 943
            (Packed53.rangeOne case5NBound_942_ok)
            (Packed53.rangeOne case5NBound_943_ok))
          (Packed53.rangeSplit 945
            (Packed53.rangeOne case5NBound_944_ok)
            (Packed53.rangeOne case5NBound_945_ok))))
      (Packed53.rangeSplit 950
        (Packed53.rangeSplit 948
          (Packed53.rangeSplit 947
            (Packed53.rangeOne case5NBound_946_ok)
            (Packed53.rangeOne case5NBound_947_ok))
          (Packed53.rangeSplit 949
            (Packed53.rangeOne case5NBound_948_ok)
            (Packed53.rangeOne case5NBound_949_ok)))
        (Packed53.rangeSplit 952
          (Packed53.rangeSplit 951
            (Packed53.rangeOne case5NBound_950_ok)
            (Packed53.rangeOne case5NBound_951_ok))
          (Packed53.rangeSplit 953
            (Packed53.rangeOne case5NBound_952_ok)
            (Packed53.rangeOne case5NBound_953_ok))))))

theorem case5MRow_bind_c20 (i : ℕ) (h1 : 924 ≤ i) (h2 : i < 954) :
    case5MRows_20.getD (i - 924) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 939
    (Packed53.rangeSplit 931
      (Packed53.rangeSplit 927
        (Packed53.rangeSplit 925
          (Packed53.rangeOne case5MRow_924_bind)
          (Packed53.rangeSplit 926
            (Packed53.rangeOne case5MRow_925_bind)
            (Packed53.rangeOne case5MRow_926_bind)))
        (Packed53.rangeSplit 929
          (Packed53.rangeSplit 928
            (Packed53.rangeOne case5MRow_927_bind)
            (Packed53.rangeOne case5MRow_928_bind))
          (Packed53.rangeSplit 930
            (Packed53.rangeOne case5MRow_929_bind)
            (Packed53.rangeOne case5MRow_930_bind))))
      (Packed53.rangeSplit 935
        (Packed53.rangeSplit 933
          (Packed53.rangeSplit 932
            (Packed53.rangeOne case5MRow_931_bind)
            (Packed53.rangeOne case5MRow_932_bind))
          (Packed53.rangeSplit 934
            (Packed53.rangeOne case5MRow_933_bind)
            (Packed53.rangeOne case5MRow_934_bind)))
        (Packed53.rangeSplit 937
          (Packed53.rangeSplit 936
            (Packed53.rangeOne case5MRow_935_bind)
            (Packed53.rangeOne case5MRow_936_bind))
          (Packed53.rangeSplit 938
            (Packed53.rangeOne case5MRow_937_bind)
            (Packed53.rangeOne case5MRow_938_bind)))))
    (Packed53.rangeSplit 946
      (Packed53.rangeSplit 942
        (Packed53.rangeSplit 940
          (Packed53.rangeOne case5MRow_939_bind)
          (Packed53.rangeSplit 941
            (Packed53.rangeOne case5MRow_940_bind)
            (Packed53.rangeOne case5MRow_941_bind)))
        (Packed53.rangeSplit 944
          (Packed53.rangeSplit 943
            (Packed53.rangeOne case5MRow_942_bind)
            (Packed53.rangeOne case5MRow_943_bind))
          (Packed53.rangeSplit 945
            (Packed53.rangeOne case5MRow_944_bind)
            (Packed53.rangeOne case5MRow_945_bind))))
      (Packed53.rangeSplit 950
        (Packed53.rangeSplit 948
          (Packed53.rangeSplit 947
            (Packed53.rangeOne case5MRow_946_bind)
            (Packed53.rangeOne case5MRow_947_bind))
          (Packed53.rangeSplit 949
            (Packed53.rangeOne case5MRow_948_bind)
            (Packed53.rangeOne case5MRow_949_bind)))
        (Packed53.rangeSplit 952
          (Packed53.rangeSplit 951
            (Packed53.rangeOne case5MRow_950_bind)
            (Packed53.rangeOne case5MRow_951_bind))
          (Packed53.rangeSplit 953
            (Packed53.rangeOne case5MRow_952_bind)
            (Packed53.rangeOne case5MRow_953_bind))))))

theorem case5Row_ok_c20 (i : ℕ) (h1 : 924 ≤ i) (h2 : i < 954) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_20.getD (i - 924) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 939
    (Packed53.rangeSplit 931
      (Packed53.rangeSplit 927
        (Packed53.rangeSplit 925
          (Packed53.rangeOne case5Row_924_ok)
          (Packed53.rangeSplit 926
            (Packed53.rangeOne case5Row_925_ok)
            (Packed53.rangeOne case5Row_926_ok)))
        (Packed53.rangeSplit 929
          (Packed53.rangeSplit 928
            (Packed53.rangeOne case5Row_927_ok)
            (Packed53.rangeOne case5Row_928_ok))
          (Packed53.rangeSplit 930
            (Packed53.rangeOne case5Row_929_ok)
            (Packed53.rangeOne case5Row_930_ok))))
      (Packed53.rangeSplit 935
        (Packed53.rangeSplit 933
          (Packed53.rangeSplit 932
            (Packed53.rangeOne case5Row_931_ok)
            (Packed53.rangeOne case5Row_932_ok))
          (Packed53.rangeSplit 934
            (Packed53.rangeOne case5Row_933_ok)
            (Packed53.rangeOne case5Row_934_ok)))
        (Packed53.rangeSplit 937
          (Packed53.rangeSplit 936
            (Packed53.rangeOne case5Row_935_ok)
            (Packed53.rangeOne case5Row_936_ok))
          (Packed53.rangeSplit 938
            (Packed53.rangeOne case5Row_937_ok)
            (Packed53.rangeOne case5Row_938_ok)))))
    (Packed53.rangeSplit 946
      (Packed53.rangeSplit 942
        (Packed53.rangeSplit 940
          (Packed53.rangeOne case5Row_939_ok)
          (Packed53.rangeSplit 941
            (Packed53.rangeOne case5Row_940_ok)
            (Packed53.rangeOne case5Row_941_ok)))
        (Packed53.rangeSplit 944
          (Packed53.rangeSplit 943
            (Packed53.rangeOne case5Row_942_ok)
            (Packed53.rangeOne case5Row_943_ok))
          (Packed53.rangeSplit 945
            (Packed53.rangeOne case5Row_944_ok)
            (Packed53.rangeOne case5Row_945_ok))))
      (Packed53.rangeSplit 950
        (Packed53.rangeSplit 948
          (Packed53.rangeSplit 947
            (Packed53.rangeOne case5Row_946_ok)
            (Packed53.rangeOne case5Row_947_ok))
          (Packed53.rangeSplit 949
            (Packed53.rangeOne case5Row_948_ok)
            (Packed53.rangeOne case5Row_949_ok)))
        (Packed53.rangeSplit 952
          (Packed53.rangeSplit 951
            (Packed53.rangeOne case5Row_950_ok)
            (Packed53.rangeOne case5Row_951_ok))
          (Packed53.rangeSplit 953
            (Packed53.rangeOne case5Row_952_ok)
            (Packed53.rangeOne case5Row_953_ok))))))

end Conjectures.Erdos.P931
