module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case10.FiveThreeCase10NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case10MRow_930 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 930 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_930_bind : case10MRow_930 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 930 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_930_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 930 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_930_ok : checkLimbsB 32 4294967296 1009 1017 930 0 (spComb 0 case10MRow_930 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_931 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 931 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_931_bind : case10MRow_931 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 931 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_931_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 931 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_931_ok : checkLimbsB 32 4294967296 1009 1017 931 0 (spComb 0 case10MRow_931 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_932 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 932 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_932_bind : case10MRow_932 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 932 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_932_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 932 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_932_ok : checkLimbsB 32 4294967296 1009 1017 932 0 (spComb 0 case10MRow_932 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_933 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 933 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_933_bind : case10MRow_933 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 933 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_933_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 933 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_933_ok : checkLimbsB 32 4294967296 1009 1017 933 0 (spComb 0 case10MRow_933 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_934 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 934 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_934_bind : case10MRow_934 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 934 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_934_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 934 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_934_ok : checkLimbsB 32 4294967296 1009 1017 934 0 (spComb 0 case10MRow_934 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_935 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 935 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_935_bind : case10MRow_935 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 935 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_935_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 935 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_935_ok : checkLimbsB 32 4294967296 1009 1017 935 0 (spComb 0 case10MRow_935 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_936 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 936 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_936_bind : case10MRow_936 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 936 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_936_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 936 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_936_ok : checkLimbsB 32 4294967296 1009 1017 936 0 (spComb 0 case10MRow_936 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_937 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 937 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_937_bind : case10MRow_937 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 937 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_937_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 937 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_937_ok : checkLimbsB 32 4294967296 1009 1017 937 0 (spComb 0 case10MRow_937 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_938 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 938 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_938_bind : case10MRow_938 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 938 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_938_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 938 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_938_ok : checkLimbsB 32 4294967296 1009 1017 938 0 (spComb 0 case10MRow_938 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_939 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 939 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_939_bind : case10MRow_939 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 939 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_939_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 939 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_939_ok : checkLimbsB 32 4294967296 1009 1017 939 0 (spComb 0 case10MRow_939 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_940 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 940 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_940_bind : case10MRow_940 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 940 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_940_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 940 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_940_ok : checkLimbsB 32 4294967296 1009 1017 940 0 (spComb 0 case10MRow_940 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_941 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 941 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_941_bind : case10MRow_941 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 941 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_941_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 941 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_941_ok : checkLimbsB 32 4294967296 1009 1017 941 0 (spComb 0 case10MRow_941 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_942 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 942 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_942_bind : case10MRow_942 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 942 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_942_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 942 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_942_ok : checkLimbsB 32 4294967296 1009 1017 942 0 (spComb 0 case10MRow_942 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_943 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 943 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_943_bind : case10MRow_943 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 943 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_943_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 943 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_943_ok : checkLimbsB 32 4294967296 1009 1017 943 0 (spComb 0 case10MRow_943 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_944 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 944 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_944_bind : case10MRow_944 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 944 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_944_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 944 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_944_ok : checkLimbsB 32 4294967296 1009 1017 944 0 (spComb 0 case10MRow_944 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_945 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 945 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_945_bind : case10MRow_945 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 945 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_945_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 945 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_945_ok : checkLimbsB 32 4294967296 1009 1017 945 0 (spComb 0 case10MRow_945 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_946 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 946 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_946_bind : case10MRow_946 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 946 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_946_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 946 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_946_ok : checkLimbsB 32 4294967296 1009 1017 946 0 (spComb 0 case10MRow_946 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_947 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 947 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_947_bind : case10MRow_947 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 947 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_947_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 947 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_947_ok : checkLimbsB 32 4294967296 1009 1017 947 0 (spComb 0 case10MRow_947 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_948 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 948 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_948_bind : case10MRow_948 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 948 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_948_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 948 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_948_ok : checkLimbsB 32 4294967296 1009 1017 948 0 (spComb 0 case10MRow_948 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_949 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 949 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_949_bind : case10MRow_949 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 949 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_949_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 949 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_949_ok : checkLimbsB 32 4294967296 1009 1017 949 0 (spComb 0 case10MRow_949 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_950 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 950 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_950_bind : case10MRow_950 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 950 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_950_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 950 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_950_ok : checkLimbsB 32 4294967296 1009 1017 950 0 (spComb 0 case10MRow_950 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_951 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 951 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_951_bind : case10MRow_951 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 951 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_951_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 951 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_951_ok : checkLimbsB 32 4294967296 1009 1017 951 0 (spComb 0 case10MRow_951 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_952 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 952 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_952_bind : case10MRow_952 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 952 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_952_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 952 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_952_ok : checkLimbsB 32 4294967296 1009 1017 952 0 (spComb 0 case10MRow_952 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_953 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 953 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_953_bind : case10MRow_953 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 953 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_953_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 953 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_953_ok : checkLimbsB 32 4294967296 1009 1017 953 0 (spComb 0 case10MRow_953 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_954 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 954 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_954_bind : case10MRow_954 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 954 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_954_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 954 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_954_ok : checkLimbsB 32 4294967296 1009 1017 954 0 (spComb 0 case10MRow_954 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_955 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 955 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_955_bind : case10MRow_955 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 955 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_955_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 955 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_955_ok : checkLimbsB 32 4294967296 1009 1017 955 0 (spComb 0 case10MRow_955 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_956 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 956 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_956_bind : case10MRow_956 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 956 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_956_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 956 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_956_ok : checkLimbsB 32 4294967296 1009 1017 956 0 (spComb 0 case10MRow_956 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_957 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 957 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_957_bind : case10MRow_957 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 957 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_957_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 957 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_957_ok : checkLimbsB 32 4294967296 1009 1017 957 0 (spComb 0 case10MRow_957 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_958 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 958 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_958_bind : case10MRow_958 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 958 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_958_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 958 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_958_ok : checkLimbsB 32 4294967296 1009 1017 958 0 (spComb 0 case10MRow_958 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_959 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 959 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_959_bind : case10MRow_959 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 959 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_959_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 959 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_959_ok : checkLimbsB 32 4294967296 1009 1017 959 0 (spComb 0 case10MRow_959 case10NPacked) = true := case10Product (by decide +kernel)

end Conjectures.Erdos.P931
