module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_931 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 931 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_931_bind : case9MRow_931 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 931 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_931_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 931 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_931_ok : checkLimbsB 32 4294967296 1009 1919 931 0 (spComb 0 case9MRow_931 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_932 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 932 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_932_bind : case9MRow_932 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 932 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_932_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 932 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_932_ok : checkLimbsB 32 4294967296 1009 1919 932 0 (spComb 0 case9MRow_932 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_933 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 933 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_933_bind : case9MRow_933 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 933 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_933_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 933 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_933_ok : checkLimbsB 32 4294967296 1009 1919 933 0 (spComb 0 case9MRow_933 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_934 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 934 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_934_bind : case9MRow_934 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 934 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_934_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 934 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_934_ok : checkLimbsB 32 4294967296 1009 1919 934 0 (spComb 0 case9MRow_934 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_935 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 935 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_935_bind : case9MRow_935 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 935 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_935_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 935 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_935_ok : checkLimbsB 32 4294967296 1009 1919 935 0 (spComb 0 case9MRow_935 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_936 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 936 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_936_bind : case9MRow_936 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 936 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_936_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 936 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_936_ok : checkLimbsB 32 4294967296 1009 1919 936 0 (spComb 0 case9MRow_936 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_937 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 937 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_937_bind : case9MRow_937 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 937 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_937_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 937 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_937_ok : checkLimbsB 32 4294967296 1009 1919 937 0 (spComb 0 case9MRow_937 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_938 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 938 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_938_bind : case9MRow_938 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 938 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_938_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 938 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_938_ok : checkLimbsB 32 4294967296 1009 1919 938 0 (spComb 0 case9MRow_938 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_939 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 939 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_939_bind : case9MRow_939 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 939 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_939_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 939 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_939_ok : checkLimbsB 32 4294967296 1009 1919 939 0 (spComb 0 case9MRow_939 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_940 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 940 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_940_bind : case9MRow_940 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 940 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_940_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 940 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_940_ok : checkLimbsB 32 4294967296 1009 1919 940 0 (spComb 0 case9MRow_940 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_941 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 941 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_941_bind : case9MRow_941 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 941 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_941_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 941 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_941_ok : checkLimbsB 32 4294967296 1009 1919 941 0 (spComb 0 case9MRow_941 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_942 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 942 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_942_bind : case9MRow_942 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 942 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_942_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 942 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_942_ok : checkLimbsB 32 4294967296 1009 1919 942 0 (spComb 0 case9MRow_942 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_943 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 943 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_943_bind : case9MRow_943 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 943 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_943_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 943 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_943_ok : checkLimbsB 32 4294967296 1009 1919 943 0 (spComb 0 case9MRow_943 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_944 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 944 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_944_bind : case9MRow_944 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 944 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_944_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 944 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_944_ok : checkLimbsB 32 4294967296 1009 1919 944 0 (spComb 0 case9MRow_944 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_945 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 945 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_945_bind : case9MRow_945 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 945 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_945_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 945 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_945_ok : checkLimbsB 32 4294967296 1009 1919 945 0 (spComb 0 case9MRow_945 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_946 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 946 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_946_bind : case9MRow_946 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 946 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_946_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 946 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_946_ok : checkLimbsB 32 4294967296 1009 1919 946 0 (spComb 0 case9MRow_946 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_947 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 947 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_947_bind : case9MRow_947 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 947 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_947_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 947 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_947_ok : checkLimbsB 32 4294967296 1009 1919 947 0 (spComb 0 case9MRow_947 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_948 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 948 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_948_bind : case9MRow_948 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 948 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_948_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 948 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_948_ok : checkLimbsB 32 4294967296 1009 1919 948 0 (spComb 0 case9MRow_948 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_949 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 949 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_949_bind : case9MRow_949 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 949 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_949_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 949 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_949_ok : checkLimbsB 32 4294967296 1009 1919 949 0 (spComb 0 case9MRow_949 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_950 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 950 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_950_bind : case9MRow_950 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 950 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_950_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 950 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_950_ok : checkLimbsB 32 4294967296 1009 1919 950 0 (spComb 0 case9MRow_950 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_951 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 951 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_951_bind : case9MRow_951 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 951 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_951_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 951 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_951_ok : checkLimbsB 32 4294967296 1009 1919 951 0 (spComb 0 case9MRow_951 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_952 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 952 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_952_bind : case9MRow_952 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 952 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_952_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 952 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_952_ok : checkLimbsB 32 4294967296 1009 1919 952 0 (spComb 0 case9MRow_952 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_953 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 953 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_953_bind : case9MRow_953 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 953 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_953_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 953 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_953_ok : checkLimbsB 32 4294967296 1009 1919 953 0 (spComb 0 case9MRow_953 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_954 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 954 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_954_bind : case9MRow_954 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 954 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_954_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 954 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_954_ok : checkLimbsB 32 4294967296 1009 1919 954 0 (spComb 0 case9MRow_954 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_955 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 955 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_955_bind : case9MRow_955 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 955 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_955_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 955 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_955_ok : checkLimbsB 32 4294967296 1009 1919 955 0 (spComb 0 case9MRow_955 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_956 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 956 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_956_bind : case9MRow_956 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 956 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_956_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 956 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_956_ok : checkLimbsB 32 4294967296 1009 1919 956 0 (spComb 0 case9MRow_956 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_957 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 957 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_957_bind : case9MRow_957 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 957 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_957_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 957 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_957_ok : checkLimbsB 32 4294967296 1009 1919 957 0 (spComb 0 case9MRow_957 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_958 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 958 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_958_bind : case9MRow_958 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 958 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_958_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 958 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_958_ok : checkLimbsB 32 4294967296 1009 1919 958 0 (spComb 0 case9MRow_958 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_959 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 959 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_959_bind : case9MRow_959 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 959 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_959_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 959 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_959_ok : checkLimbsB 32 4294967296 1009 1919 959 0 (spComb 0 case9MRow_959 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_960 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 960 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_960_bind : case9MRow_960 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 960 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_960_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 960 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_960_ok : checkLimbsB 32 4294967296 1009 1919 960 0 (spComb 0 case9MRow_960 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_961 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 961 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_961_bind : case9MRow_961 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 961 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_961_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 961 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_961_ok : checkLimbsB 32 4294967296 1009 1919 961 0 (spComb 0 case9MRow_961 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_962 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 962 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_962_bind : case9MRow_962 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 962 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_962_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 962 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_962_ok : checkLimbsB 32 4294967296 1009 1919 962 0 (spComb 0 case9MRow_962 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_963 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 963 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_963_bind : case9MRow_963 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 963 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_963_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 963 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_963_ok : checkLimbsB 32 4294967296 1009 1919 963 0 (spComb 0 case9MRow_963 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_964 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 964 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_964_bind : case9MRow_964 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 964 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_964_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 964 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_964_ok : checkLimbsB 32 4294967296 1009 1919 964 0 (spComb 0 case9MRow_964 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_965 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 965 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_965_bind : case9MRow_965 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 965 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_965_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 965 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_965_ok : checkLimbsB 32 4294967296 1009 1919 965 0 (spComb 0 case9MRow_965 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_966 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 966 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_966_bind : case9MRow_966 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 966 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_966_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 966 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_966_ok : checkLimbsB 32 4294967296 1009 1919 966 0 (spComb 0 case9MRow_966 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_967 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 967 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_967_bind : case9MRow_967 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 967 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_967_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 967 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_967_ok : checkLimbsB 32 4294967296 1009 1919 967 0 (spComb 0 case9MRow_967 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_968 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 968 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_968_bind : case9MRow_968 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 968 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_968_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 968 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_968_ok : checkLimbsB 32 4294967296 1009 1919 968 0 (spComb 0 case9MRow_968 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_969 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 969 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_969_bind : case9MRow_969 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 969 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_969_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 969 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_969_ok : checkLimbsB 32 4294967296 1009 1919 969 0 (spComb 0 case9MRow_969 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_970 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 970 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_970_bind : case9MRow_970 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 970 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_970_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 970 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_970_ok : checkLimbsB 32 4294967296 1009 1919 970 0 (spComb 0 case9MRow_970 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
