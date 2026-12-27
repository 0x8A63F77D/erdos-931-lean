module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case2.FiveThreeCase2NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case2MRow_940 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 940 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_940_bind : case2MRow_940 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 940 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_940_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 940 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_940_ok : checkLimbsB 32 4294967296 1009 1050 940 0 (spComb 0 case2MRow_940 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_941 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 941 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_941_bind : case2MRow_941 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 941 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_941_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 941 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_941_ok : checkLimbsB 32 4294967296 1009 1050 941 0 (spComb 0 case2MRow_941 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_942 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 942 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_942_bind : case2MRow_942 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 942 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_942_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 942 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_942_ok : checkLimbsB 32 4294967296 1009 1050 942 0 (spComb 0 case2MRow_942 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_943 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 943 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_943_bind : case2MRow_943 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 943 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_943_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 943 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_943_ok : checkLimbsB 32 4294967296 1009 1050 943 0 (spComb 0 case2MRow_943 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_944 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 944 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_944_bind : case2MRow_944 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 944 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_944_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 944 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_944_ok : checkLimbsB 32 4294967296 1009 1050 944 0 (spComb 0 case2MRow_944 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_945 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 945 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_945_bind : case2MRow_945 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 945 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_945_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 945 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_945_ok : checkLimbsB 32 4294967296 1009 1050 945 0 (spComb 0 case2MRow_945 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_946 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 946 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_946_bind : case2MRow_946 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 946 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_946_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 946 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_946_ok : checkLimbsB 32 4294967296 1009 1050 946 0 (spComb 0 case2MRow_946 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_947 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 947 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_947_bind : case2MRow_947 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 947 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_947_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 947 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_947_ok : checkLimbsB 32 4294967296 1009 1050 947 0 (spComb 0 case2MRow_947 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_948 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 948 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_948_bind : case2MRow_948 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 948 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_948_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 948 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_948_ok : checkLimbsB 32 4294967296 1009 1050 948 0 (spComb 0 case2MRow_948 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_949 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 949 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_949_bind : case2MRow_949 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 949 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_949_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 949 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_949_ok : checkLimbsB 32 4294967296 1009 1050 949 0 (spComb 0 case2MRow_949 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_950 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 950 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_950_bind : case2MRow_950 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 950 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_950_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 950 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_950_ok : checkLimbsB 32 4294967296 1009 1050 950 0 (spComb 0 case2MRow_950 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_951 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 951 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_951_bind : case2MRow_951 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 951 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_951_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 951 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_951_ok : checkLimbsB 32 4294967296 1009 1050 951 0 (spComb 0 case2MRow_951 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_952 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 952 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_952_bind : case2MRow_952 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 952 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_952_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 952 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_952_ok : checkLimbsB 32 4294967296 1009 1050 952 0 (spComb 0 case2MRow_952 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_953 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 953 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_953_bind : case2MRow_953 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 953 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_953_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 953 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_953_ok : checkLimbsB 32 4294967296 1009 1050 953 0 (spComb 0 case2MRow_953 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_954 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 954 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_954_bind : case2MRow_954 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 954 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_954_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 954 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_954_ok : checkLimbsB 32 4294967296 1009 1050 954 0 (spComb 0 case2MRow_954 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_955 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 955 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_955_bind : case2MRow_955 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 955 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_955_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 955 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_955_ok : checkLimbsB 32 4294967296 1009 1050 955 0 (spComb 0 case2MRow_955 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_956 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 956 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_956_bind : case2MRow_956 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 956 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_956_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 956 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_956_ok : checkLimbsB 32 4294967296 1009 1050 956 0 (spComb 0 case2MRow_956 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_957 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 957 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_957_bind : case2MRow_957 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 957 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_957_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 957 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_957_ok : checkLimbsB 32 4294967296 1009 1050 957 0 (spComb 0 case2MRow_957 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_958 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 958 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_958_bind : case2MRow_958 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 958 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_958_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 958 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_958_ok : checkLimbsB 32 4294967296 1009 1050 958 0 (spComb 0 case2MRow_958 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_959 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 959 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_959_bind : case2MRow_959 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 959 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_959_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 959 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_959_ok : checkLimbsB 32 4294967296 1009 1050 959 0 (spComb 0 case2MRow_959 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_960 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 960 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_960_bind : case2MRow_960 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 960 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_960_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 960 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_960_ok : checkLimbsB 32 4294967296 1009 1050 960 0 (spComb 0 case2MRow_960 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_961 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 961 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_961_bind : case2MRow_961 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 961 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_961_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 961 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_961_ok : checkLimbsB 32 4294967296 1009 1050 961 0 (spComb 0 case2MRow_961 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_962 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 962 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_962_bind : case2MRow_962 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 962 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_962_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 962 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_962_ok : checkLimbsB 32 4294967296 1009 1050 962 0 (spComb 0 case2MRow_962 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_963 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 963 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_963_bind : case2MRow_963 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 963 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_963_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 963 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_963_ok : checkLimbsB 32 4294967296 1009 1050 963 0 (spComb 0 case2MRow_963 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_964 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 964 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_964_bind : case2MRow_964 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 964 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_964_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 964 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_964_ok : checkLimbsB 32 4294967296 1009 1050 964 0 (spComb 0 case2MRow_964 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_965 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 965 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_965_bind : case2MRow_965 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 965 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_965_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 965 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_965_ok : checkLimbsB 32 4294967296 1009 1050 965 0 (spComb 0 case2MRow_965 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_966 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 966 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_966_bind : case2MRow_966 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 966 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_966_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 966 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_966_ok : checkLimbsB 32 4294967296 1009 1050 966 0 (spComb 0 case2MRow_966 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_967 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 967 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_967_bind : case2MRow_967 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 967 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_967_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 967 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_967_ok : checkLimbsB 32 4294967296 1009 1050 967 0 (spComb 0 case2MRow_967 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_968 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 968 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_968_bind : case2MRow_968 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 968 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_968_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 968 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_968_ok : checkLimbsB 32 4294967296 1009 1050 968 0 (spComb 0 case2MRow_968 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_969 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 969 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_969_bind : case2MRow_969 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 969 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_969_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 969 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_969_ok : checkLimbsB 32 4294967296 1009 1050 969 0 (spComb 0 case2MRow_969 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_970 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 970 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_970_bind : case2MRow_970 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 970 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_970_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 970 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_970_ok : checkLimbsB 32 4294967296 1009 1050 970 0 (spComb 0 case2MRow_970 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_971 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 971 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_971_bind : case2MRow_971 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 971 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_971_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 971 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_971_ok : checkLimbsB 32 4294967296 1009 1050 971 0 (spComb 0 case2MRow_971 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_972 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 972 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_972_bind : case2MRow_972 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 972 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_972_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 972 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_972_ok : checkLimbsB 32 4294967296 1009 1050 972 0 (spComb 0 case2MRow_972 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_973 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 973 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_973_bind : case2MRow_973 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 973 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_973_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 973 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_973_ok : checkLimbsB 32 4294967296 1009 1050 973 0 (spComb 0 case2MRow_973 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_974 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 974 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_974_bind : case2MRow_974 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 974 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_974_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 974 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_974_ok : checkLimbsB 32 4294967296 1009 1050 974 0 (spComb 0 case2MRow_974 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_975 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 975 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_975_bind : case2MRow_975 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 975 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_975_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 975 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_975_ok : checkLimbsB 32 4294967296 1009 1050 975 0 (spComb 0 case2MRow_975 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_976 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 976 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_976_bind : case2MRow_976 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 976 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_976_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 976 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_976_ok : checkLimbsB 32 4294967296 1009 1050 976 0 (spComb 0 case2MRow_976 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_977 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 977 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_977_bind : case2MRow_977 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 977 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_977_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 977 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_977_ok : checkLimbsB 32 4294967296 1009 1050 977 0 (spComb 0 case2MRow_977 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_978 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 978 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_978_bind : case2MRow_978 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 978 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_978_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 978 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_978_ok : checkLimbsB 32 4294967296 1009 1050 978 0 (spComb 0 case2MRow_978 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_979 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 979 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_979_bind : case2MRow_979 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 979 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_979_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 979 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_979_ok : checkLimbsB 32 4294967296 1009 1050 979 0 (spComb 0 case2MRow_979 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_980 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 980 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_980_bind : case2MRow_980 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 980 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_980_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 980 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_980_ok : checkLimbsB 32 4294967296 1009 1050 980 0 (spComb 0 case2MRow_980 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_981 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 981 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_981_bind : case2MRow_981 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 981 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_981_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 981 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_981_ok : checkLimbsB 32 4294967296 1009 1050 981 0 (spComb 0 case2MRow_981 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_982 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 982 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_982_bind : case2MRow_982 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 982 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_982_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 982 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_982_ok : checkLimbsB 32 4294967296 1009 1050 982 0 (spComb 0 case2MRow_982 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_983 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 983 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_983_bind : case2MRow_983 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 983 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_983_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 983 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_983_ok : checkLimbsB 32 4294967296 1009 1050 983 0 (spComb 0 case2MRow_983 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_984 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 984 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_984_bind : case2MRow_984 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 984 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_984_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 984 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_984_ok : checkLimbsB 32 4294967296 1009 1050 984 0 (spComb 0 case2MRow_984 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_985 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 985 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_985_bind : case2MRow_985 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 985 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_985_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 985 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_985_ok : checkLimbsB 32 4294967296 1009 1050 985 0 (spComb 0 case2MRow_985 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_986 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 986 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_986_bind : case2MRow_986 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 986 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_986_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 986 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_986_ok : checkLimbsB 32 4294967296 1009 1050 986 0 (spComb 0 case2MRow_986 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_987 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 987 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_987_bind : case2MRow_987 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 987 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_987_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 987 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_987_ok : checkLimbsB 32 4294967296 1009 1050 987 0 (spComb 0 case2MRow_987 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_988 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 988 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_988_bind : case2MRow_988 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 988 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_988_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 988 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_988_ok : checkLimbsB 32 4294967296 1009 1050 988 0 (spComb 0 case2MRow_988 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_989 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 989 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_989_bind : case2MRow_989 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 989 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_989_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 989 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_989_ok : checkLimbsB 32 4294967296 1009 1050 989 0 (spComb 0 case2MRow_989 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_990 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 990 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_990_bind : case2MRow_990 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 990 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_990_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 990 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_990_ok : checkLimbsB 32 4294967296 1009 1050 990 0 (spComb 0 case2MRow_990 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_991 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 991 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_991_bind : case2MRow_991 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 991 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_991_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 991 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_991_ok : checkLimbsB 32 4294967296 1009 1050 991 0 (spComb 0 case2MRow_991 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_992 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 992 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_992_bind : case2MRow_992 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 992 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_992_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 992 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_992_ok : checkLimbsB 32 4294967296 1009 1050 992 0 (spComb 0 case2MRow_992 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_993 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 993 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_993_bind : case2MRow_993 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 993 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_993_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 993 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_993_ok : checkLimbsB 32 4294967296 1009 1050 993 0 (spComb 0 case2MRow_993 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_994 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 994 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_994_bind : case2MRow_994 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 994 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_994_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 994 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_994_ok : checkLimbsB 32 4294967296 1009 1050 994 0 (spComb 0 case2MRow_994 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_995 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 995 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_995_bind : case2MRow_995 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 995 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_995_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 995 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_995_ok : checkLimbsB 32 4294967296 1009 1050 995 0 (spComb 0 case2MRow_995 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_996 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 996 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_996_bind : case2MRow_996 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 996 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_996_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 996 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_996_ok : checkLimbsB 32 4294967296 1009 1050 996 0 (spComb 0 case2MRow_996 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_997 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 997 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_997_bind : case2MRow_997 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 997 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_997_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 997 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_997_ok : checkLimbsB 32 4294967296 1009 1050 997 0 (spComb 0 case2MRow_997 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_998 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 998 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_998_bind : case2MRow_998 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 998 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_998_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 998 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_998_ok : checkLimbsB 32 4294967296 1009 1050 998 0 (spComb 0 case2MRow_998 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_999 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 999 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_999_bind : case2MRow_999 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 999 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_999_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 999 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_999_ok : checkLimbsB 32 4294967296 1009 1050 999 0 (spComb 0 case2MRow_999 case2NPacked) = true := case2Product (by decide +kernel)

end Conjectures.Erdos.P931
