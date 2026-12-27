module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_935 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 935 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_935_bind : case3MRow_935 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 935 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_935_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 935 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_935_ok : checkLimbsB 32 4294967296 1009 1649 935 0 (spComb 0 case3MRow_935 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_936 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 936 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_936_bind : case3MRow_936 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 936 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_936_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 936 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_936_ok : checkLimbsB 32 4294967296 1009 1649 936 0 (spComb 0 case3MRow_936 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_937 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 937 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_937_bind : case3MRow_937 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 937 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_937_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 937 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_937_ok : checkLimbsB 32 4294967296 1009 1649 937 0 (spComb 0 case3MRow_937 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_938 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 938 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_938_bind : case3MRow_938 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 938 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_938_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 938 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_938_ok : checkLimbsB 32 4294967296 1009 1649 938 0 (spComb 0 case3MRow_938 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_939 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 939 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_939_bind : case3MRow_939 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 939 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_939_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 939 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_939_ok : checkLimbsB 32 4294967296 1009 1649 939 0 (spComb 0 case3MRow_939 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_940 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 940 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_940_bind : case3MRow_940 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 940 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_940_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 940 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_940_ok : checkLimbsB 32 4294967296 1009 1649 940 0 (spComb 0 case3MRow_940 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_941 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 941 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_941_bind : case3MRow_941 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 941 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_941_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 941 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_941_ok : checkLimbsB 32 4294967296 1009 1649 941 0 (spComb 0 case3MRow_941 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_942 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 942 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_942_bind : case3MRow_942 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 942 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_942_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 942 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_942_ok : checkLimbsB 32 4294967296 1009 1649 942 0 (spComb 0 case3MRow_942 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_943 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 943 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_943_bind : case3MRow_943 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 943 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_943_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 943 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_943_ok : checkLimbsB 32 4294967296 1009 1649 943 0 (spComb 0 case3MRow_943 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_944 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 944 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_944_bind : case3MRow_944 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 944 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_944_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 944 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_944_ok : checkLimbsB 32 4294967296 1009 1649 944 0 (spComb 0 case3MRow_944 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_945 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 945 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_945_bind : case3MRow_945 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 945 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_945_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 945 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_945_ok : checkLimbsB 32 4294967296 1009 1649 945 0 (spComb 0 case3MRow_945 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_946 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 946 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_946_bind : case3MRow_946 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 946 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_946_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 946 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_946_ok : checkLimbsB 32 4294967296 1009 1649 946 0 (spComb 0 case3MRow_946 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_947 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 947 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_947_bind : case3MRow_947 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 947 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_947_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 947 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_947_ok : checkLimbsB 32 4294967296 1009 1649 947 0 (spComb 0 case3MRow_947 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_948 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 948 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_948_bind : case3MRow_948 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 948 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_948_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 948 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_948_ok : checkLimbsB 32 4294967296 1009 1649 948 0 (spComb 0 case3MRow_948 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_949 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 949 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_949_bind : case3MRow_949 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 949 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_949_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 949 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_949_ok : checkLimbsB 32 4294967296 1009 1649 949 0 (spComb 0 case3MRow_949 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_950 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 950 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_950_bind : case3MRow_950 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 950 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_950_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 950 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_950_ok : checkLimbsB 32 4294967296 1009 1649 950 0 (spComb 0 case3MRow_950 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_951 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 951 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_951_bind : case3MRow_951 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 951 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_951_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 951 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_951_ok : checkLimbsB 32 4294967296 1009 1649 951 0 (spComb 0 case3MRow_951 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_952 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 952 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_952_bind : case3MRow_952 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 952 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_952_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 952 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_952_ok : checkLimbsB 32 4294967296 1009 1649 952 0 (spComb 0 case3MRow_952 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_953 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 953 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_953_bind : case3MRow_953 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 953 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_953_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 953 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_953_ok : checkLimbsB 32 4294967296 1009 1649 953 0 (spComb 0 case3MRow_953 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_954 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 954 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_954_bind : case3MRow_954 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 954 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_954_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 954 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_954_ok : checkLimbsB 32 4294967296 1009 1649 954 0 (spComb 0 case3MRow_954 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_955 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 955 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_955_bind : case3MRow_955 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 955 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_955_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 955 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_955_ok : checkLimbsB 32 4294967296 1009 1649 955 0 (spComb 0 case3MRow_955 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_956 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 956 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_956_bind : case3MRow_956 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 956 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_956_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 956 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_956_ok : checkLimbsB 32 4294967296 1009 1649 956 0 (spComb 0 case3MRow_956 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_957 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 957 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_957_bind : case3MRow_957 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 957 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_957_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 957 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_957_ok : checkLimbsB 32 4294967296 1009 1649 957 0 (spComb 0 case3MRow_957 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_958 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 958 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_958_bind : case3MRow_958 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 958 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_958_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 958 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_958_ok : checkLimbsB 32 4294967296 1009 1649 958 0 (spComb 0 case3MRow_958 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_959 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 959 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_959_bind : case3MRow_959 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 959 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_959_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 959 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_959_ok : checkLimbsB 32 4294967296 1009 1649 959 0 (spComb 0 case3MRow_959 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_960 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 960 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_960_bind : case3MRow_960 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 960 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_960_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 960 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_960_ok : checkLimbsB 32 4294967296 1009 1649 960 0 (spComb 0 case3MRow_960 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_961 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 961 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_961_bind : case3MRow_961 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 961 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_961_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 961 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_961_ok : checkLimbsB 32 4294967296 1009 1649 961 0 (spComb 0 case3MRow_961 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_962 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 962 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_962_bind : case3MRow_962 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 962 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_962_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 962 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_962_ok : checkLimbsB 32 4294967296 1009 1649 962 0 (spComb 0 case3MRow_962 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_963 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 963 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_963_bind : case3MRow_963 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 963 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_963_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 963 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_963_ok : checkLimbsB 32 4294967296 1009 1649 963 0 (spComb 0 case3MRow_963 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_964 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 964 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_964_bind : case3MRow_964 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 964 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_964_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 964 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_964_ok : checkLimbsB 32 4294967296 1009 1649 964 0 (spComb 0 case3MRow_964 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_965 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 965 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_965_bind : case3MRow_965 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 965 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_965_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 965 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_965_ok : checkLimbsB 32 4294967296 1009 1649 965 0 (spComb 0 case3MRow_965 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_966 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 966 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_966_bind : case3MRow_966 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 966 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_966_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 966 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_966_ok : checkLimbsB 32 4294967296 1009 1649 966 0 (spComb 0 case3MRow_966 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_967 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 967 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_967_bind : case3MRow_967 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 967 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_967_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 967 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_967_ok : checkLimbsB 32 4294967296 1009 1649 967 0 (spComb 0 case3MRow_967 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_968 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 968 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_968_bind : case3MRow_968 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 968 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_968_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 968 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_968_ok : checkLimbsB 32 4294967296 1009 1649 968 0 (spComb 0 case3MRow_968 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_969 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 969 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_969_bind : case3MRow_969 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 969 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_969_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 969 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_969_ok : checkLimbsB 32 4294967296 1009 1649 969 0 (spComb 0 case3MRow_969 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_970 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 970 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_970_bind : case3MRow_970 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 970 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_970_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 970 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_970_ok : checkLimbsB 32 4294967296 1009 1649 970 0 (spComb 0 case3MRow_970 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_971 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 971 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_971_bind : case3MRow_971 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 971 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_971_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 971 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_971_ok : checkLimbsB 32 4294967296 1009 1649 971 0 (spComb 0 case3MRow_971 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_972 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 972 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_972_bind : case3MRow_972 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 972 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_972_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 972 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_972_ok : checkLimbsB 32 4294967296 1009 1649 972 0 (spComb 0 case3MRow_972 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_973 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 973 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_973_bind : case3MRow_973 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 973 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_973_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 973 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_973_ok : checkLimbsB 32 4294967296 1009 1649 973 0 (spComb 0 case3MRow_973 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_974 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 974 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_974_bind : case3MRow_974 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 974 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_974_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 974 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_974_ok : checkLimbsB 32 4294967296 1009 1649 974 0 (spComb 0 case3MRow_974 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_975 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 975 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_975_bind : case3MRow_975 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 975 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_975_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 975 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_975_ok : checkLimbsB 32 4294967296 1009 1649 975 0 (spComb 0 case3MRow_975 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_976 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 976 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_976_bind : case3MRow_976 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 976 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_976_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 976 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_976_ok : checkLimbsB 32 4294967296 1009 1649 976 0 (spComb 0 case3MRow_976 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_977 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 977 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_977_bind : case3MRow_977 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 977 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_977_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 977 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_977_ok : checkLimbsB 32 4294967296 1009 1649 977 0 (spComb 0 case3MRow_977 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_978 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 978 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_978_bind : case3MRow_978 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 978 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_978_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 978 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_978_ok : checkLimbsB 32 4294967296 1009 1649 978 0 (spComb 0 case3MRow_978 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_979 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 979 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_979_bind : case3MRow_979 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 979 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_979_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 979 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_979_ok : checkLimbsB 32 4294967296 1009 1649 979 0 (spComb 0 case3MRow_979 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_28 : List (List ℕ) := [
  case3MRow_935, case3MRow_936, case3MRow_937, case3MRow_938, case3MRow_939, case3MRow_940, case3MRow_941, case3MRow_942,
  case3MRow_943, case3MRow_944, case3MRow_945, case3MRow_946, case3MRow_947, case3MRow_948, case3MRow_949, case3MRow_950,
  case3MRow_951, case3MRow_952, case3MRow_953, case3MRow_954, case3MRow_955, case3MRow_956, case3MRow_957, case3MRow_958,
  case3MRow_959, case3MRow_960, case3MRow_961, case3MRow_962, case3MRow_963, case3MRow_964, case3MRow_965, case3MRow_966,
  case3MRow_967, case3MRow_968, case3MRow_969, case3MRow_970, case3MRow_971, case3MRow_972, case3MRow_973, case3MRow_974,
  case3MRow_975, case3MRow_976, case3MRow_977, case3MRow_978, case3MRow_979
]
theorem case3MRows_28_len : case3MRows_28.length = 45 := by simp only [case3MRows_28, List.length_cons, List.length_nil]

theorem case3NBound_c28 (i : ℕ) (h1 : 935 ≤ i) (h2 : i < 980) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 957
    (Packed53.rangeSplit 946
      (Packed53.rangeSplit 940
        (Packed53.rangeSplit 937
          (Packed53.rangeSplit 936
            (Packed53.rangeOne case3NBound_935_ok)
            (Packed53.rangeOne case3NBound_936_ok))
          (Packed53.rangeSplit 938
            (Packed53.rangeOne case3NBound_937_ok)
            (Packed53.rangeSplit 939
              (Packed53.rangeOne case3NBound_938_ok)
              (Packed53.rangeOne case3NBound_939_ok))))
        (Packed53.rangeSplit 943
          (Packed53.rangeSplit 941
            (Packed53.rangeOne case3NBound_940_ok)
            (Packed53.rangeSplit 942
              (Packed53.rangeOne case3NBound_941_ok)
              (Packed53.rangeOne case3NBound_942_ok)))
          (Packed53.rangeSplit 944
            (Packed53.rangeOne case3NBound_943_ok)
            (Packed53.rangeSplit 945
              (Packed53.rangeOne case3NBound_944_ok)
              (Packed53.rangeOne case3NBound_945_ok)))))
      (Packed53.rangeSplit 951
        (Packed53.rangeSplit 948
          (Packed53.rangeSplit 947
            (Packed53.rangeOne case3NBound_946_ok)
            (Packed53.rangeOne case3NBound_947_ok))
          (Packed53.rangeSplit 949
            (Packed53.rangeOne case3NBound_948_ok)
            (Packed53.rangeSplit 950
              (Packed53.rangeOne case3NBound_949_ok)
              (Packed53.rangeOne case3NBound_950_ok))))
        (Packed53.rangeSplit 954
          (Packed53.rangeSplit 952
            (Packed53.rangeOne case3NBound_951_ok)
            (Packed53.rangeSplit 953
              (Packed53.rangeOne case3NBound_952_ok)
              (Packed53.rangeOne case3NBound_953_ok)))
          (Packed53.rangeSplit 955
            (Packed53.rangeOne case3NBound_954_ok)
            (Packed53.rangeSplit 956
              (Packed53.rangeOne case3NBound_955_ok)
              (Packed53.rangeOne case3NBound_956_ok))))))
    (Packed53.rangeSplit 968
      (Packed53.rangeSplit 962
        (Packed53.rangeSplit 959
          (Packed53.rangeSplit 958
            (Packed53.rangeOne case3NBound_957_ok)
            (Packed53.rangeOne case3NBound_958_ok))
          (Packed53.rangeSplit 960
            (Packed53.rangeOne case3NBound_959_ok)
            (Packed53.rangeSplit 961
              (Packed53.rangeOne case3NBound_960_ok)
              (Packed53.rangeOne case3NBound_961_ok))))
        (Packed53.rangeSplit 965
          (Packed53.rangeSplit 963
            (Packed53.rangeOne case3NBound_962_ok)
            (Packed53.rangeSplit 964
              (Packed53.rangeOne case3NBound_963_ok)
              (Packed53.rangeOne case3NBound_964_ok)))
          (Packed53.rangeSplit 966
            (Packed53.rangeOne case3NBound_965_ok)
            (Packed53.rangeSplit 967
              (Packed53.rangeOne case3NBound_966_ok)
              (Packed53.rangeOne case3NBound_967_ok)))))
      (Packed53.rangeSplit 974
        (Packed53.rangeSplit 971
          (Packed53.rangeSplit 969
            (Packed53.rangeOne case3NBound_968_ok)
            (Packed53.rangeSplit 970
              (Packed53.rangeOne case3NBound_969_ok)
              (Packed53.rangeOne case3NBound_970_ok)))
          (Packed53.rangeSplit 972
            (Packed53.rangeOne case3NBound_971_ok)
            (Packed53.rangeSplit 973
              (Packed53.rangeOne case3NBound_972_ok)
              (Packed53.rangeOne case3NBound_973_ok))))
        (Packed53.rangeSplit 977
          (Packed53.rangeSplit 975
            (Packed53.rangeOne case3NBound_974_ok)
            (Packed53.rangeSplit 976
              (Packed53.rangeOne case3NBound_975_ok)
              (Packed53.rangeOne case3NBound_976_ok)))
          (Packed53.rangeSplit 978
            (Packed53.rangeOne case3NBound_977_ok)
            (Packed53.rangeSplit 979
              (Packed53.rangeOne case3NBound_978_ok)
              (Packed53.rangeOne case3NBound_979_ok)))))))

theorem case3MRow_bind_c28 (i : ℕ) (h1 : 935 ≤ i) (h2 : i < 980) :
    case3MRows_28.getD (i - 935) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 957
    (Packed53.rangeSplit 946
      (Packed53.rangeSplit 940
        (Packed53.rangeSplit 937
          (Packed53.rangeSplit 936
            (Packed53.rangeOne case3MRow_935_bind)
            (Packed53.rangeOne case3MRow_936_bind))
          (Packed53.rangeSplit 938
            (Packed53.rangeOne case3MRow_937_bind)
            (Packed53.rangeSplit 939
              (Packed53.rangeOne case3MRow_938_bind)
              (Packed53.rangeOne case3MRow_939_bind))))
        (Packed53.rangeSplit 943
          (Packed53.rangeSplit 941
            (Packed53.rangeOne case3MRow_940_bind)
            (Packed53.rangeSplit 942
              (Packed53.rangeOne case3MRow_941_bind)
              (Packed53.rangeOne case3MRow_942_bind)))
          (Packed53.rangeSplit 944
            (Packed53.rangeOne case3MRow_943_bind)
            (Packed53.rangeSplit 945
              (Packed53.rangeOne case3MRow_944_bind)
              (Packed53.rangeOne case3MRow_945_bind)))))
      (Packed53.rangeSplit 951
        (Packed53.rangeSplit 948
          (Packed53.rangeSplit 947
            (Packed53.rangeOne case3MRow_946_bind)
            (Packed53.rangeOne case3MRow_947_bind))
          (Packed53.rangeSplit 949
            (Packed53.rangeOne case3MRow_948_bind)
            (Packed53.rangeSplit 950
              (Packed53.rangeOne case3MRow_949_bind)
              (Packed53.rangeOne case3MRow_950_bind))))
        (Packed53.rangeSplit 954
          (Packed53.rangeSplit 952
            (Packed53.rangeOne case3MRow_951_bind)
            (Packed53.rangeSplit 953
              (Packed53.rangeOne case3MRow_952_bind)
              (Packed53.rangeOne case3MRow_953_bind)))
          (Packed53.rangeSplit 955
            (Packed53.rangeOne case3MRow_954_bind)
            (Packed53.rangeSplit 956
              (Packed53.rangeOne case3MRow_955_bind)
              (Packed53.rangeOne case3MRow_956_bind))))))
    (Packed53.rangeSplit 968
      (Packed53.rangeSplit 962
        (Packed53.rangeSplit 959
          (Packed53.rangeSplit 958
            (Packed53.rangeOne case3MRow_957_bind)
            (Packed53.rangeOne case3MRow_958_bind))
          (Packed53.rangeSplit 960
            (Packed53.rangeOne case3MRow_959_bind)
            (Packed53.rangeSplit 961
              (Packed53.rangeOne case3MRow_960_bind)
              (Packed53.rangeOne case3MRow_961_bind))))
        (Packed53.rangeSplit 965
          (Packed53.rangeSplit 963
            (Packed53.rangeOne case3MRow_962_bind)
            (Packed53.rangeSplit 964
              (Packed53.rangeOne case3MRow_963_bind)
              (Packed53.rangeOne case3MRow_964_bind)))
          (Packed53.rangeSplit 966
            (Packed53.rangeOne case3MRow_965_bind)
            (Packed53.rangeSplit 967
              (Packed53.rangeOne case3MRow_966_bind)
              (Packed53.rangeOne case3MRow_967_bind)))))
      (Packed53.rangeSplit 974
        (Packed53.rangeSplit 971
          (Packed53.rangeSplit 969
            (Packed53.rangeOne case3MRow_968_bind)
            (Packed53.rangeSplit 970
              (Packed53.rangeOne case3MRow_969_bind)
              (Packed53.rangeOne case3MRow_970_bind)))
          (Packed53.rangeSplit 972
            (Packed53.rangeOne case3MRow_971_bind)
            (Packed53.rangeSplit 973
              (Packed53.rangeOne case3MRow_972_bind)
              (Packed53.rangeOne case3MRow_973_bind))))
        (Packed53.rangeSplit 977
          (Packed53.rangeSplit 975
            (Packed53.rangeOne case3MRow_974_bind)
            (Packed53.rangeSplit 976
              (Packed53.rangeOne case3MRow_975_bind)
              (Packed53.rangeOne case3MRow_976_bind)))
          (Packed53.rangeSplit 978
            (Packed53.rangeOne case3MRow_977_bind)
            (Packed53.rangeSplit 979
              (Packed53.rangeOne case3MRow_978_bind)
              (Packed53.rangeOne case3MRow_979_bind)))))))

theorem case3Row_ok_c28 (i : ℕ) (h1 : 935 ≤ i) (h2 : i < 980) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_28.getD (i - 935) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 957
    (Packed53.rangeSplit 946
      (Packed53.rangeSplit 940
        (Packed53.rangeSplit 937
          (Packed53.rangeSplit 936
            (Packed53.rangeOne case3Row_935_ok)
            (Packed53.rangeOne case3Row_936_ok))
          (Packed53.rangeSplit 938
            (Packed53.rangeOne case3Row_937_ok)
            (Packed53.rangeSplit 939
              (Packed53.rangeOne case3Row_938_ok)
              (Packed53.rangeOne case3Row_939_ok))))
        (Packed53.rangeSplit 943
          (Packed53.rangeSplit 941
            (Packed53.rangeOne case3Row_940_ok)
            (Packed53.rangeSplit 942
              (Packed53.rangeOne case3Row_941_ok)
              (Packed53.rangeOne case3Row_942_ok)))
          (Packed53.rangeSplit 944
            (Packed53.rangeOne case3Row_943_ok)
            (Packed53.rangeSplit 945
              (Packed53.rangeOne case3Row_944_ok)
              (Packed53.rangeOne case3Row_945_ok)))))
      (Packed53.rangeSplit 951
        (Packed53.rangeSplit 948
          (Packed53.rangeSplit 947
            (Packed53.rangeOne case3Row_946_ok)
            (Packed53.rangeOne case3Row_947_ok))
          (Packed53.rangeSplit 949
            (Packed53.rangeOne case3Row_948_ok)
            (Packed53.rangeSplit 950
              (Packed53.rangeOne case3Row_949_ok)
              (Packed53.rangeOne case3Row_950_ok))))
        (Packed53.rangeSplit 954
          (Packed53.rangeSplit 952
            (Packed53.rangeOne case3Row_951_ok)
            (Packed53.rangeSplit 953
              (Packed53.rangeOne case3Row_952_ok)
              (Packed53.rangeOne case3Row_953_ok)))
          (Packed53.rangeSplit 955
            (Packed53.rangeOne case3Row_954_ok)
            (Packed53.rangeSplit 956
              (Packed53.rangeOne case3Row_955_ok)
              (Packed53.rangeOne case3Row_956_ok))))))
    (Packed53.rangeSplit 968
      (Packed53.rangeSplit 962
        (Packed53.rangeSplit 959
          (Packed53.rangeSplit 958
            (Packed53.rangeOne case3Row_957_ok)
            (Packed53.rangeOne case3Row_958_ok))
          (Packed53.rangeSplit 960
            (Packed53.rangeOne case3Row_959_ok)
            (Packed53.rangeSplit 961
              (Packed53.rangeOne case3Row_960_ok)
              (Packed53.rangeOne case3Row_961_ok))))
        (Packed53.rangeSplit 965
          (Packed53.rangeSplit 963
            (Packed53.rangeOne case3Row_962_ok)
            (Packed53.rangeSplit 964
              (Packed53.rangeOne case3Row_963_ok)
              (Packed53.rangeOne case3Row_964_ok)))
          (Packed53.rangeSplit 966
            (Packed53.rangeOne case3Row_965_ok)
            (Packed53.rangeSplit 967
              (Packed53.rangeOne case3Row_966_ok)
              (Packed53.rangeOne case3Row_967_ok)))))
      (Packed53.rangeSplit 974
        (Packed53.rangeSplit 971
          (Packed53.rangeSplit 969
            (Packed53.rangeOne case3Row_968_ok)
            (Packed53.rangeSplit 970
              (Packed53.rangeOne case3Row_969_ok)
              (Packed53.rangeOne case3Row_970_ok)))
          (Packed53.rangeSplit 972
            (Packed53.rangeOne case3Row_971_ok)
            (Packed53.rangeSplit 973
              (Packed53.rangeOne case3Row_972_ok)
              (Packed53.rangeOne case3Row_973_ok))))
        (Packed53.rangeSplit 977
          (Packed53.rangeSplit 975
            (Packed53.rangeOne case3Row_974_ok)
            (Packed53.rangeSplit 976
              (Packed53.rangeOne case3Row_975_ok)
              (Packed53.rangeOne case3Row_976_ok)))
          (Packed53.rangeSplit 978
            (Packed53.rangeOne case3Row_977_ok)
            (Packed53.rangeSplit 979
              (Packed53.rangeOne case3Row_978_ok)
              (Packed53.rangeOne case3Row_979_ok)))))))

end Conjectures.Erdos.P931
