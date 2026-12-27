module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case8.FiveThreeCase8NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case8MRow_945 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 945 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_945_bind : case8MRow_945 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 945 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_945_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 945 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_945_ok : checkLimbsB 32 4294967296 1009 1286 945 0 (spComb 0 case8MRow_945 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_946 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 946 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_946_bind : case8MRow_946 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 946 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_946_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 946 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_946_ok : checkLimbsB 32 4294967296 1009 1286 946 0 (spComb 0 case8MRow_946 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_947 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 947 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_947_bind : case8MRow_947 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 947 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_947_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 947 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_947_ok : checkLimbsB 32 4294967296 1009 1286 947 0 (spComb 0 case8MRow_947 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_948 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 948 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_948_bind : case8MRow_948 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 948 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_948_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 948 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_948_ok : checkLimbsB 32 4294967296 1009 1286 948 0 (spComb 0 case8MRow_948 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_949 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 949 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_949_bind : case8MRow_949 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 949 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_949_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 949 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_949_ok : checkLimbsB 32 4294967296 1009 1286 949 0 (spComb 0 case8MRow_949 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_950 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 950 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_950_bind : case8MRow_950 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 950 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_950_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 950 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_950_ok : checkLimbsB 32 4294967296 1009 1286 950 0 (spComb 0 case8MRow_950 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_951 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 951 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_951_bind : case8MRow_951 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 951 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_951_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 951 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_951_ok : checkLimbsB 32 4294967296 1009 1286 951 0 (spComb 0 case8MRow_951 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_952 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 952 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_952_bind : case8MRow_952 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 952 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_952_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 952 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_952_ok : checkLimbsB 32 4294967296 1009 1286 952 0 (spComb 0 case8MRow_952 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_953 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 953 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_953_bind : case8MRow_953 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 953 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_953_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 953 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_953_ok : checkLimbsB 32 4294967296 1009 1286 953 0 (spComb 0 case8MRow_953 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_954 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 954 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_954_bind : case8MRow_954 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 954 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_954_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 954 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_954_ok : checkLimbsB 32 4294967296 1009 1286 954 0 (spComb 0 case8MRow_954 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_955 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 955 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_955_bind : case8MRow_955 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 955 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_955_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 955 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_955_ok : checkLimbsB 32 4294967296 1009 1286 955 0 (spComb 0 case8MRow_955 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_956 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 956 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_956_bind : case8MRow_956 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 956 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_956_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 956 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_956_ok : checkLimbsB 32 4294967296 1009 1286 956 0 (spComb 0 case8MRow_956 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_957 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 957 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_957_bind : case8MRow_957 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 957 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_957_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 957 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_957_ok : checkLimbsB 32 4294967296 1009 1286 957 0 (spComb 0 case8MRow_957 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_958 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 958 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_958_bind : case8MRow_958 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 958 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_958_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 958 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_958_ok : checkLimbsB 32 4294967296 1009 1286 958 0 (spComb 0 case8MRow_958 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_959 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 959 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_959_bind : case8MRow_959 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 959 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_959_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 959 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_959_ok : checkLimbsB 32 4294967296 1009 1286 959 0 (spComb 0 case8MRow_959 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_960 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 960 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_960_bind : case8MRow_960 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 960 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_960_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 960 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_960_ok : checkLimbsB 32 4294967296 1009 1286 960 0 (spComb 0 case8MRow_960 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_961 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 961 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_961_bind : case8MRow_961 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 961 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_961_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 961 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_961_ok : checkLimbsB 32 4294967296 1009 1286 961 0 (spComb 0 case8MRow_961 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_962 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 962 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_962_bind : case8MRow_962 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 962 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_962_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 962 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_962_ok : checkLimbsB 32 4294967296 1009 1286 962 0 (spComb 0 case8MRow_962 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_963 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 963 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_963_bind : case8MRow_963 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 963 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_963_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 963 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_963_ok : checkLimbsB 32 4294967296 1009 1286 963 0 (spComb 0 case8MRow_963 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_964 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 964 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_964_bind : case8MRow_964 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 964 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_964_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 964 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_964_ok : checkLimbsB 32 4294967296 1009 1286 964 0 (spComb 0 case8MRow_964 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_965 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 965 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_965_bind : case8MRow_965 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 965 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_965_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 965 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_965_ok : checkLimbsB 32 4294967296 1009 1286 965 0 (spComb 0 case8MRow_965 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_966 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 966 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_966_bind : case8MRow_966 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 966 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_966_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 966 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_966_ok : checkLimbsB 32 4294967296 1009 1286 966 0 (spComb 0 case8MRow_966 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_967 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 967 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_967_bind : case8MRow_967 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 967 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_967_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 967 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_967_ok : checkLimbsB 32 4294967296 1009 1286 967 0 (spComb 0 case8MRow_967 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_968 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 968 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_968_bind : case8MRow_968 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 968 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_968_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 968 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_968_ok : checkLimbsB 32 4294967296 1009 1286 968 0 (spComb 0 case8MRow_968 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_969 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 969 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_969_bind : case8MRow_969 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 969 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_969_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 969 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_969_ok : checkLimbsB 32 4294967296 1009 1286 969 0 (spComb 0 case8MRow_969 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_970 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 970 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_970_bind : case8MRow_970 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 970 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_970_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 970 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_970_ok : checkLimbsB 32 4294967296 1009 1286 970 0 (spComb 0 case8MRow_970 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_971 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 971 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_971_bind : case8MRow_971 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 971 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_971_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 971 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_971_ok : checkLimbsB 32 4294967296 1009 1286 971 0 (spComb 0 case8MRow_971 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_972 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 972 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_972_bind : case8MRow_972 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 972 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_972_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 972 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_972_ok : checkLimbsB 32 4294967296 1009 1286 972 0 (spComb 0 case8MRow_972 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_973 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 973 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_973_bind : case8MRow_973 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 973 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_973_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 973 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_973_ok : checkLimbsB 32 4294967296 1009 1286 973 0 (spComb 0 case8MRow_973 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_974 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 974 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_974_bind : case8MRow_974 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 974 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_974_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 974 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_974_ok : checkLimbsB 32 4294967296 1009 1286 974 0 (spComb 0 case8MRow_974 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_975 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 975 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_975_bind : case8MRow_975 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 975 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_975_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 975 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_975_ok : checkLimbsB 32 4294967296 1009 1286 975 0 (spComb 0 case8MRow_975 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_976 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 976 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_976_bind : case8MRow_976 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 976 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_976_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 976 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_976_ok : checkLimbsB 32 4294967296 1009 1286 976 0 (spComb 0 case8MRow_976 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_977 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 977 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_977_bind : case8MRow_977 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 977 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_977_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 977 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_977_ok : checkLimbsB 32 4294967296 1009 1286 977 0 (spComb 0 case8MRow_977 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_978 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 978 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_978_bind : case8MRow_978 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 978 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_978_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 978 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_978_ok : checkLimbsB 32 4294967296 1009 1286 978 0 (spComb 0 case8MRow_978 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_979 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 979 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_979_bind : case8MRow_979 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 979 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_979_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 979 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_979_ok : checkLimbsB 32 4294967296 1009 1286 979 0 (spComb 0 case8MRow_979 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_980 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 980 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_980_bind : case8MRow_980 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 980 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_980_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 980 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_980_ok : checkLimbsB 32 4294967296 1009 1286 980 0 (spComb 0 case8MRow_980 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_981 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 981 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_981_bind : case8MRow_981 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 981 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_981_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 981 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_981_ok : checkLimbsB 32 4294967296 1009 1286 981 0 (spComb 0 case8MRow_981 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_982 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 982 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_982_bind : case8MRow_982 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 982 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_982_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 982 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_982_ok : checkLimbsB 32 4294967296 1009 1286 982 0 (spComb 0 case8MRow_982 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_983 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 983 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_983_bind : case8MRow_983 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 983 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_983_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 983 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_983_ok : checkLimbsB 32 4294967296 1009 1286 983 0 (spComb 0 case8MRow_983 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_984 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 984 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_984_bind : case8MRow_984 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 984 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_984_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 984 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_984_ok : checkLimbsB 32 4294967296 1009 1286 984 0 (spComb 0 case8MRow_984 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_985 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 985 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_985_bind : case8MRow_985 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 985 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_985_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 985 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_985_ok : checkLimbsB 32 4294967296 1009 1286 985 0 (spComb 0 case8MRow_985 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_986 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 986 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_986_bind : case8MRow_986 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 986 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_986_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 986 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_986_ok : checkLimbsB 32 4294967296 1009 1286 986 0 (spComb 0 case8MRow_986 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRows_20 : List (List ℕ) := [
  case8MRow_945, case8MRow_946, case8MRow_947, case8MRow_948, case8MRow_949, case8MRow_950, case8MRow_951, case8MRow_952,
  case8MRow_953, case8MRow_954, case8MRow_955, case8MRow_956, case8MRow_957, case8MRow_958, case8MRow_959, case8MRow_960,
  case8MRow_961, case8MRow_962, case8MRow_963, case8MRow_964, case8MRow_965, case8MRow_966, case8MRow_967, case8MRow_968,
  case8MRow_969, case8MRow_970, case8MRow_971, case8MRow_972, case8MRow_973, case8MRow_974, case8MRow_975, case8MRow_976,
  case8MRow_977, case8MRow_978, case8MRow_979, case8MRow_980, case8MRow_981, case8MRow_982, case8MRow_983, case8MRow_984,
  case8MRow_985, case8MRow_986
]
theorem case8MRows_20_len : case8MRows_20.length = 42 := by simp only [case8MRows_20, List.length_cons, List.length_nil]

theorem case8NBound_c20 (i : ℕ) (h1 : 945 ≤ i) (h2 : i < 987) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 966
    (Packed53.rangeSplit 955
      (Packed53.rangeSplit 950
        (Packed53.rangeSplit 947
          (Packed53.rangeSplit 946
            (Packed53.rangeOne case8NBound_945_ok)
            (Packed53.rangeOne case8NBound_946_ok))
          (Packed53.rangeSplit 948
            (Packed53.rangeOne case8NBound_947_ok)
            (Packed53.rangeSplit 949
              (Packed53.rangeOne case8NBound_948_ok)
              (Packed53.rangeOne case8NBound_949_ok))))
        (Packed53.rangeSplit 952
          (Packed53.rangeSplit 951
            (Packed53.rangeOne case8NBound_950_ok)
            (Packed53.rangeOne case8NBound_951_ok))
          (Packed53.rangeSplit 953
            (Packed53.rangeOne case8NBound_952_ok)
            (Packed53.rangeSplit 954
              (Packed53.rangeOne case8NBound_953_ok)
              (Packed53.rangeOne case8NBound_954_ok)))))
      (Packed53.rangeSplit 960
        (Packed53.rangeSplit 957
          (Packed53.rangeSplit 956
            (Packed53.rangeOne case8NBound_955_ok)
            (Packed53.rangeOne case8NBound_956_ok))
          (Packed53.rangeSplit 958
            (Packed53.rangeOne case8NBound_957_ok)
            (Packed53.rangeSplit 959
              (Packed53.rangeOne case8NBound_958_ok)
              (Packed53.rangeOne case8NBound_959_ok))))
        (Packed53.rangeSplit 963
          (Packed53.rangeSplit 961
            (Packed53.rangeOne case8NBound_960_ok)
            (Packed53.rangeSplit 962
              (Packed53.rangeOne case8NBound_961_ok)
              (Packed53.rangeOne case8NBound_962_ok)))
          (Packed53.rangeSplit 964
            (Packed53.rangeOne case8NBound_963_ok)
            (Packed53.rangeSplit 965
              (Packed53.rangeOne case8NBound_964_ok)
              (Packed53.rangeOne case8NBound_965_ok))))))
    (Packed53.rangeSplit 976
      (Packed53.rangeSplit 971
        (Packed53.rangeSplit 968
          (Packed53.rangeSplit 967
            (Packed53.rangeOne case8NBound_966_ok)
            (Packed53.rangeOne case8NBound_967_ok))
          (Packed53.rangeSplit 969
            (Packed53.rangeOne case8NBound_968_ok)
            (Packed53.rangeSplit 970
              (Packed53.rangeOne case8NBound_969_ok)
              (Packed53.rangeOne case8NBound_970_ok))))
        (Packed53.rangeSplit 973
          (Packed53.rangeSplit 972
            (Packed53.rangeOne case8NBound_971_ok)
            (Packed53.rangeOne case8NBound_972_ok))
          (Packed53.rangeSplit 974
            (Packed53.rangeOne case8NBound_973_ok)
            (Packed53.rangeSplit 975
              (Packed53.rangeOne case8NBound_974_ok)
              (Packed53.rangeOne case8NBound_975_ok)))))
      (Packed53.rangeSplit 981
        (Packed53.rangeSplit 978
          (Packed53.rangeSplit 977
            (Packed53.rangeOne case8NBound_976_ok)
            (Packed53.rangeOne case8NBound_977_ok))
          (Packed53.rangeSplit 979
            (Packed53.rangeOne case8NBound_978_ok)
            (Packed53.rangeSplit 980
              (Packed53.rangeOne case8NBound_979_ok)
              (Packed53.rangeOne case8NBound_980_ok))))
        (Packed53.rangeSplit 984
          (Packed53.rangeSplit 982
            (Packed53.rangeOne case8NBound_981_ok)
            (Packed53.rangeSplit 983
              (Packed53.rangeOne case8NBound_982_ok)
              (Packed53.rangeOne case8NBound_983_ok)))
          (Packed53.rangeSplit 985
            (Packed53.rangeOne case8NBound_984_ok)
            (Packed53.rangeSplit 986
              (Packed53.rangeOne case8NBound_985_ok)
              (Packed53.rangeOne case8NBound_986_ok)))))))

theorem case8MRow_bind_c20 (i : ℕ) (h1 : 945 ≤ i) (h2 : i < 987) :
    case8MRows_20.getD (i - 945) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 966
    (Packed53.rangeSplit 955
      (Packed53.rangeSplit 950
        (Packed53.rangeSplit 947
          (Packed53.rangeSplit 946
            (Packed53.rangeOne case8MRow_945_bind)
            (Packed53.rangeOne case8MRow_946_bind))
          (Packed53.rangeSplit 948
            (Packed53.rangeOne case8MRow_947_bind)
            (Packed53.rangeSplit 949
              (Packed53.rangeOne case8MRow_948_bind)
              (Packed53.rangeOne case8MRow_949_bind))))
        (Packed53.rangeSplit 952
          (Packed53.rangeSplit 951
            (Packed53.rangeOne case8MRow_950_bind)
            (Packed53.rangeOne case8MRow_951_bind))
          (Packed53.rangeSplit 953
            (Packed53.rangeOne case8MRow_952_bind)
            (Packed53.rangeSplit 954
              (Packed53.rangeOne case8MRow_953_bind)
              (Packed53.rangeOne case8MRow_954_bind)))))
      (Packed53.rangeSplit 960
        (Packed53.rangeSplit 957
          (Packed53.rangeSplit 956
            (Packed53.rangeOne case8MRow_955_bind)
            (Packed53.rangeOne case8MRow_956_bind))
          (Packed53.rangeSplit 958
            (Packed53.rangeOne case8MRow_957_bind)
            (Packed53.rangeSplit 959
              (Packed53.rangeOne case8MRow_958_bind)
              (Packed53.rangeOne case8MRow_959_bind))))
        (Packed53.rangeSplit 963
          (Packed53.rangeSplit 961
            (Packed53.rangeOne case8MRow_960_bind)
            (Packed53.rangeSplit 962
              (Packed53.rangeOne case8MRow_961_bind)
              (Packed53.rangeOne case8MRow_962_bind)))
          (Packed53.rangeSplit 964
            (Packed53.rangeOne case8MRow_963_bind)
            (Packed53.rangeSplit 965
              (Packed53.rangeOne case8MRow_964_bind)
              (Packed53.rangeOne case8MRow_965_bind))))))
    (Packed53.rangeSplit 976
      (Packed53.rangeSplit 971
        (Packed53.rangeSplit 968
          (Packed53.rangeSplit 967
            (Packed53.rangeOne case8MRow_966_bind)
            (Packed53.rangeOne case8MRow_967_bind))
          (Packed53.rangeSplit 969
            (Packed53.rangeOne case8MRow_968_bind)
            (Packed53.rangeSplit 970
              (Packed53.rangeOne case8MRow_969_bind)
              (Packed53.rangeOne case8MRow_970_bind))))
        (Packed53.rangeSplit 973
          (Packed53.rangeSplit 972
            (Packed53.rangeOne case8MRow_971_bind)
            (Packed53.rangeOne case8MRow_972_bind))
          (Packed53.rangeSplit 974
            (Packed53.rangeOne case8MRow_973_bind)
            (Packed53.rangeSplit 975
              (Packed53.rangeOne case8MRow_974_bind)
              (Packed53.rangeOne case8MRow_975_bind)))))
      (Packed53.rangeSplit 981
        (Packed53.rangeSplit 978
          (Packed53.rangeSplit 977
            (Packed53.rangeOne case8MRow_976_bind)
            (Packed53.rangeOne case8MRow_977_bind))
          (Packed53.rangeSplit 979
            (Packed53.rangeOne case8MRow_978_bind)
            (Packed53.rangeSplit 980
              (Packed53.rangeOne case8MRow_979_bind)
              (Packed53.rangeOne case8MRow_980_bind))))
        (Packed53.rangeSplit 984
          (Packed53.rangeSplit 982
            (Packed53.rangeOne case8MRow_981_bind)
            (Packed53.rangeSplit 983
              (Packed53.rangeOne case8MRow_982_bind)
              (Packed53.rangeOne case8MRow_983_bind)))
          (Packed53.rangeSplit 985
            (Packed53.rangeOne case8MRow_984_bind)
            (Packed53.rangeSplit 986
              (Packed53.rangeOne case8MRow_985_bind)
              (Packed53.rangeOne case8MRow_986_bind)))))))

theorem case8Row_ok_c20 (i : ℕ) (h1 : 945 ≤ i) (h2 : i < 987) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MRows_20.getD (i - 945) []) case8NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 966
    (Packed53.rangeSplit 955
      (Packed53.rangeSplit 950
        (Packed53.rangeSplit 947
          (Packed53.rangeSplit 946
            (Packed53.rangeOne case8Row_945_ok)
            (Packed53.rangeOne case8Row_946_ok))
          (Packed53.rangeSplit 948
            (Packed53.rangeOne case8Row_947_ok)
            (Packed53.rangeSplit 949
              (Packed53.rangeOne case8Row_948_ok)
              (Packed53.rangeOne case8Row_949_ok))))
        (Packed53.rangeSplit 952
          (Packed53.rangeSplit 951
            (Packed53.rangeOne case8Row_950_ok)
            (Packed53.rangeOne case8Row_951_ok))
          (Packed53.rangeSplit 953
            (Packed53.rangeOne case8Row_952_ok)
            (Packed53.rangeSplit 954
              (Packed53.rangeOne case8Row_953_ok)
              (Packed53.rangeOne case8Row_954_ok)))))
      (Packed53.rangeSplit 960
        (Packed53.rangeSplit 957
          (Packed53.rangeSplit 956
            (Packed53.rangeOne case8Row_955_ok)
            (Packed53.rangeOne case8Row_956_ok))
          (Packed53.rangeSplit 958
            (Packed53.rangeOne case8Row_957_ok)
            (Packed53.rangeSplit 959
              (Packed53.rangeOne case8Row_958_ok)
              (Packed53.rangeOne case8Row_959_ok))))
        (Packed53.rangeSplit 963
          (Packed53.rangeSplit 961
            (Packed53.rangeOne case8Row_960_ok)
            (Packed53.rangeSplit 962
              (Packed53.rangeOne case8Row_961_ok)
              (Packed53.rangeOne case8Row_962_ok)))
          (Packed53.rangeSplit 964
            (Packed53.rangeOne case8Row_963_ok)
            (Packed53.rangeSplit 965
              (Packed53.rangeOne case8Row_964_ok)
              (Packed53.rangeOne case8Row_965_ok))))))
    (Packed53.rangeSplit 976
      (Packed53.rangeSplit 971
        (Packed53.rangeSplit 968
          (Packed53.rangeSplit 967
            (Packed53.rangeOne case8Row_966_ok)
            (Packed53.rangeOne case8Row_967_ok))
          (Packed53.rangeSplit 969
            (Packed53.rangeOne case8Row_968_ok)
            (Packed53.rangeSplit 970
              (Packed53.rangeOne case8Row_969_ok)
              (Packed53.rangeOne case8Row_970_ok))))
        (Packed53.rangeSplit 973
          (Packed53.rangeSplit 972
            (Packed53.rangeOne case8Row_971_ok)
            (Packed53.rangeOne case8Row_972_ok))
          (Packed53.rangeSplit 974
            (Packed53.rangeOne case8Row_973_ok)
            (Packed53.rangeSplit 975
              (Packed53.rangeOne case8Row_974_ok)
              (Packed53.rangeOne case8Row_975_ok)))))
      (Packed53.rangeSplit 981
        (Packed53.rangeSplit 978
          (Packed53.rangeSplit 977
            (Packed53.rangeOne case8Row_976_ok)
            (Packed53.rangeOne case8Row_977_ok))
          (Packed53.rangeSplit 979
            (Packed53.rangeOne case8Row_978_ok)
            (Packed53.rangeSplit 980
              (Packed53.rangeOne case8Row_979_ok)
              (Packed53.rangeOne case8Row_980_ok))))
        (Packed53.rangeSplit 984
          (Packed53.rangeSplit 982
            (Packed53.rangeOne case8Row_981_ok)
            (Packed53.rangeSplit 983
              (Packed53.rangeOne case8Row_982_ok)
              (Packed53.rangeOne case8Row_983_ok)))
          (Packed53.rangeSplit 985
            (Packed53.rangeOne case8Row_984_ok)
            (Packed53.rangeSplit 986
              (Packed53.rangeOne case8Row_985_ok)
              (Packed53.rangeOne case8Row_986_ok)))))))

end Conjectures.Erdos.P931
