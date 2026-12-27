module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_947 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 947 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_947_bind : case4MRow_947 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 947 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_947_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 947 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_947_ok : checkLimbsB 32 4294967296 1009 1664 947 0 (spComb 0 case4MRow_947 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_948 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 948 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_948_bind : case4MRow_948 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 948 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_948_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 948 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_948_ok : checkLimbsB 32 4294967296 1009 1664 948 0 (spComb 0 case4MRow_948 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_949 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 949 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_949_bind : case4MRow_949 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 949 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_949_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 949 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_949_ok : checkLimbsB 32 4294967296 1009 1664 949 0 (spComb 0 case4MRow_949 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_950 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 950 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_950_bind : case4MRow_950 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 950 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_950_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 950 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_950_ok : checkLimbsB 32 4294967296 1009 1664 950 0 (spComb 0 case4MRow_950 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_951 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 951 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_951_bind : case4MRow_951 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 951 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_951_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 951 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_951_ok : checkLimbsB 32 4294967296 1009 1664 951 0 (spComb 0 case4MRow_951 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_952 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 952 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_952_bind : case4MRow_952 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 952 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_952_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 952 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_952_ok : checkLimbsB 32 4294967296 1009 1664 952 0 (spComb 0 case4MRow_952 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_953 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 953 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_953_bind : case4MRow_953 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 953 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_953_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 953 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_953_ok : checkLimbsB 32 4294967296 1009 1664 953 0 (spComb 0 case4MRow_953 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_954 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 954 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_954_bind : case4MRow_954 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 954 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_954_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 954 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_954_ok : checkLimbsB 32 4294967296 1009 1664 954 0 (spComb 0 case4MRow_954 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_955 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 955 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_955_bind : case4MRow_955 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 955 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_955_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 955 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_955_ok : checkLimbsB 32 4294967296 1009 1664 955 0 (spComb 0 case4MRow_955 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_956 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 956 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_956_bind : case4MRow_956 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 956 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_956_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 956 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_956_ok : checkLimbsB 32 4294967296 1009 1664 956 0 (spComb 0 case4MRow_956 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_957 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 957 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_957_bind : case4MRow_957 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 957 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_957_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 957 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_957_ok : checkLimbsB 32 4294967296 1009 1664 957 0 (spComb 0 case4MRow_957 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_958 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 958 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_958_bind : case4MRow_958 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 958 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_958_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 958 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_958_ok : checkLimbsB 32 4294967296 1009 1664 958 0 (spComb 0 case4MRow_958 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_959 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 959 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_959_bind : case4MRow_959 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 959 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_959_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 959 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_959_ok : checkLimbsB 32 4294967296 1009 1664 959 0 (spComb 0 case4MRow_959 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_960 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 960 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_960_bind : case4MRow_960 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 960 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_960_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 960 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_960_ok : checkLimbsB 32 4294967296 1009 1664 960 0 (spComb 0 case4MRow_960 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_961 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 961 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_961_bind : case4MRow_961 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 961 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_961_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 961 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_961_ok : checkLimbsB 32 4294967296 1009 1664 961 0 (spComb 0 case4MRow_961 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_962 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 962 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_962_bind : case4MRow_962 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 962 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_962_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 962 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_962_ok : checkLimbsB 32 4294967296 1009 1664 962 0 (spComb 0 case4MRow_962 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_963 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 963 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_963_bind : case4MRow_963 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 963 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_963_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 963 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_963_ok : checkLimbsB 32 4294967296 1009 1664 963 0 (spComb 0 case4MRow_963 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_964 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 964 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_964_bind : case4MRow_964 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 964 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_964_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 964 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_964_ok : checkLimbsB 32 4294967296 1009 1664 964 0 (spComb 0 case4MRow_964 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_965 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 965 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_965_bind : case4MRow_965 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 965 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_965_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 965 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_965_ok : checkLimbsB 32 4294967296 1009 1664 965 0 (spComb 0 case4MRow_965 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_966 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 966 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_966_bind : case4MRow_966 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 966 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_966_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 966 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_966_ok : checkLimbsB 32 4294967296 1009 1664 966 0 (spComb 0 case4MRow_966 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_967 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 967 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_967_bind : case4MRow_967 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 967 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_967_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 967 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_967_ok : checkLimbsB 32 4294967296 1009 1664 967 0 (spComb 0 case4MRow_967 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_968 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 968 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_968_bind : case4MRow_968 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 968 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_968_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 968 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_968_ok : checkLimbsB 32 4294967296 1009 1664 968 0 (spComb 0 case4MRow_968 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_969 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 969 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_969_bind : case4MRow_969 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 969 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_969_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 969 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_969_ok : checkLimbsB 32 4294967296 1009 1664 969 0 (spComb 0 case4MRow_969 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_970 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 970 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_970_bind : case4MRow_970 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 970 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_970_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 970 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_970_ok : checkLimbsB 32 4294967296 1009 1664 970 0 (spComb 0 case4MRow_970 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_971 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 971 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_971_bind : case4MRow_971 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 971 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_971_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 971 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_971_ok : checkLimbsB 32 4294967296 1009 1664 971 0 (spComb 0 case4MRow_971 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_972 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 972 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_972_bind : case4MRow_972 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 972 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_972_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 972 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_972_ok : checkLimbsB 32 4294967296 1009 1664 972 0 (spComb 0 case4MRow_972 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_973 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 973 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_973_bind : case4MRow_973 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 973 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_973_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 973 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_973_ok : checkLimbsB 32 4294967296 1009 1664 973 0 (spComb 0 case4MRow_973 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_974 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 974 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_974_bind : case4MRow_974 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 974 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_974_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 974 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_974_ok : checkLimbsB 32 4294967296 1009 1664 974 0 (spComb 0 case4MRow_974 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_975 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 975 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_975_bind : case4MRow_975 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 975 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_975_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 975 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_975_ok : checkLimbsB 32 4294967296 1009 1664 975 0 (spComb 0 case4MRow_975 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_976 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 976 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_976_bind : case4MRow_976 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 976 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_976_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 976 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_976_ok : checkLimbsB 32 4294967296 1009 1664 976 0 (spComb 0 case4MRow_976 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_977 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 977 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_977_bind : case4MRow_977 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 977 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_977_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 977 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_977_ok : checkLimbsB 32 4294967296 1009 1664 977 0 (spComb 0 case4MRow_977 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_26 : List (List ℕ) := [
  case4MRow_947, case4MRow_948, case4MRow_949, case4MRow_950, case4MRow_951, case4MRow_952, case4MRow_953, case4MRow_954,
  case4MRow_955, case4MRow_956, case4MRow_957, case4MRow_958, case4MRow_959, case4MRow_960, case4MRow_961, case4MRow_962,
  case4MRow_963, case4MRow_964, case4MRow_965, case4MRow_966, case4MRow_967, case4MRow_968, case4MRow_969, case4MRow_970,
  case4MRow_971, case4MRow_972, case4MRow_973, case4MRow_974, case4MRow_975, case4MRow_976, case4MRow_977
]
theorem case4MRows_26_len : case4MRows_26.length = 31 := by simp only [case4MRows_26, List.length_cons, List.length_nil]

theorem case4NBound_c26 (i : ℕ) (h1 : 947 ≤ i) (h2 : i < 978) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 962
    (Packed53.rangeSplit 954
      (Packed53.rangeSplit 950
        (Packed53.rangeSplit 948
          (Packed53.rangeOne case4NBound_947_ok)
          (Packed53.rangeSplit 949
            (Packed53.rangeOne case4NBound_948_ok)
            (Packed53.rangeOne case4NBound_949_ok)))
        (Packed53.rangeSplit 952
          (Packed53.rangeSplit 951
            (Packed53.rangeOne case4NBound_950_ok)
            (Packed53.rangeOne case4NBound_951_ok))
          (Packed53.rangeSplit 953
            (Packed53.rangeOne case4NBound_952_ok)
            (Packed53.rangeOne case4NBound_953_ok))))
      (Packed53.rangeSplit 958
        (Packed53.rangeSplit 956
          (Packed53.rangeSplit 955
            (Packed53.rangeOne case4NBound_954_ok)
            (Packed53.rangeOne case4NBound_955_ok))
          (Packed53.rangeSplit 957
            (Packed53.rangeOne case4NBound_956_ok)
            (Packed53.rangeOne case4NBound_957_ok)))
        (Packed53.rangeSplit 960
          (Packed53.rangeSplit 959
            (Packed53.rangeOne case4NBound_958_ok)
            (Packed53.rangeOne case4NBound_959_ok))
          (Packed53.rangeSplit 961
            (Packed53.rangeOne case4NBound_960_ok)
            (Packed53.rangeOne case4NBound_961_ok)))))
    (Packed53.rangeSplit 970
      (Packed53.rangeSplit 966
        (Packed53.rangeSplit 964
          (Packed53.rangeSplit 963
            (Packed53.rangeOne case4NBound_962_ok)
            (Packed53.rangeOne case4NBound_963_ok))
          (Packed53.rangeSplit 965
            (Packed53.rangeOne case4NBound_964_ok)
            (Packed53.rangeOne case4NBound_965_ok)))
        (Packed53.rangeSplit 968
          (Packed53.rangeSplit 967
            (Packed53.rangeOne case4NBound_966_ok)
            (Packed53.rangeOne case4NBound_967_ok))
          (Packed53.rangeSplit 969
            (Packed53.rangeOne case4NBound_968_ok)
            (Packed53.rangeOne case4NBound_969_ok))))
      (Packed53.rangeSplit 974
        (Packed53.rangeSplit 972
          (Packed53.rangeSplit 971
            (Packed53.rangeOne case4NBound_970_ok)
            (Packed53.rangeOne case4NBound_971_ok))
          (Packed53.rangeSplit 973
            (Packed53.rangeOne case4NBound_972_ok)
            (Packed53.rangeOne case4NBound_973_ok)))
        (Packed53.rangeSplit 976
          (Packed53.rangeSplit 975
            (Packed53.rangeOne case4NBound_974_ok)
            (Packed53.rangeOne case4NBound_975_ok))
          (Packed53.rangeSplit 977
            (Packed53.rangeOne case4NBound_976_ok)
            (Packed53.rangeOne case4NBound_977_ok))))))

theorem case4MRow_bind_c26 (i : ℕ) (h1 : 947 ≤ i) (h2 : i < 978) :
    case4MRows_26.getD (i - 947) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 962
    (Packed53.rangeSplit 954
      (Packed53.rangeSplit 950
        (Packed53.rangeSplit 948
          (Packed53.rangeOne case4MRow_947_bind)
          (Packed53.rangeSplit 949
            (Packed53.rangeOne case4MRow_948_bind)
            (Packed53.rangeOne case4MRow_949_bind)))
        (Packed53.rangeSplit 952
          (Packed53.rangeSplit 951
            (Packed53.rangeOne case4MRow_950_bind)
            (Packed53.rangeOne case4MRow_951_bind))
          (Packed53.rangeSplit 953
            (Packed53.rangeOne case4MRow_952_bind)
            (Packed53.rangeOne case4MRow_953_bind))))
      (Packed53.rangeSplit 958
        (Packed53.rangeSplit 956
          (Packed53.rangeSplit 955
            (Packed53.rangeOne case4MRow_954_bind)
            (Packed53.rangeOne case4MRow_955_bind))
          (Packed53.rangeSplit 957
            (Packed53.rangeOne case4MRow_956_bind)
            (Packed53.rangeOne case4MRow_957_bind)))
        (Packed53.rangeSplit 960
          (Packed53.rangeSplit 959
            (Packed53.rangeOne case4MRow_958_bind)
            (Packed53.rangeOne case4MRow_959_bind))
          (Packed53.rangeSplit 961
            (Packed53.rangeOne case4MRow_960_bind)
            (Packed53.rangeOne case4MRow_961_bind)))))
    (Packed53.rangeSplit 970
      (Packed53.rangeSplit 966
        (Packed53.rangeSplit 964
          (Packed53.rangeSplit 963
            (Packed53.rangeOne case4MRow_962_bind)
            (Packed53.rangeOne case4MRow_963_bind))
          (Packed53.rangeSplit 965
            (Packed53.rangeOne case4MRow_964_bind)
            (Packed53.rangeOne case4MRow_965_bind)))
        (Packed53.rangeSplit 968
          (Packed53.rangeSplit 967
            (Packed53.rangeOne case4MRow_966_bind)
            (Packed53.rangeOne case4MRow_967_bind))
          (Packed53.rangeSplit 969
            (Packed53.rangeOne case4MRow_968_bind)
            (Packed53.rangeOne case4MRow_969_bind))))
      (Packed53.rangeSplit 974
        (Packed53.rangeSplit 972
          (Packed53.rangeSplit 971
            (Packed53.rangeOne case4MRow_970_bind)
            (Packed53.rangeOne case4MRow_971_bind))
          (Packed53.rangeSplit 973
            (Packed53.rangeOne case4MRow_972_bind)
            (Packed53.rangeOne case4MRow_973_bind)))
        (Packed53.rangeSplit 976
          (Packed53.rangeSplit 975
            (Packed53.rangeOne case4MRow_974_bind)
            (Packed53.rangeOne case4MRow_975_bind))
          (Packed53.rangeSplit 977
            (Packed53.rangeOne case4MRow_976_bind)
            (Packed53.rangeOne case4MRow_977_bind))))))

theorem case4Row_ok_c26 (i : ℕ) (h1 : 947 ≤ i) (h2 : i < 978) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_26.getD (i - 947) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 962
    (Packed53.rangeSplit 954
      (Packed53.rangeSplit 950
        (Packed53.rangeSplit 948
          (Packed53.rangeOne case4Row_947_ok)
          (Packed53.rangeSplit 949
            (Packed53.rangeOne case4Row_948_ok)
            (Packed53.rangeOne case4Row_949_ok)))
        (Packed53.rangeSplit 952
          (Packed53.rangeSplit 951
            (Packed53.rangeOne case4Row_950_ok)
            (Packed53.rangeOne case4Row_951_ok))
          (Packed53.rangeSplit 953
            (Packed53.rangeOne case4Row_952_ok)
            (Packed53.rangeOne case4Row_953_ok))))
      (Packed53.rangeSplit 958
        (Packed53.rangeSplit 956
          (Packed53.rangeSplit 955
            (Packed53.rangeOne case4Row_954_ok)
            (Packed53.rangeOne case4Row_955_ok))
          (Packed53.rangeSplit 957
            (Packed53.rangeOne case4Row_956_ok)
            (Packed53.rangeOne case4Row_957_ok)))
        (Packed53.rangeSplit 960
          (Packed53.rangeSplit 959
            (Packed53.rangeOne case4Row_958_ok)
            (Packed53.rangeOne case4Row_959_ok))
          (Packed53.rangeSplit 961
            (Packed53.rangeOne case4Row_960_ok)
            (Packed53.rangeOne case4Row_961_ok)))))
    (Packed53.rangeSplit 970
      (Packed53.rangeSplit 966
        (Packed53.rangeSplit 964
          (Packed53.rangeSplit 963
            (Packed53.rangeOne case4Row_962_ok)
            (Packed53.rangeOne case4Row_963_ok))
          (Packed53.rangeSplit 965
            (Packed53.rangeOne case4Row_964_ok)
            (Packed53.rangeOne case4Row_965_ok)))
        (Packed53.rangeSplit 968
          (Packed53.rangeSplit 967
            (Packed53.rangeOne case4Row_966_ok)
            (Packed53.rangeOne case4Row_967_ok))
          (Packed53.rangeSplit 969
            (Packed53.rangeOne case4Row_968_ok)
            (Packed53.rangeOne case4Row_969_ok))))
      (Packed53.rangeSplit 974
        (Packed53.rangeSplit 972
          (Packed53.rangeSplit 971
            (Packed53.rangeOne case4Row_970_ok)
            (Packed53.rangeOne case4Row_971_ok))
          (Packed53.rangeSplit 973
            (Packed53.rangeOne case4Row_972_ok)
            (Packed53.rangeOne case4Row_973_ok)))
        (Packed53.rangeSplit 976
          (Packed53.rangeSplit 975
            (Packed53.rangeOne case4Row_974_ok)
            (Packed53.rangeOne case4Row_975_ok))
          (Packed53.rangeSplit 977
            (Packed53.rangeOne case4Row_976_ok)
            (Packed53.rangeOne case4Row_977_ok))))))

end Conjectures.Erdos.P931
