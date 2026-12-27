module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_954 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 954 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_954_bind : case5MRow_954 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 954 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_954_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 954 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_954_ok : checkLimbsB 32 4294967296 1009 1397 954 0 (spComb 0 case5MRow_954 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_955 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 955 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_955_bind : case5MRow_955 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 955 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_955_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 955 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_955_ok : checkLimbsB 32 4294967296 1009 1397 955 0 (spComb 0 case5MRow_955 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_956 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 956 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_956_bind : case5MRow_956 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 956 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_956_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 956 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_956_ok : checkLimbsB 32 4294967296 1009 1397 956 0 (spComb 0 case5MRow_956 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_957 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 957 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_957_bind : case5MRow_957 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 957 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_957_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 957 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_957_ok : checkLimbsB 32 4294967296 1009 1397 957 0 (spComb 0 case5MRow_957 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_958 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 958 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_958_bind : case5MRow_958 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 958 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_958_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 958 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_958_ok : checkLimbsB 32 4294967296 1009 1397 958 0 (spComb 0 case5MRow_958 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_959 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 959 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_959_bind : case5MRow_959 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 959 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_959_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 959 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_959_ok : checkLimbsB 32 4294967296 1009 1397 959 0 (spComb 0 case5MRow_959 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_960 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 960 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_960_bind : case5MRow_960 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 960 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_960_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 960 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_960_ok : checkLimbsB 32 4294967296 1009 1397 960 0 (spComb 0 case5MRow_960 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_961 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 961 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_961_bind : case5MRow_961 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 961 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_961_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 961 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_961_ok : checkLimbsB 32 4294967296 1009 1397 961 0 (spComb 0 case5MRow_961 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_962 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 962 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_962_bind : case5MRow_962 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 962 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_962_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 962 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_962_ok : checkLimbsB 32 4294967296 1009 1397 962 0 (spComb 0 case5MRow_962 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_963 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 963 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_963_bind : case5MRow_963 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 963 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_963_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 963 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_963_ok : checkLimbsB 32 4294967296 1009 1397 963 0 (spComb 0 case5MRow_963 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_964 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 964 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_964_bind : case5MRow_964 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 964 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_964_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 964 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_964_ok : checkLimbsB 32 4294967296 1009 1397 964 0 (spComb 0 case5MRow_964 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_965 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 965 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_965_bind : case5MRow_965 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 965 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_965_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 965 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_965_ok : checkLimbsB 32 4294967296 1009 1397 965 0 (spComb 0 case5MRow_965 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_966 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 966 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_966_bind : case5MRow_966 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 966 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_966_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 966 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_966_ok : checkLimbsB 32 4294967296 1009 1397 966 0 (spComb 0 case5MRow_966 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_967 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 967 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_967_bind : case5MRow_967 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 967 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_967_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 967 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_967_ok : checkLimbsB 32 4294967296 1009 1397 967 0 (spComb 0 case5MRow_967 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_968 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 968 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_968_bind : case5MRow_968 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 968 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_968_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 968 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_968_ok : checkLimbsB 32 4294967296 1009 1397 968 0 (spComb 0 case5MRow_968 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_969 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 969 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_969_bind : case5MRow_969 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 969 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_969_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 969 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_969_ok : checkLimbsB 32 4294967296 1009 1397 969 0 (spComb 0 case5MRow_969 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_970 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 970 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_970_bind : case5MRow_970 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 970 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_970_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 970 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_970_ok : checkLimbsB 32 4294967296 1009 1397 970 0 (spComb 0 case5MRow_970 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_971 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 971 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_971_bind : case5MRow_971 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 971 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_971_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 971 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_971_ok : checkLimbsB 32 4294967296 1009 1397 971 0 (spComb 0 case5MRow_971 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_972 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 972 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_972_bind : case5MRow_972 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 972 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_972_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 972 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_972_ok : checkLimbsB 32 4294967296 1009 1397 972 0 (spComb 0 case5MRow_972 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_973 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 973 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_973_bind : case5MRow_973 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 973 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_973_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 973 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_973_ok : checkLimbsB 32 4294967296 1009 1397 973 0 (spComb 0 case5MRow_973 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_974 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 974 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_974_bind : case5MRow_974 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 974 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_974_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 974 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_974_ok : checkLimbsB 32 4294967296 1009 1397 974 0 (spComb 0 case5MRow_974 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_975 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 975 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_975_bind : case5MRow_975 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 975 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_975_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 975 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_975_ok : checkLimbsB 32 4294967296 1009 1397 975 0 (spComb 0 case5MRow_975 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_976 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 976 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_976_bind : case5MRow_976 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 976 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_976_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 976 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_976_ok : checkLimbsB 32 4294967296 1009 1397 976 0 (spComb 0 case5MRow_976 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_977 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 977 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_977_bind : case5MRow_977 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 977 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_977_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 977 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_977_ok : checkLimbsB 32 4294967296 1009 1397 977 0 (spComb 0 case5MRow_977 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_978 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 978 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_978_bind : case5MRow_978 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 978 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_978_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 978 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_978_ok : checkLimbsB 32 4294967296 1009 1397 978 0 (spComb 0 case5MRow_978 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_979 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 979 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_979_bind : case5MRow_979 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 979 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_979_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 979 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_979_ok : checkLimbsB 32 4294967296 1009 1397 979 0 (spComb 0 case5MRow_979 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_980 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 980 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_980_bind : case5MRow_980 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 980 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_980_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 980 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_980_ok : checkLimbsB 32 4294967296 1009 1397 980 0 (spComb 0 case5MRow_980 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_981 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 981 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_981_bind : case5MRow_981 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 981 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_981_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 981 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_981_ok : checkLimbsB 32 4294967296 1009 1397 981 0 (spComb 0 case5MRow_981 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_982 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 982 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_982_bind : case5MRow_982 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 982 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_982_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 982 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_982_ok : checkLimbsB 32 4294967296 1009 1397 982 0 (spComb 0 case5MRow_982 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_983 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 983 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_983_bind : case5MRow_983 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 983 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_983_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 983 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_983_ok : checkLimbsB 32 4294967296 1009 1397 983 0 (spComb 0 case5MRow_983 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_984 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 984 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_984_bind : case5MRow_984 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 984 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_984_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 984 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_984_ok : checkLimbsB 32 4294967296 1009 1397 984 0 (spComb 0 case5MRow_984 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_985 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 985 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_985_bind : case5MRow_985 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 985 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_985_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 985 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_985_ok : checkLimbsB 32 4294967296 1009 1397 985 0 (spComb 0 case5MRow_985 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_986 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 986 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_986_bind : case5MRow_986 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 986 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_986_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 986 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_986_ok : checkLimbsB 32 4294967296 1009 1397 986 0 (spComb 0 case5MRow_986 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_987 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 987 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_987_bind : case5MRow_987 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 987 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_987_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 987 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_987_ok : checkLimbsB 32 4294967296 1009 1397 987 0 (spComb 0 case5MRow_987 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_988 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 988 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_988_bind : case5MRow_988 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 988 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_988_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 988 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_988_ok : checkLimbsB 32 4294967296 1009 1397 988 0 (spComb 0 case5MRow_988 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_989 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 989 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_989_bind : case5MRow_989 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 989 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_989_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 989 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_989_ok : checkLimbsB 32 4294967296 1009 1397 989 0 (spComb 0 case5MRow_989 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_990 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 990 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_990_bind : case5MRow_990 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 990 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_990_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 990 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_990_ok : checkLimbsB 32 4294967296 1009 1397 990 0 (spComb 0 case5MRow_990 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_991 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 991 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_991_bind : case5MRow_991 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 991 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_991_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 991 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_991_ok : checkLimbsB 32 4294967296 1009 1397 991 0 (spComb 0 case5MRow_991 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_992 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 992 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_992_bind : case5MRow_992 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 992 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_992_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 992 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_992_ok : checkLimbsB 32 4294967296 1009 1397 992 0 (spComb 0 case5MRow_992 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_993 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 993 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_993_bind : case5MRow_993 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 993 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_993_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 993 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_993_ok : checkLimbsB 32 4294967296 1009 1397 993 0 (spComb 0 case5MRow_993 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_994 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 994 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_994_bind : case5MRow_994 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 994 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_994_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 994 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_994_ok : checkLimbsB 32 4294967296 1009 1397 994 0 (spComb 0 case5MRow_994 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_995 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 995 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_995_bind : case5MRow_995 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 995 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_995_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 995 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_995_ok : checkLimbsB 32 4294967296 1009 1397 995 0 (spComb 0 case5MRow_995 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_996 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 996 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_996_bind : case5MRow_996 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 996 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_996_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 996 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_996_ok : checkLimbsB 32 4294967296 1009 1397 996 0 (spComb 0 case5MRow_996 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_997 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 997 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_997_bind : case5MRow_997 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 997 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_997_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 997 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_997_ok : checkLimbsB 32 4294967296 1009 1397 997 0 (spComb 0 case5MRow_997 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_998 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 998 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_998_bind : case5MRow_998 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 998 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_998_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 998 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_998_ok : checkLimbsB 32 4294967296 1009 1397 998 0 (spComb 0 case5MRow_998 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_999 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 999 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_999_bind : case5MRow_999 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 999 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_999_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 999 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_999_ok : checkLimbsB 32 4294967296 1009 1397 999 0 (spComb 0 case5MRow_999 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1000 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1000 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1000_bind : case5MRow_1000 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1000 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1000_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1000 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1000_ok : checkLimbsB 32 4294967296 1009 1397 1000 0 (spComb 0 case5MRow_1000 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1001 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1001 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1001_bind : case5MRow_1001 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1001 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1001_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1001 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1001_ok : checkLimbsB 32 4294967296 1009 1397 1001 0 (spComb 0 case5MRow_1001 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1002 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1002 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1002_bind : case5MRow_1002 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1002 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1002_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1002 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1002_ok : checkLimbsB 32 4294967296 1009 1397 1002 0 (spComb 0 case5MRow_1002 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1003 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1003 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1003_bind : case5MRow_1003 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1003 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1003_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1003 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1003_ok : checkLimbsB 32 4294967296 1009 1397 1003 0 (spComb 0 case5MRow_1003 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_21 : List (List ℕ) := [
  case5MRow_954, case5MRow_955, case5MRow_956, case5MRow_957, case5MRow_958, case5MRow_959, case5MRow_960, case5MRow_961,
  case5MRow_962, case5MRow_963, case5MRow_964, case5MRow_965, case5MRow_966, case5MRow_967, case5MRow_968, case5MRow_969,
  case5MRow_970, case5MRow_971, case5MRow_972, case5MRow_973, case5MRow_974, case5MRow_975, case5MRow_976, case5MRow_977,
  case5MRow_978, case5MRow_979, case5MRow_980, case5MRow_981, case5MRow_982, case5MRow_983, case5MRow_984, case5MRow_985,
  case5MRow_986, case5MRow_987, case5MRow_988, case5MRow_989, case5MRow_990, case5MRow_991, case5MRow_992, case5MRow_993,
  case5MRow_994, case5MRow_995, case5MRow_996, case5MRow_997, case5MRow_998, case5MRow_999, case5MRow_1000, case5MRow_1001,
  case5MRow_1002, case5MRow_1003
]
theorem case5MRows_21_len : case5MRows_21.length = 50 := by simp only [case5MRows_21, List.length_cons, List.length_nil]

theorem case5NBound_c21 (i : ℕ) (h1 : 954 ≤ i) (h2 : i < 1004) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 979
    (Packed53.rangeSplit 966
      (Packed53.rangeSplit 960
        (Packed53.rangeSplit 957
          (Packed53.rangeSplit 955
            (Packed53.rangeOne case5NBound_954_ok)
            (Packed53.rangeSplit 956
              (Packed53.rangeOne case5NBound_955_ok)
              (Packed53.rangeOne case5NBound_956_ok)))
          (Packed53.rangeSplit 958
            (Packed53.rangeOne case5NBound_957_ok)
            (Packed53.rangeSplit 959
              (Packed53.rangeOne case5NBound_958_ok)
              (Packed53.rangeOne case5NBound_959_ok))))
        (Packed53.rangeSplit 963
          (Packed53.rangeSplit 961
            (Packed53.rangeOne case5NBound_960_ok)
            (Packed53.rangeSplit 962
              (Packed53.rangeOne case5NBound_961_ok)
              (Packed53.rangeOne case5NBound_962_ok)))
          (Packed53.rangeSplit 964
            (Packed53.rangeOne case5NBound_963_ok)
            (Packed53.rangeSplit 965
              (Packed53.rangeOne case5NBound_964_ok)
              (Packed53.rangeOne case5NBound_965_ok)))))
      (Packed53.rangeSplit 972
        (Packed53.rangeSplit 969
          (Packed53.rangeSplit 967
            (Packed53.rangeOne case5NBound_966_ok)
            (Packed53.rangeSplit 968
              (Packed53.rangeOne case5NBound_967_ok)
              (Packed53.rangeOne case5NBound_968_ok)))
          (Packed53.rangeSplit 970
            (Packed53.rangeOne case5NBound_969_ok)
            (Packed53.rangeSplit 971
              (Packed53.rangeOne case5NBound_970_ok)
              (Packed53.rangeOne case5NBound_971_ok))))
        (Packed53.rangeSplit 975
          (Packed53.rangeSplit 973
            (Packed53.rangeOne case5NBound_972_ok)
            (Packed53.rangeSplit 974
              (Packed53.rangeOne case5NBound_973_ok)
              (Packed53.rangeOne case5NBound_974_ok)))
          (Packed53.rangeSplit 977
            (Packed53.rangeSplit 976
              (Packed53.rangeOne case5NBound_975_ok)
              (Packed53.rangeOne case5NBound_976_ok))
            (Packed53.rangeSplit 978
              (Packed53.rangeOne case5NBound_977_ok)
              (Packed53.rangeOne case5NBound_978_ok))))))
    (Packed53.rangeSplit 991
      (Packed53.rangeSplit 985
        (Packed53.rangeSplit 982
          (Packed53.rangeSplit 980
            (Packed53.rangeOne case5NBound_979_ok)
            (Packed53.rangeSplit 981
              (Packed53.rangeOne case5NBound_980_ok)
              (Packed53.rangeOne case5NBound_981_ok)))
          (Packed53.rangeSplit 983
            (Packed53.rangeOne case5NBound_982_ok)
            (Packed53.rangeSplit 984
              (Packed53.rangeOne case5NBound_983_ok)
              (Packed53.rangeOne case5NBound_984_ok))))
        (Packed53.rangeSplit 988
          (Packed53.rangeSplit 986
            (Packed53.rangeOne case5NBound_985_ok)
            (Packed53.rangeSplit 987
              (Packed53.rangeOne case5NBound_986_ok)
              (Packed53.rangeOne case5NBound_987_ok)))
          (Packed53.rangeSplit 989
            (Packed53.rangeOne case5NBound_988_ok)
            (Packed53.rangeSplit 990
              (Packed53.rangeOne case5NBound_989_ok)
              (Packed53.rangeOne case5NBound_990_ok)))))
      (Packed53.rangeSplit 997
        (Packed53.rangeSplit 994
          (Packed53.rangeSplit 992
            (Packed53.rangeOne case5NBound_991_ok)
            (Packed53.rangeSplit 993
              (Packed53.rangeOne case5NBound_992_ok)
              (Packed53.rangeOne case5NBound_993_ok)))
          (Packed53.rangeSplit 995
            (Packed53.rangeOne case5NBound_994_ok)
            (Packed53.rangeSplit 996
              (Packed53.rangeOne case5NBound_995_ok)
              (Packed53.rangeOne case5NBound_996_ok))))
        (Packed53.rangeSplit 1000
          (Packed53.rangeSplit 998
            (Packed53.rangeOne case5NBound_997_ok)
            (Packed53.rangeSplit 999
              (Packed53.rangeOne case5NBound_998_ok)
              (Packed53.rangeOne case5NBound_999_ok)))
          (Packed53.rangeSplit 1002
            (Packed53.rangeSplit 1001
              (Packed53.rangeOne case5NBound_1000_ok)
              (Packed53.rangeOne case5NBound_1001_ok))
            (Packed53.rangeSplit 1003
              (Packed53.rangeOne case5NBound_1002_ok)
              (Packed53.rangeOne case5NBound_1003_ok)))))))

theorem case5MRow_bind_c21 (i : ℕ) (h1 : 954 ≤ i) (h2 : i < 1004) :
    case5MRows_21.getD (i - 954) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 979
    (Packed53.rangeSplit 966
      (Packed53.rangeSplit 960
        (Packed53.rangeSplit 957
          (Packed53.rangeSplit 955
            (Packed53.rangeOne case5MRow_954_bind)
            (Packed53.rangeSplit 956
              (Packed53.rangeOne case5MRow_955_bind)
              (Packed53.rangeOne case5MRow_956_bind)))
          (Packed53.rangeSplit 958
            (Packed53.rangeOne case5MRow_957_bind)
            (Packed53.rangeSplit 959
              (Packed53.rangeOne case5MRow_958_bind)
              (Packed53.rangeOne case5MRow_959_bind))))
        (Packed53.rangeSplit 963
          (Packed53.rangeSplit 961
            (Packed53.rangeOne case5MRow_960_bind)
            (Packed53.rangeSplit 962
              (Packed53.rangeOne case5MRow_961_bind)
              (Packed53.rangeOne case5MRow_962_bind)))
          (Packed53.rangeSplit 964
            (Packed53.rangeOne case5MRow_963_bind)
            (Packed53.rangeSplit 965
              (Packed53.rangeOne case5MRow_964_bind)
              (Packed53.rangeOne case5MRow_965_bind)))))
      (Packed53.rangeSplit 972
        (Packed53.rangeSplit 969
          (Packed53.rangeSplit 967
            (Packed53.rangeOne case5MRow_966_bind)
            (Packed53.rangeSplit 968
              (Packed53.rangeOne case5MRow_967_bind)
              (Packed53.rangeOne case5MRow_968_bind)))
          (Packed53.rangeSplit 970
            (Packed53.rangeOne case5MRow_969_bind)
            (Packed53.rangeSplit 971
              (Packed53.rangeOne case5MRow_970_bind)
              (Packed53.rangeOne case5MRow_971_bind))))
        (Packed53.rangeSplit 975
          (Packed53.rangeSplit 973
            (Packed53.rangeOne case5MRow_972_bind)
            (Packed53.rangeSplit 974
              (Packed53.rangeOne case5MRow_973_bind)
              (Packed53.rangeOne case5MRow_974_bind)))
          (Packed53.rangeSplit 977
            (Packed53.rangeSplit 976
              (Packed53.rangeOne case5MRow_975_bind)
              (Packed53.rangeOne case5MRow_976_bind))
            (Packed53.rangeSplit 978
              (Packed53.rangeOne case5MRow_977_bind)
              (Packed53.rangeOne case5MRow_978_bind))))))
    (Packed53.rangeSplit 991
      (Packed53.rangeSplit 985
        (Packed53.rangeSplit 982
          (Packed53.rangeSplit 980
            (Packed53.rangeOne case5MRow_979_bind)
            (Packed53.rangeSplit 981
              (Packed53.rangeOne case5MRow_980_bind)
              (Packed53.rangeOne case5MRow_981_bind)))
          (Packed53.rangeSplit 983
            (Packed53.rangeOne case5MRow_982_bind)
            (Packed53.rangeSplit 984
              (Packed53.rangeOne case5MRow_983_bind)
              (Packed53.rangeOne case5MRow_984_bind))))
        (Packed53.rangeSplit 988
          (Packed53.rangeSplit 986
            (Packed53.rangeOne case5MRow_985_bind)
            (Packed53.rangeSplit 987
              (Packed53.rangeOne case5MRow_986_bind)
              (Packed53.rangeOne case5MRow_987_bind)))
          (Packed53.rangeSplit 989
            (Packed53.rangeOne case5MRow_988_bind)
            (Packed53.rangeSplit 990
              (Packed53.rangeOne case5MRow_989_bind)
              (Packed53.rangeOne case5MRow_990_bind)))))
      (Packed53.rangeSplit 997
        (Packed53.rangeSplit 994
          (Packed53.rangeSplit 992
            (Packed53.rangeOne case5MRow_991_bind)
            (Packed53.rangeSplit 993
              (Packed53.rangeOne case5MRow_992_bind)
              (Packed53.rangeOne case5MRow_993_bind)))
          (Packed53.rangeSplit 995
            (Packed53.rangeOne case5MRow_994_bind)
            (Packed53.rangeSplit 996
              (Packed53.rangeOne case5MRow_995_bind)
              (Packed53.rangeOne case5MRow_996_bind))))
        (Packed53.rangeSplit 1000
          (Packed53.rangeSplit 998
            (Packed53.rangeOne case5MRow_997_bind)
            (Packed53.rangeSplit 999
              (Packed53.rangeOne case5MRow_998_bind)
              (Packed53.rangeOne case5MRow_999_bind)))
          (Packed53.rangeSplit 1002
            (Packed53.rangeSplit 1001
              (Packed53.rangeOne case5MRow_1000_bind)
              (Packed53.rangeOne case5MRow_1001_bind))
            (Packed53.rangeSplit 1003
              (Packed53.rangeOne case5MRow_1002_bind)
              (Packed53.rangeOne case5MRow_1003_bind)))))))

theorem case5Row_ok_c21 (i : ℕ) (h1 : 954 ≤ i) (h2 : i < 1004) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_21.getD (i - 954) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 979
    (Packed53.rangeSplit 966
      (Packed53.rangeSplit 960
        (Packed53.rangeSplit 957
          (Packed53.rangeSplit 955
            (Packed53.rangeOne case5Row_954_ok)
            (Packed53.rangeSplit 956
              (Packed53.rangeOne case5Row_955_ok)
              (Packed53.rangeOne case5Row_956_ok)))
          (Packed53.rangeSplit 958
            (Packed53.rangeOne case5Row_957_ok)
            (Packed53.rangeSplit 959
              (Packed53.rangeOne case5Row_958_ok)
              (Packed53.rangeOne case5Row_959_ok))))
        (Packed53.rangeSplit 963
          (Packed53.rangeSplit 961
            (Packed53.rangeOne case5Row_960_ok)
            (Packed53.rangeSplit 962
              (Packed53.rangeOne case5Row_961_ok)
              (Packed53.rangeOne case5Row_962_ok)))
          (Packed53.rangeSplit 964
            (Packed53.rangeOne case5Row_963_ok)
            (Packed53.rangeSplit 965
              (Packed53.rangeOne case5Row_964_ok)
              (Packed53.rangeOne case5Row_965_ok)))))
      (Packed53.rangeSplit 972
        (Packed53.rangeSplit 969
          (Packed53.rangeSplit 967
            (Packed53.rangeOne case5Row_966_ok)
            (Packed53.rangeSplit 968
              (Packed53.rangeOne case5Row_967_ok)
              (Packed53.rangeOne case5Row_968_ok)))
          (Packed53.rangeSplit 970
            (Packed53.rangeOne case5Row_969_ok)
            (Packed53.rangeSplit 971
              (Packed53.rangeOne case5Row_970_ok)
              (Packed53.rangeOne case5Row_971_ok))))
        (Packed53.rangeSplit 975
          (Packed53.rangeSplit 973
            (Packed53.rangeOne case5Row_972_ok)
            (Packed53.rangeSplit 974
              (Packed53.rangeOne case5Row_973_ok)
              (Packed53.rangeOne case5Row_974_ok)))
          (Packed53.rangeSplit 977
            (Packed53.rangeSplit 976
              (Packed53.rangeOne case5Row_975_ok)
              (Packed53.rangeOne case5Row_976_ok))
            (Packed53.rangeSplit 978
              (Packed53.rangeOne case5Row_977_ok)
              (Packed53.rangeOne case5Row_978_ok))))))
    (Packed53.rangeSplit 991
      (Packed53.rangeSplit 985
        (Packed53.rangeSplit 982
          (Packed53.rangeSplit 980
            (Packed53.rangeOne case5Row_979_ok)
            (Packed53.rangeSplit 981
              (Packed53.rangeOne case5Row_980_ok)
              (Packed53.rangeOne case5Row_981_ok)))
          (Packed53.rangeSplit 983
            (Packed53.rangeOne case5Row_982_ok)
            (Packed53.rangeSplit 984
              (Packed53.rangeOne case5Row_983_ok)
              (Packed53.rangeOne case5Row_984_ok))))
        (Packed53.rangeSplit 988
          (Packed53.rangeSplit 986
            (Packed53.rangeOne case5Row_985_ok)
            (Packed53.rangeSplit 987
              (Packed53.rangeOne case5Row_986_ok)
              (Packed53.rangeOne case5Row_987_ok)))
          (Packed53.rangeSplit 989
            (Packed53.rangeOne case5Row_988_ok)
            (Packed53.rangeSplit 990
              (Packed53.rangeOne case5Row_989_ok)
              (Packed53.rangeOne case5Row_990_ok)))))
      (Packed53.rangeSplit 997
        (Packed53.rangeSplit 994
          (Packed53.rangeSplit 992
            (Packed53.rangeOne case5Row_991_ok)
            (Packed53.rangeSplit 993
              (Packed53.rangeOne case5Row_992_ok)
              (Packed53.rangeOne case5Row_993_ok)))
          (Packed53.rangeSplit 995
            (Packed53.rangeOne case5Row_994_ok)
            (Packed53.rangeSplit 996
              (Packed53.rangeOne case5Row_995_ok)
              (Packed53.rangeOne case5Row_996_ok))))
        (Packed53.rangeSplit 1000
          (Packed53.rangeSplit 998
            (Packed53.rangeOne case5Row_997_ok)
            (Packed53.rangeSplit 999
              (Packed53.rangeOne case5Row_998_ok)
              (Packed53.rangeOne case5Row_999_ok)))
          (Packed53.rangeSplit 1002
            (Packed53.rangeSplit 1001
              (Packed53.rangeOne case5Row_1000_ok)
              (Packed53.rangeOne case5Row_1001_ok))
            (Packed53.rangeSplit 1003
              (Packed53.rangeOne case5Row_1002_ok)
              (Packed53.rangeOne case5Row_1003_ok)))))))

end Conjectures.Erdos.P931
