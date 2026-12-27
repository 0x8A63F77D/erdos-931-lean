module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case10.FiveThreeCase10NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case10MRow_960 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 960 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_960_bind : case10MRow_960 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 960 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_960_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 960 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_960_ok : checkLimbsB 32 4294967296 1009 1017 960 0 (spComb 0 case10MRow_960 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_961 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 961 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_961_bind : case10MRow_961 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 961 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_961_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 961 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_961_ok : checkLimbsB 32 4294967296 1009 1017 961 0 (spComb 0 case10MRow_961 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_962 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 962 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_962_bind : case10MRow_962 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 962 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_962_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 962 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_962_ok : checkLimbsB 32 4294967296 1009 1017 962 0 (spComb 0 case10MRow_962 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_963 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 963 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_963_bind : case10MRow_963 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 963 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_963_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 963 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_963_ok : checkLimbsB 32 4294967296 1009 1017 963 0 (spComb 0 case10MRow_963 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_964 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 964 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_964_bind : case10MRow_964 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 964 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_964_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 964 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_964_ok : checkLimbsB 32 4294967296 1009 1017 964 0 (spComb 0 case10MRow_964 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_965 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 965 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_965_bind : case10MRow_965 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 965 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_965_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 965 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_965_ok : checkLimbsB 32 4294967296 1009 1017 965 0 (spComb 0 case10MRow_965 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_966 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 966 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_966_bind : case10MRow_966 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 966 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_966_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 966 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_966_ok : checkLimbsB 32 4294967296 1009 1017 966 0 (spComb 0 case10MRow_966 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_967 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 967 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_967_bind : case10MRow_967 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 967 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_967_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 967 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_967_ok : checkLimbsB 32 4294967296 1009 1017 967 0 (spComb 0 case10MRow_967 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_968 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 968 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_968_bind : case10MRow_968 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 968 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_968_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 968 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_968_ok : checkLimbsB 32 4294967296 1009 1017 968 0 (spComb 0 case10MRow_968 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_969 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 969 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_969_bind : case10MRow_969 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 969 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_969_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 969 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_969_ok : checkLimbsB 32 4294967296 1009 1017 969 0 (spComb 0 case10MRow_969 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_970 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 970 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_970_bind : case10MRow_970 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 970 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_970_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 970 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_970_ok : checkLimbsB 32 4294967296 1009 1017 970 0 (spComb 0 case10MRow_970 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_971 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 971 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_971_bind : case10MRow_971 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 971 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_971_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 971 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_971_ok : checkLimbsB 32 4294967296 1009 1017 971 0 (spComb 0 case10MRow_971 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_972 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 972 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_972_bind : case10MRow_972 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 972 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_972_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 972 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_972_ok : checkLimbsB 32 4294967296 1009 1017 972 0 (spComb 0 case10MRow_972 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_973 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 973 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_973_bind : case10MRow_973 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 973 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_973_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 973 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_973_ok : checkLimbsB 32 4294967296 1009 1017 973 0 (spComb 0 case10MRow_973 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_974 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 974 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_974_bind : case10MRow_974 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 974 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_974_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 974 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_974_ok : checkLimbsB 32 4294967296 1009 1017 974 0 (spComb 0 case10MRow_974 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_975 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 975 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_975_bind : case10MRow_975 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 975 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_975_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 975 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_975_ok : checkLimbsB 32 4294967296 1009 1017 975 0 (spComb 0 case10MRow_975 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_976 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 976 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_976_bind : case10MRow_976 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 976 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_976_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 976 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_976_ok : checkLimbsB 32 4294967296 1009 1017 976 0 (spComb 0 case10MRow_976 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_977 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 977 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_977_bind : case10MRow_977 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 977 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_977_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 977 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_977_ok : checkLimbsB 32 4294967296 1009 1017 977 0 (spComb 0 case10MRow_977 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_978 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 978 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_978_bind : case10MRow_978 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 978 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_978_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 978 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_978_ok : checkLimbsB 32 4294967296 1009 1017 978 0 (spComb 0 case10MRow_978 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_979 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 979 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_979_bind : case10MRow_979 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 979 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_979_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 979 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_979_ok : checkLimbsB 32 4294967296 1009 1017 979 0 (spComb 0 case10MRow_979 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_980 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 980 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_980_bind : case10MRow_980 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 980 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_980_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 980 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_980_ok : checkLimbsB 32 4294967296 1009 1017 980 0 (spComb 0 case10MRow_980 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_981 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 981 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_981_bind : case10MRow_981 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 981 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_981_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 981 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_981_ok : checkLimbsB 32 4294967296 1009 1017 981 0 (spComb 0 case10MRow_981 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_982 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 982 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_982_bind : case10MRow_982 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 982 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_982_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 982 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_982_ok : checkLimbsB 32 4294967296 1009 1017 982 0 (spComb 0 case10MRow_982 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_983 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 983 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_983_bind : case10MRow_983 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 983 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_983_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 983 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_983_ok : checkLimbsB 32 4294967296 1009 1017 983 0 (spComb 0 case10MRow_983 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_984 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 984 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_984_bind : case10MRow_984 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 984 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_984_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 984 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_984_ok : checkLimbsB 32 4294967296 1009 1017 984 0 (spComb 0 case10MRow_984 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_985 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 985 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_985_bind : case10MRow_985 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 985 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_985_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 985 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_985_ok : checkLimbsB 32 4294967296 1009 1017 985 0 (spComb 0 case10MRow_985 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_986 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 986 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_986_bind : case10MRow_986 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 986 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_986_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 986 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_986_ok : checkLimbsB 32 4294967296 1009 1017 986 0 (spComb 0 case10MRow_986 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_987 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 987 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_987_bind : case10MRow_987 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 987 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_987_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 987 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_987_ok : checkLimbsB 32 4294967296 1009 1017 987 0 (spComb 0 case10MRow_987 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_988 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 988 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_988_bind : case10MRow_988 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 988 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_988_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 988 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_988_ok : checkLimbsB 32 4294967296 1009 1017 988 0 (spComb 0 case10MRow_988 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_989 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 989 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_989_bind : case10MRow_989 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 989 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_989_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 989 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_989_ok : checkLimbsB 32 4294967296 1009 1017 989 0 (spComb 0 case10MRow_989 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_990 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 990 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_990_bind : case10MRow_990 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 990 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_990_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 990 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_990_ok : checkLimbsB 32 4294967296 1009 1017 990 0 (spComb 0 case10MRow_990 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_991 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 991 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_991_bind : case10MRow_991 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 991 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_991_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 991 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_991_ok : checkLimbsB 32 4294967296 1009 1017 991 0 (spComb 0 case10MRow_991 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_992 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 992 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_992_bind : case10MRow_992 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 992 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_992_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 992 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_992_ok : checkLimbsB 32 4294967296 1009 1017 992 0 (spComb 0 case10MRow_992 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_993 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 993 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_993_bind : case10MRow_993 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 993 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_993_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 993 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_993_ok : checkLimbsB 32 4294967296 1009 1017 993 0 (spComb 0 case10MRow_993 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_994 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 994 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_994_bind : case10MRow_994 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 994 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_994_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 994 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_994_ok : checkLimbsB 32 4294967296 1009 1017 994 0 (spComb 0 case10MRow_994 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_995 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 995 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_995_bind : case10MRow_995 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 995 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_995_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 995 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_995_ok : checkLimbsB 32 4294967296 1009 1017 995 0 (spComb 0 case10MRow_995 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_996 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 996 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_996_bind : case10MRow_996 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 996 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_996_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 996 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_996_ok : checkLimbsB 32 4294967296 1009 1017 996 0 (spComb 0 case10MRow_996 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_997 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 997 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_997_bind : case10MRow_997 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 997 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_997_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 997 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_997_ok : checkLimbsB 32 4294967296 1009 1017 997 0 (spComb 0 case10MRow_997 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_998 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 998 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_998_bind : case10MRow_998 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 998 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_998_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 998 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_998_ok : checkLimbsB 32 4294967296 1009 1017 998 0 (spComb 0 case10MRow_998 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_999 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 999 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_999_bind : case10MRow_999 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 999 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_999_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 999 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_999_ok : checkLimbsB 32 4294967296 1009 1017 999 0 (spComb 0 case10MRow_999 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_1000 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1000 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_1000_bind : case10MRow_1000 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1000 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_1000_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 1000 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_1000_ok : checkLimbsB 32 4294967296 1009 1017 1000 0 (spComb 0 case10MRow_1000 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_1001 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1001 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_1001_bind : case10MRow_1001 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1001 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_1001_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 1001 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_1001_ok : checkLimbsB 32 4294967296 1009 1017 1001 0 (spComb 0 case10MRow_1001 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_1002 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1002 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_1002_bind : case10MRow_1002 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1002 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_1002_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 1002 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_1002_ok : checkLimbsB 32 4294967296 1009 1017 1002 0 (spComb 0 case10MRow_1002 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_1003 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1003 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_1003_bind : case10MRow_1003 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1003 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_1003_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 1003 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_1003_ok : checkLimbsB 32 4294967296 1009 1017 1003 0 (spComb 0 case10MRow_1003 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_1004 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1004 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_1004_bind : case10MRow_1004 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1004 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_1004_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 1004 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_1004_ok : checkLimbsB 32 4294967296 1009 1017 1004 0 (spComb 0 case10MRow_1004 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_1005 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1005 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_1005_bind : case10MRow_1005 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1005 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_1005_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 1005 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_1005_ok : checkLimbsB 32 4294967296 1009 1017 1005 0 (spComb 0 case10MRow_1005 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_1006 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1006 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_1006_bind : case10MRow_1006 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1006 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_1006_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 1006 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_1006_ok : checkLimbsB 32 4294967296 1009 1017 1006 0 (spComb 0 case10MRow_1006 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_1007 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1007 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_1007_bind : case10MRow_1007 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1007 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_1007_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 1007 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_1007_ok : checkLimbsB 32 4294967296 1009 1017 1007 0 (spComb 0 case10MRow_1007 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_1008 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1008 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_1008_bind : case10MRow_1008 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1008 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_1008_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 1008 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_1008_ok : checkLimbsB 32 4294967296 1009 1017 1008 0 (spComb 0 case10MRow_1008 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_1009 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1009 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_1009_bind : case10MRow_1009 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1009 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_1009_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 1009 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_1009_ok : checkLimbsB 32 4294967296 1009 1017 1009 0 (spComb 0 case10MRow_1009 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_1010 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1010 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_1010_bind : case10MRow_1010 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1010 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_1010_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 1010 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_1010_ok : checkLimbsB 32 4294967296 1009 1017 1010 0 (spComb 0 case10MRow_1010 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_1011 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1011 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_1011_bind : case10MRow_1011 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1011 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_1011_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 1011 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_1011_ok : checkLimbsB 32 4294967296 1009 1017 1011 0 (spComb 0 case10MRow_1011 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_1012 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1012 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_1012_bind : case10MRow_1012 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1012 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_1012_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 1012 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_1012_ok : checkLimbsB 32 4294967296 1009 1017 1012 0 (spComb 0 case10MRow_1012 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_1013 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1013 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_1013_bind : case10MRow_1013 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1013 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_1013_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 1013 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_1013_ok : checkLimbsB 32 4294967296 1009 1017 1013 0 (spComb 0 case10MRow_1013 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_1014 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1014 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_1014_bind : case10MRow_1014 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1014 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_1014_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 1014 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_1014_ok : checkLimbsB 32 4294967296 1009 1017 1014 0 (spComb 0 case10MRow_1014 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_1015 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1015 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_1015_bind : case10MRow_1015 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1015 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_1015_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 1015 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_1015_ok : checkLimbsB 32 4294967296 1009 1017 1015 0 (spComb 0 case10MRow_1015 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_1016 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1016 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_1016_bind : case10MRow_1016 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 1016 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_1016_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 1016 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_1016_ok : checkLimbsB 32 4294967296 1009 1017 1016 0 (spComb 0 case10MRow_1016 case10NPacked) = true := case10Product (by decide +kernel)

end Conjectures.Erdos.P931
