module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_967 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 967 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_967_bind : case6MRow_967 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 967 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_967_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 967 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_967_ok : checkLimbsB 32 4294967296 1009 1601 967 0 (spComb 0 case6MRow_967 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_968 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 968 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_968_bind : case6MRow_968 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 968 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_968_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 968 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_968_ok : checkLimbsB 32 4294967296 1009 1601 968 0 (spComb 0 case6MRow_968 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_969 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 969 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_969_bind : case6MRow_969 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 969 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_969_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 969 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_969_ok : checkLimbsB 32 4294967296 1009 1601 969 0 (spComb 0 case6MRow_969 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_970 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 970 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_970_bind : case6MRow_970 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 970 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_970_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 970 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_970_ok : checkLimbsB 32 4294967296 1009 1601 970 0 (spComb 0 case6MRow_970 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_971 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 971 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_971_bind : case6MRow_971 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 971 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_971_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 971 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_971_ok : checkLimbsB 32 4294967296 1009 1601 971 0 (spComb 0 case6MRow_971 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_972 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 972 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_972_bind : case6MRow_972 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 972 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_972_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 972 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_972_ok : checkLimbsB 32 4294967296 1009 1601 972 0 (spComb 0 case6MRow_972 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_973 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 973 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_973_bind : case6MRow_973 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 973 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_973_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 973 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_973_ok : checkLimbsB 32 4294967296 1009 1601 973 0 (spComb 0 case6MRow_973 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_974 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 974 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_974_bind : case6MRow_974 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 974 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_974_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 974 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_974_ok : checkLimbsB 32 4294967296 1009 1601 974 0 (spComb 0 case6MRow_974 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_975 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 975 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_975_bind : case6MRow_975 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 975 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_975_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 975 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_975_ok : checkLimbsB 32 4294967296 1009 1601 975 0 (spComb 0 case6MRow_975 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_976 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 976 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_976_bind : case6MRow_976 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 976 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_976_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 976 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_976_ok : checkLimbsB 32 4294967296 1009 1601 976 0 (spComb 0 case6MRow_976 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_977 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 977 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_977_bind : case6MRow_977 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 977 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_977_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 977 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_977_ok : checkLimbsB 32 4294967296 1009 1601 977 0 (spComb 0 case6MRow_977 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_978 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 978 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_978_bind : case6MRow_978 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 978 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_978_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 978 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_978_ok : checkLimbsB 32 4294967296 1009 1601 978 0 (spComb 0 case6MRow_978 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_979 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 979 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_979_bind : case6MRow_979 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 979 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_979_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 979 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_979_ok : checkLimbsB 32 4294967296 1009 1601 979 0 (spComb 0 case6MRow_979 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_980 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 980 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_980_bind : case6MRow_980 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 980 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_980_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 980 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_980_ok : checkLimbsB 32 4294967296 1009 1601 980 0 (spComb 0 case6MRow_980 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_981 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 981 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_981_bind : case6MRow_981 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 981 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_981_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 981 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_981_ok : checkLimbsB 32 4294967296 1009 1601 981 0 (spComb 0 case6MRow_981 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_982 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 982 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_982_bind : case6MRow_982 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 982 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_982_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 982 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_982_ok : checkLimbsB 32 4294967296 1009 1601 982 0 (spComb 0 case6MRow_982 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_983 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 983 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_983_bind : case6MRow_983 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 983 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_983_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 983 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_983_ok : checkLimbsB 32 4294967296 1009 1601 983 0 (spComb 0 case6MRow_983 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_984 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 984 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_984_bind : case6MRow_984 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 984 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_984_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 984 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_984_ok : checkLimbsB 32 4294967296 1009 1601 984 0 (spComb 0 case6MRow_984 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_985 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 985 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_985_bind : case6MRow_985 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 985 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_985_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 985 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_985_ok : checkLimbsB 32 4294967296 1009 1601 985 0 (spComb 0 case6MRow_985 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_986 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 986 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_986_bind : case6MRow_986 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 986 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_986_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 986 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_986_ok : checkLimbsB 32 4294967296 1009 1601 986 0 (spComb 0 case6MRow_986 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_987 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 987 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_987_bind : case6MRow_987 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 987 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_987_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 987 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_987_ok : checkLimbsB 32 4294967296 1009 1601 987 0 (spComb 0 case6MRow_987 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_988 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 988 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_988_bind : case6MRow_988 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 988 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_988_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 988 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_988_ok : checkLimbsB 32 4294967296 1009 1601 988 0 (spComb 0 case6MRow_988 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_989 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 989 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_989_bind : case6MRow_989 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 989 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_989_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 989 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_989_ok : checkLimbsB 32 4294967296 1009 1601 989 0 (spComb 0 case6MRow_989 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_990 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 990 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_990_bind : case6MRow_990 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 990 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_990_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 990 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_990_ok : checkLimbsB 32 4294967296 1009 1601 990 0 (spComb 0 case6MRow_990 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_991 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 991 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_991_bind : case6MRow_991 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 991 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_991_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 991 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_991_ok : checkLimbsB 32 4294967296 1009 1601 991 0 (spComb 0 case6MRow_991 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_992 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 992 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_992_bind : case6MRow_992 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 992 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_992_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 992 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_992_ok : checkLimbsB 32 4294967296 1009 1601 992 0 (spComb 0 case6MRow_992 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_993 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 993 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_993_bind : case6MRow_993 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 993 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_993_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 993 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_993_ok : checkLimbsB 32 4294967296 1009 1601 993 0 (spComb 0 case6MRow_993 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_994 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 994 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_994_bind : case6MRow_994 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 994 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_994_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 994 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_994_ok : checkLimbsB 32 4294967296 1009 1601 994 0 (spComb 0 case6MRow_994 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_995 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 995 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_995_bind : case6MRow_995 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 995 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_995_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 995 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_995_ok : checkLimbsB 32 4294967296 1009 1601 995 0 (spComb 0 case6MRow_995 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_996 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 996 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_996_bind : case6MRow_996 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 996 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_996_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 996 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_996_ok : checkLimbsB 32 4294967296 1009 1601 996 0 (spComb 0 case6MRow_996 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_997 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 997 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_997_bind : case6MRow_997 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 997 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_997_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 997 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_997_ok : checkLimbsB 32 4294967296 1009 1601 997 0 (spComb 0 case6MRow_997 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_998 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 998 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_998_bind : case6MRow_998 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 998 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_998_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 998 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_998_ok : checkLimbsB 32 4294967296 1009 1601 998 0 (spComb 0 case6MRow_998 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_999 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 999 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_999_bind : case6MRow_999 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 999 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_999_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 999 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_999_ok : checkLimbsB 32 4294967296 1009 1601 999 0 (spComb 0 case6MRow_999 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1000 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1000 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1000_bind : case6MRow_1000 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1000 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1000_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1000 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1000_ok : checkLimbsB 32 4294967296 1009 1601 1000 0 (spComb 0 case6MRow_1000 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1001 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1001 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1001_bind : case6MRow_1001 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1001 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1001_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1001 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1001_ok : checkLimbsB 32 4294967296 1009 1601 1001 0 (spComb 0 case6MRow_1001 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1002 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1002 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1002_bind : case6MRow_1002 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1002 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1002_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1002 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1002_ok : checkLimbsB 32 4294967296 1009 1601 1002 0 (spComb 0 case6MRow_1002 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1003 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1003 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1003_bind : case6MRow_1003 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1003 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1003_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1003 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1003_ok : checkLimbsB 32 4294967296 1009 1601 1003 0 (spComb 0 case6MRow_1003 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1004 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1004 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1004_bind : case6MRow_1004 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1004 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1004_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1004 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1004_ok : checkLimbsB 32 4294967296 1009 1601 1004 0 (spComb 0 case6MRow_1004 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1005 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1005 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1005_bind : case6MRow_1005 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1005 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1005_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1005 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1005_ok : checkLimbsB 32 4294967296 1009 1601 1005 0 (spComb 0 case6MRow_1005 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1006 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1006 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1006_bind : case6MRow_1006 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1006 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1006_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1006 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1006_ok : checkLimbsB 32 4294967296 1009 1601 1006 0 (spComb 0 case6MRow_1006 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1007 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1007 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1007_bind : case6MRow_1007 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1007 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1007_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1007 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1007_ok : checkLimbsB 32 4294967296 1009 1601 1007 0 (spComb 0 case6MRow_1007 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1008 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1008 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1008_bind : case6MRow_1008 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1008 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1008_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1008 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1008_ok : checkLimbsB 32 4294967296 1009 1601 1008 0 (spComb 0 case6MRow_1008 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1009 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1009 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1009_bind : case6MRow_1009 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1009 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1009_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1009 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1009_ok : checkLimbsB 32 4294967296 1009 1601 1009 0 (spComb 0 case6MRow_1009 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1010 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1010 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1010_bind : case6MRow_1010 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1010 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1010_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1010 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1010_ok : checkLimbsB 32 4294967296 1009 1601 1010 0 (spComb 0 case6MRow_1010 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1011 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1011 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1011_bind : case6MRow_1011 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1011 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1011_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1011 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1011_ok : checkLimbsB 32 4294967296 1009 1601 1011 0 (spComb 0 case6MRow_1011 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_27 : List (List ℕ) := [
  case6MRow_967, case6MRow_968, case6MRow_969, case6MRow_970, case6MRow_971, case6MRow_972, case6MRow_973, case6MRow_974,
  case6MRow_975, case6MRow_976, case6MRow_977, case6MRow_978, case6MRow_979, case6MRow_980, case6MRow_981, case6MRow_982,
  case6MRow_983, case6MRow_984, case6MRow_985, case6MRow_986, case6MRow_987, case6MRow_988, case6MRow_989, case6MRow_990,
  case6MRow_991, case6MRow_992, case6MRow_993, case6MRow_994, case6MRow_995, case6MRow_996, case6MRow_997, case6MRow_998,
  case6MRow_999, case6MRow_1000, case6MRow_1001, case6MRow_1002, case6MRow_1003, case6MRow_1004, case6MRow_1005, case6MRow_1006,
  case6MRow_1007, case6MRow_1008, case6MRow_1009, case6MRow_1010, case6MRow_1011
]
theorem case6MRows_27_len : case6MRows_27.length = 45 := by simp only [case6MRows_27, List.length_cons, List.length_nil]

theorem case6NBound_c27 (i : ℕ) (h1 : 967 ≤ i) (h2 : i < 1012) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 989
    (Packed53.rangeSplit 978
      (Packed53.rangeSplit 972
        (Packed53.rangeSplit 969
          (Packed53.rangeSplit 968
            (Packed53.rangeOne case6NBound_967_ok)
            (Packed53.rangeOne case6NBound_968_ok))
          (Packed53.rangeSplit 970
            (Packed53.rangeOne case6NBound_969_ok)
            (Packed53.rangeSplit 971
              (Packed53.rangeOne case6NBound_970_ok)
              (Packed53.rangeOne case6NBound_971_ok))))
        (Packed53.rangeSplit 975
          (Packed53.rangeSplit 973
            (Packed53.rangeOne case6NBound_972_ok)
            (Packed53.rangeSplit 974
              (Packed53.rangeOne case6NBound_973_ok)
              (Packed53.rangeOne case6NBound_974_ok)))
          (Packed53.rangeSplit 976
            (Packed53.rangeOne case6NBound_975_ok)
            (Packed53.rangeSplit 977
              (Packed53.rangeOne case6NBound_976_ok)
              (Packed53.rangeOne case6NBound_977_ok)))))
      (Packed53.rangeSplit 983
        (Packed53.rangeSplit 980
          (Packed53.rangeSplit 979
            (Packed53.rangeOne case6NBound_978_ok)
            (Packed53.rangeOne case6NBound_979_ok))
          (Packed53.rangeSplit 981
            (Packed53.rangeOne case6NBound_980_ok)
            (Packed53.rangeSplit 982
              (Packed53.rangeOne case6NBound_981_ok)
              (Packed53.rangeOne case6NBound_982_ok))))
        (Packed53.rangeSplit 986
          (Packed53.rangeSplit 984
            (Packed53.rangeOne case6NBound_983_ok)
            (Packed53.rangeSplit 985
              (Packed53.rangeOne case6NBound_984_ok)
              (Packed53.rangeOne case6NBound_985_ok)))
          (Packed53.rangeSplit 987
            (Packed53.rangeOne case6NBound_986_ok)
            (Packed53.rangeSplit 988
              (Packed53.rangeOne case6NBound_987_ok)
              (Packed53.rangeOne case6NBound_988_ok))))))
    (Packed53.rangeSplit 1000
      (Packed53.rangeSplit 994
        (Packed53.rangeSplit 991
          (Packed53.rangeSplit 990
            (Packed53.rangeOne case6NBound_989_ok)
            (Packed53.rangeOne case6NBound_990_ok))
          (Packed53.rangeSplit 992
            (Packed53.rangeOne case6NBound_991_ok)
            (Packed53.rangeSplit 993
              (Packed53.rangeOne case6NBound_992_ok)
              (Packed53.rangeOne case6NBound_993_ok))))
        (Packed53.rangeSplit 997
          (Packed53.rangeSplit 995
            (Packed53.rangeOne case6NBound_994_ok)
            (Packed53.rangeSplit 996
              (Packed53.rangeOne case6NBound_995_ok)
              (Packed53.rangeOne case6NBound_996_ok)))
          (Packed53.rangeSplit 998
            (Packed53.rangeOne case6NBound_997_ok)
            (Packed53.rangeSplit 999
              (Packed53.rangeOne case6NBound_998_ok)
              (Packed53.rangeOne case6NBound_999_ok)))))
      (Packed53.rangeSplit 1006
        (Packed53.rangeSplit 1003
          (Packed53.rangeSplit 1001
            (Packed53.rangeOne case6NBound_1000_ok)
            (Packed53.rangeSplit 1002
              (Packed53.rangeOne case6NBound_1001_ok)
              (Packed53.rangeOne case6NBound_1002_ok)))
          (Packed53.rangeSplit 1004
            (Packed53.rangeOne case6NBound_1003_ok)
            (Packed53.rangeSplit 1005
              (Packed53.rangeOne case6NBound_1004_ok)
              (Packed53.rangeOne case6NBound_1005_ok))))
        (Packed53.rangeSplit 1009
          (Packed53.rangeSplit 1007
            (Packed53.rangeOne case6NBound_1006_ok)
            (Packed53.rangeSplit 1008
              (Packed53.rangeOne case6NBound_1007_ok)
              (Packed53.rangeOne case6NBound_1008_ok)))
          (Packed53.rangeSplit 1010
            (Packed53.rangeOne case6NBound_1009_ok)
            (Packed53.rangeSplit 1011
              (Packed53.rangeOne case6NBound_1010_ok)
              (Packed53.rangeOne case6NBound_1011_ok)))))))

theorem case6MRow_bind_c27 (i : ℕ) (h1 : 967 ≤ i) (h2 : i < 1012) :
    case6MRows_27.getD (i - 967) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 989
    (Packed53.rangeSplit 978
      (Packed53.rangeSplit 972
        (Packed53.rangeSplit 969
          (Packed53.rangeSplit 968
            (Packed53.rangeOne case6MRow_967_bind)
            (Packed53.rangeOne case6MRow_968_bind))
          (Packed53.rangeSplit 970
            (Packed53.rangeOne case6MRow_969_bind)
            (Packed53.rangeSplit 971
              (Packed53.rangeOne case6MRow_970_bind)
              (Packed53.rangeOne case6MRow_971_bind))))
        (Packed53.rangeSplit 975
          (Packed53.rangeSplit 973
            (Packed53.rangeOne case6MRow_972_bind)
            (Packed53.rangeSplit 974
              (Packed53.rangeOne case6MRow_973_bind)
              (Packed53.rangeOne case6MRow_974_bind)))
          (Packed53.rangeSplit 976
            (Packed53.rangeOne case6MRow_975_bind)
            (Packed53.rangeSplit 977
              (Packed53.rangeOne case6MRow_976_bind)
              (Packed53.rangeOne case6MRow_977_bind)))))
      (Packed53.rangeSplit 983
        (Packed53.rangeSplit 980
          (Packed53.rangeSplit 979
            (Packed53.rangeOne case6MRow_978_bind)
            (Packed53.rangeOne case6MRow_979_bind))
          (Packed53.rangeSplit 981
            (Packed53.rangeOne case6MRow_980_bind)
            (Packed53.rangeSplit 982
              (Packed53.rangeOne case6MRow_981_bind)
              (Packed53.rangeOne case6MRow_982_bind))))
        (Packed53.rangeSplit 986
          (Packed53.rangeSplit 984
            (Packed53.rangeOne case6MRow_983_bind)
            (Packed53.rangeSplit 985
              (Packed53.rangeOne case6MRow_984_bind)
              (Packed53.rangeOne case6MRow_985_bind)))
          (Packed53.rangeSplit 987
            (Packed53.rangeOne case6MRow_986_bind)
            (Packed53.rangeSplit 988
              (Packed53.rangeOne case6MRow_987_bind)
              (Packed53.rangeOne case6MRow_988_bind))))))
    (Packed53.rangeSplit 1000
      (Packed53.rangeSplit 994
        (Packed53.rangeSplit 991
          (Packed53.rangeSplit 990
            (Packed53.rangeOne case6MRow_989_bind)
            (Packed53.rangeOne case6MRow_990_bind))
          (Packed53.rangeSplit 992
            (Packed53.rangeOne case6MRow_991_bind)
            (Packed53.rangeSplit 993
              (Packed53.rangeOne case6MRow_992_bind)
              (Packed53.rangeOne case6MRow_993_bind))))
        (Packed53.rangeSplit 997
          (Packed53.rangeSplit 995
            (Packed53.rangeOne case6MRow_994_bind)
            (Packed53.rangeSplit 996
              (Packed53.rangeOne case6MRow_995_bind)
              (Packed53.rangeOne case6MRow_996_bind)))
          (Packed53.rangeSplit 998
            (Packed53.rangeOne case6MRow_997_bind)
            (Packed53.rangeSplit 999
              (Packed53.rangeOne case6MRow_998_bind)
              (Packed53.rangeOne case6MRow_999_bind)))))
      (Packed53.rangeSplit 1006
        (Packed53.rangeSplit 1003
          (Packed53.rangeSplit 1001
            (Packed53.rangeOne case6MRow_1000_bind)
            (Packed53.rangeSplit 1002
              (Packed53.rangeOne case6MRow_1001_bind)
              (Packed53.rangeOne case6MRow_1002_bind)))
          (Packed53.rangeSplit 1004
            (Packed53.rangeOne case6MRow_1003_bind)
            (Packed53.rangeSplit 1005
              (Packed53.rangeOne case6MRow_1004_bind)
              (Packed53.rangeOne case6MRow_1005_bind))))
        (Packed53.rangeSplit 1009
          (Packed53.rangeSplit 1007
            (Packed53.rangeOne case6MRow_1006_bind)
            (Packed53.rangeSplit 1008
              (Packed53.rangeOne case6MRow_1007_bind)
              (Packed53.rangeOne case6MRow_1008_bind)))
          (Packed53.rangeSplit 1010
            (Packed53.rangeOne case6MRow_1009_bind)
            (Packed53.rangeSplit 1011
              (Packed53.rangeOne case6MRow_1010_bind)
              (Packed53.rangeOne case6MRow_1011_bind)))))))

theorem case6Row_ok_c27 (i : ℕ) (h1 : 967 ≤ i) (h2 : i < 1012) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_27.getD (i - 967) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 989
    (Packed53.rangeSplit 978
      (Packed53.rangeSplit 972
        (Packed53.rangeSplit 969
          (Packed53.rangeSplit 968
            (Packed53.rangeOne case6Row_967_ok)
            (Packed53.rangeOne case6Row_968_ok))
          (Packed53.rangeSplit 970
            (Packed53.rangeOne case6Row_969_ok)
            (Packed53.rangeSplit 971
              (Packed53.rangeOne case6Row_970_ok)
              (Packed53.rangeOne case6Row_971_ok))))
        (Packed53.rangeSplit 975
          (Packed53.rangeSplit 973
            (Packed53.rangeOne case6Row_972_ok)
            (Packed53.rangeSplit 974
              (Packed53.rangeOne case6Row_973_ok)
              (Packed53.rangeOne case6Row_974_ok)))
          (Packed53.rangeSplit 976
            (Packed53.rangeOne case6Row_975_ok)
            (Packed53.rangeSplit 977
              (Packed53.rangeOne case6Row_976_ok)
              (Packed53.rangeOne case6Row_977_ok)))))
      (Packed53.rangeSplit 983
        (Packed53.rangeSplit 980
          (Packed53.rangeSplit 979
            (Packed53.rangeOne case6Row_978_ok)
            (Packed53.rangeOne case6Row_979_ok))
          (Packed53.rangeSplit 981
            (Packed53.rangeOne case6Row_980_ok)
            (Packed53.rangeSplit 982
              (Packed53.rangeOne case6Row_981_ok)
              (Packed53.rangeOne case6Row_982_ok))))
        (Packed53.rangeSplit 986
          (Packed53.rangeSplit 984
            (Packed53.rangeOne case6Row_983_ok)
            (Packed53.rangeSplit 985
              (Packed53.rangeOne case6Row_984_ok)
              (Packed53.rangeOne case6Row_985_ok)))
          (Packed53.rangeSplit 987
            (Packed53.rangeOne case6Row_986_ok)
            (Packed53.rangeSplit 988
              (Packed53.rangeOne case6Row_987_ok)
              (Packed53.rangeOne case6Row_988_ok))))))
    (Packed53.rangeSplit 1000
      (Packed53.rangeSplit 994
        (Packed53.rangeSplit 991
          (Packed53.rangeSplit 990
            (Packed53.rangeOne case6Row_989_ok)
            (Packed53.rangeOne case6Row_990_ok))
          (Packed53.rangeSplit 992
            (Packed53.rangeOne case6Row_991_ok)
            (Packed53.rangeSplit 993
              (Packed53.rangeOne case6Row_992_ok)
              (Packed53.rangeOne case6Row_993_ok))))
        (Packed53.rangeSplit 997
          (Packed53.rangeSplit 995
            (Packed53.rangeOne case6Row_994_ok)
            (Packed53.rangeSplit 996
              (Packed53.rangeOne case6Row_995_ok)
              (Packed53.rangeOne case6Row_996_ok)))
          (Packed53.rangeSplit 998
            (Packed53.rangeOne case6Row_997_ok)
            (Packed53.rangeSplit 999
              (Packed53.rangeOne case6Row_998_ok)
              (Packed53.rangeOne case6Row_999_ok)))))
      (Packed53.rangeSplit 1006
        (Packed53.rangeSplit 1003
          (Packed53.rangeSplit 1001
            (Packed53.rangeOne case6Row_1000_ok)
            (Packed53.rangeSplit 1002
              (Packed53.rangeOne case6Row_1001_ok)
              (Packed53.rangeOne case6Row_1002_ok)))
          (Packed53.rangeSplit 1004
            (Packed53.rangeOne case6Row_1003_ok)
            (Packed53.rangeSplit 1005
              (Packed53.rangeOne case6Row_1004_ok)
              (Packed53.rangeOne case6Row_1005_ok))))
        (Packed53.rangeSplit 1009
          (Packed53.rangeSplit 1007
            (Packed53.rangeOne case6Row_1006_ok)
            (Packed53.rangeSplit 1008
              (Packed53.rangeOne case6Row_1007_ok)
              (Packed53.rangeOne case6Row_1008_ok)))
          (Packed53.rangeSplit 1010
            (Packed53.rangeOne case6Row_1009_ok)
            (Packed53.rangeSplit 1011
              (Packed53.rangeOne case6Row_1010_ok)
              (Packed53.rangeOne case6Row_1011_ok)))))))

end Conjectures.Erdos.P931
