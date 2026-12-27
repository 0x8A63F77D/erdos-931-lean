module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_971 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 971 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_971_bind : case9MRow_971 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 971 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_971_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 971 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_971_ok : checkLimbsB 32 4294967296 1009 1919 971 0 (spComb 0 case9MRow_971 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_972 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 972 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_972_bind : case9MRow_972 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 972 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_972_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 972 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_972_ok : checkLimbsB 32 4294967296 1009 1919 972 0 (spComb 0 case9MRow_972 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_973 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 973 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_973_bind : case9MRow_973 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 973 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_973_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 973 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_973_ok : checkLimbsB 32 4294967296 1009 1919 973 0 (spComb 0 case9MRow_973 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_974 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 974 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_974_bind : case9MRow_974 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 974 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_974_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 974 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_974_ok : checkLimbsB 32 4294967296 1009 1919 974 0 (spComb 0 case9MRow_974 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_975 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 975 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_975_bind : case9MRow_975 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 975 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_975_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 975 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_975_ok : checkLimbsB 32 4294967296 1009 1919 975 0 (spComb 0 case9MRow_975 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_976 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 976 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_976_bind : case9MRow_976 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 976 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_976_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 976 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_976_ok : checkLimbsB 32 4294967296 1009 1919 976 0 (spComb 0 case9MRow_976 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_977 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 977 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_977_bind : case9MRow_977 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 977 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_977_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 977 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_977_ok : checkLimbsB 32 4294967296 1009 1919 977 0 (spComb 0 case9MRow_977 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_978 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 978 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_978_bind : case9MRow_978 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 978 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_978_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 978 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_978_ok : checkLimbsB 32 4294967296 1009 1919 978 0 (spComb 0 case9MRow_978 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_979 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 979 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_979_bind : case9MRow_979 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 979 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_979_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 979 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_979_ok : checkLimbsB 32 4294967296 1009 1919 979 0 (spComb 0 case9MRow_979 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_980 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 980 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_980_bind : case9MRow_980 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 980 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_980_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 980 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_980_ok : checkLimbsB 32 4294967296 1009 1919 980 0 (spComb 0 case9MRow_980 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_981 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 981 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_981_bind : case9MRow_981 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 981 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_981_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 981 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_981_ok : checkLimbsB 32 4294967296 1009 1919 981 0 (spComb 0 case9MRow_981 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_982 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 982 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_982_bind : case9MRow_982 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 982 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_982_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 982 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_982_ok : checkLimbsB 32 4294967296 1009 1919 982 0 (spComb 0 case9MRow_982 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_983 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 983 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_983_bind : case9MRow_983 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 983 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_983_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 983 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_983_ok : checkLimbsB 32 4294967296 1009 1919 983 0 (spComb 0 case9MRow_983 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_984 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 984 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_984_bind : case9MRow_984 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 984 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_984_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 984 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_984_ok : checkLimbsB 32 4294967296 1009 1919 984 0 (spComb 0 case9MRow_984 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_985 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 985 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_985_bind : case9MRow_985 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 985 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_985_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 985 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_985_ok : checkLimbsB 32 4294967296 1009 1919 985 0 (spComb 0 case9MRow_985 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_986 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 986 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_986_bind : case9MRow_986 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 986 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_986_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 986 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_986_ok : checkLimbsB 32 4294967296 1009 1919 986 0 (spComb 0 case9MRow_986 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_987 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 987 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_987_bind : case9MRow_987 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 987 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_987_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 987 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_987_ok : checkLimbsB 32 4294967296 1009 1919 987 0 (spComb 0 case9MRow_987 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_988 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 988 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_988_bind : case9MRow_988 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 988 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_988_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 988 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_988_ok : checkLimbsB 32 4294967296 1009 1919 988 0 (spComb 0 case9MRow_988 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_989 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 989 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_989_bind : case9MRow_989 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 989 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_989_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 989 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_989_ok : checkLimbsB 32 4294967296 1009 1919 989 0 (spComb 0 case9MRow_989 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_990 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 990 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_990_bind : case9MRow_990 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 990 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_990_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 990 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_990_ok : checkLimbsB 32 4294967296 1009 1919 990 0 (spComb 0 case9MRow_990 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_991 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 991 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_991_bind : case9MRow_991 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 991 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_991_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 991 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_991_ok : checkLimbsB 32 4294967296 1009 1919 991 0 (spComb 0 case9MRow_991 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
