module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_978 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 978 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_978_bind : case4MRow_978 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 978 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_978_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 978 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_978_ok : checkLimbsB 32 4294967296 1009 1664 978 0 (spComb 0 case4MRow_978 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_979 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 979 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_979_bind : case4MRow_979 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 979 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_979_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 979 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_979_ok : checkLimbsB 32 4294967296 1009 1664 979 0 (spComb 0 case4MRow_979 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_980 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 980 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_980_bind : case4MRow_980 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 980 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_980_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 980 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_980_ok : checkLimbsB 32 4294967296 1009 1664 980 0 (spComb 0 case4MRow_980 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_981 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 981 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_981_bind : case4MRow_981 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 981 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_981_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 981 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_981_ok : checkLimbsB 32 4294967296 1009 1664 981 0 (spComb 0 case4MRow_981 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_982 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 982 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_982_bind : case4MRow_982 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 982 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_982_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 982 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_982_ok : checkLimbsB 32 4294967296 1009 1664 982 0 (spComb 0 case4MRow_982 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_983 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 983 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_983_bind : case4MRow_983 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 983 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_983_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 983 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_983_ok : checkLimbsB 32 4294967296 1009 1664 983 0 (spComb 0 case4MRow_983 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_984 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 984 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_984_bind : case4MRow_984 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 984 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_984_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 984 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_984_ok : checkLimbsB 32 4294967296 1009 1664 984 0 (spComb 0 case4MRow_984 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_985 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 985 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_985_bind : case4MRow_985 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 985 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_985_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 985 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_985_ok : checkLimbsB 32 4294967296 1009 1664 985 0 (spComb 0 case4MRow_985 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_986 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 986 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_986_bind : case4MRow_986 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 986 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_986_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 986 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_986_ok : checkLimbsB 32 4294967296 1009 1664 986 0 (spComb 0 case4MRow_986 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_987 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 987 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_987_bind : case4MRow_987 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 987 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_987_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 987 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_987_ok : checkLimbsB 32 4294967296 1009 1664 987 0 (spComb 0 case4MRow_987 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_988 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 988 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_988_bind : case4MRow_988 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 988 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_988_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 988 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_988_ok : checkLimbsB 32 4294967296 1009 1664 988 0 (spComb 0 case4MRow_988 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_989 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 989 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_989_bind : case4MRow_989 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 989 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_989_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 989 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_989_ok : checkLimbsB 32 4294967296 1009 1664 989 0 (spComb 0 case4MRow_989 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_990 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 990 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_990_bind : case4MRow_990 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 990 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_990_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 990 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_990_ok : checkLimbsB 32 4294967296 1009 1664 990 0 (spComb 0 case4MRow_990 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_991 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 991 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_991_bind : case4MRow_991 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 991 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_991_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 991 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_991_ok : checkLimbsB 32 4294967296 1009 1664 991 0 (spComb 0 case4MRow_991 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_992 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 992 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_992_bind : case4MRow_992 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 992 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_992_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 992 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_992_ok : checkLimbsB 32 4294967296 1009 1664 992 0 (spComb 0 case4MRow_992 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_993 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 993 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_993_bind : case4MRow_993 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 993 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_993_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 993 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_993_ok : checkLimbsB 32 4294967296 1009 1664 993 0 (spComb 0 case4MRow_993 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_994 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 994 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_994_bind : case4MRow_994 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 994 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_994_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 994 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_994_ok : checkLimbsB 32 4294967296 1009 1664 994 0 (spComb 0 case4MRow_994 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_995 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 995 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_995_bind : case4MRow_995 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 995 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_995_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 995 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_995_ok : checkLimbsB 32 4294967296 1009 1664 995 0 (spComb 0 case4MRow_995 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_996 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 996 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_996_bind : case4MRow_996 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 996 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_996_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 996 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_996_ok : checkLimbsB 32 4294967296 1009 1664 996 0 (spComb 0 case4MRow_996 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_997 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 997 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_997_bind : case4MRow_997 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 997 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_997_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 997 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_997_ok : checkLimbsB 32 4294967296 1009 1664 997 0 (spComb 0 case4MRow_997 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_998 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 998 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_998_bind : case4MRow_998 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 998 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_998_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 998 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_998_ok : checkLimbsB 32 4294967296 1009 1664 998 0 (spComb 0 case4MRow_998 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_999 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 999 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_999_bind : case4MRow_999 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 999 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_999_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 999 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_999_ok : checkLimbsB 32 4294967296 1009 1664 999 0 (spComb 0 case4MRow_999 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1000 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1000 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1000_bind : case4MRow_1000 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1000 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1000_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1000 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1000_ok : checkLimbsB 32 4294967296 1009 1664 1000 0 (spComb 0 case4MRow_1000 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1001 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1001 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1001_bind : case4MRow_1001 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1001 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1001_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1001 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1001_ok : checkLimbsB 32 4294967296 1009 1664 1001 0 (spComb 0 case4MRow_1001 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1002 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1002 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1002_bind : case4MRow_1002 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1002 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1002_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1002 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1002_ok : checkLimbsB 32 4294967296 1009 1664 1002 0 (spComb 0 case4MRow_1002 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1003 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1003 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1003_bind : case4MRow_1003 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1003 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1003_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1003 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1003_ok : checkLimbsB 32 4294967296 1009 1664 1003 0 (spComb 0 case4MRow_1003 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1004 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1004 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1004_bind : case4MRow_1004 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1004 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1004_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1004 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1004_ok : checkLimbsB 32 4294967296 1009 1664 1004 0 (spComb 0 case4MRow_1004 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1005 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1005 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1005_bind : case4MRow_1005 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1005 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1005_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1005 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1005_ok : checkLimbsB 32 4294967296 1009 1664 1005 0 (spComb 0 case4MRow_1005 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1006 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1006 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1006_bind : case4MRow_1006 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1006 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1006_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1006 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1006_ok : checkLimbsB 32 4294967296 1009 1664 1006 0 (spComb 0 case4MRow_1006 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1007 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1007 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1007_bind : case4MRow_1007 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1007 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1007_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1007 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1007_ok : checkLimbsB 32 4294967296 1009 1664 1007 0 (spComb 0 case4MRow_1007 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1008 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1008 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1008_bind : case4MRow_1008 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1008 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1008_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1008 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1008_ok : checkLimbsB 32 4294967296 1009 1664 1008 0 (spComb 0 case4MRow_1008 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1009 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1009 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1009_bind : case4MRow_1009 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1009 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1009_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1009 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1009_ok : checkLimbsB 32 4294967296 1009 1664 1009 0 (spComb 0 case4MRow_1009 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1010 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1010 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1010_bind : case4MRow_1010 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1010 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1010_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1010 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1010_ok : checkLimbsB 32 4294967296 1009 1664 1010 0 (spComb 0 case4MRow_1010 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1011 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1011 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1011_bind : case4MRow_1011 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1011 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1011_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1011 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1011_ok : checkLimbsB 32 4294967296 1009 1664 1011 0 (spComb 0 case4MRow_1011 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1012 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1012 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1012_bind : case4MRow_1012 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1012 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1012_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1012 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1012_ok : checkLimbsB 32 4294967296 1009 1664 1012 0 (spComb 0 case4MRow_1012 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1013 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1013 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1013_bind : case4MRow_1013 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1013 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1013_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1013 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1013_ok : checkLimbsB 32 4294967296 1009 1664 1013 0 (spComb 0 case4MRow_1013 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_27 : List (List ℕ) := [
  case4MRow_978, case4MRow_979, case4MRow_980, case4MRow_981, case4MRow_982, case4MRow_983, case4MRow_984, case4MRow_985,
  case4MRow_986, case4MRow_987, case4MRow_988, case4MRow_989, case4MRow_990, case4MRow_991, case4MRow_992, case4MRow_993,
  case4MRow_994, case4MRow_995, case4MRow_996, case4MRow_997, case4MRow_998, case4MRow_999, case4MRow_1000, case4MRow_1001,
  case4MRow_1002, case4MRow_1003, case4MRow_1004, case4MRow_1005, case4MRow_1006, case4MRow_1007, case4MRow_1008, case4MRow_1009,
  case4MRow_1010, case4MRow_1011, case4MRow_1012, case4MRow_1013
]
theorem case4MRows_27_len : case4MRows_27.length = 36 := by simp only [case4MRows_27, List.length_cons, List.length_nil]

theorem case4NBound_c27 (i : ℕ) (h1 : 978 ≤ i) (h2 : i < 1014) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 996
    (Packed53.rangeSplit 987
      (Packed53.rangeSplit 982
        (Packed53.rangeSplit 980
          (Packed53.rangeSplit 979
            (Packed53.rangeOne case4NBound_978_ok)
            (Packed53.rangeOne case4NBound_979_ok))
          (Packed53.rangeSplit 981
            (Packed53.rangeOne case4NBound_980_ok)
            (Packed53.rangeOne case4NBound_981_ok)))
        (Packed53.rangeSplit 984
          (Packed53.rangeSplit 983
            (Packed53.rangeOne case4NBound_982_ok)
            (Packed53.rangeOne case4NBound_983_ok))
          (Packed53.rangeSplit 985
            (Packed53.rangeOne case4NBound_984_ok)
            (Packed53.rangeSplit 986
              (Packed53.rangeOne case4NBound_985_ok)
              (Packed53.rangeOne case4NBound_986_ok)))))
      (Packed53.rangeSplit 991
        (Packed53.rangeSplit 989
          (Packed53.rangeSplit 988
            (Packed53.rangeOne case4NBound_987_ok)
            (Packed53.rangeOne case4NBound_988_ok))
          (Packed53.rangeSplit 990
            (Packed53.rangeOne case4NBound_989_ok)
            (Packed53.rangeOne case4NBound_990_ok)))
        (Packed53.rangeSplit 993
          (Packed53.rangeSplit 992
            (Packed53.rangeOne case4NBound_991_ok)
            (Packed53.rangeOne case4NBound_992_ok))
          (Packed53.rangeSplit 994
            (Packed53.rangeOne case4NBound_993_ok)
            (Packed53.rangeSplit 995
              (Packed53.rangeOne case4NBound_994_ok)
              (Packed53.rangeOne case4NBound_995_ok))))))
    (Packed53.rangeSplit 1005
      (Packed53.rangeSplit 1000
        (Packed53.rangeSplit 998
          (Packed53.rangeSplit 997
            (Packed53.rangeOne case4NBound_996_ok)
            (Packed53.rangeOne case4NBound_997_ok))
          (Packed53.rangeSplit 999
            (Packed53.rangeOne case4NBound_998_ok)
            (Packed53.rangeOne case4NBound_999_ok)))
        (Packed53.rangeSplit 1002
          (Packed53.rangeSplit 1001
            (Packed53.rangeOne case4NBound_1000_ok)
            (Packed53.rangeOne case4NBound_1001_ok))
          (Packed53.rangeSplit 1003
            (Packed53.rangeOne case4NBound_1002_ok)
            (Packed53.rangeSplit 1004
              (Packed53.rangeOne case4NBound_1003_ok)
              (Packed53.rangeOne case4NBound_1004_ok)))))
      (Packed53.rangeSplit 1009
        (Packed53.rangeSplit 1007
          (Packed53.rangeSplit 1006
            (Packed53.rangeOne case4NBound_1005_ok)
            (Packed53.rangeOne case4NBound_1006_ok))
          (Packed53.rangeSplit 1008
            (Packed53.rangeOne case4NBound_1007_ok)
            (Packed53.rangeOne case4NBound_1008_ok)))
        (Packed53.rangeSplit 1011
          (Packed53.rangeSplit 1010
            (Packed53.rangeOne case4NBound_1009_ok)
            (Packed53.rangeOne case4NBound_1010_ok))
          (Packed53.rangeSplit 1012
            (Packed53.rangeOne case4NBound_1011_ok)
            (Packed53.rangeSplit 1013
              (Packed53.rangeOne case4NBound_1012_ok)
              (Packed53.rangeOne case4NBound_1013_ok)))))))

theorem case4MRow_bind_c27 (i : ℕ) (h1 : 978 ≤ i) (h2 : i < 1014) :
    case4MRows_27.getD (i - 978) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 996
    (Packed53.rangeSplit 987
      (Packed53.rangeSplit 982
        (Packed53.rangeSplit 980
          (Packed53.rangeSplit 979
            (Packed53.rangeOne case4MRow_978_bind)
            (Packed53.rangeOne case4MRow_979_bind))
          (Packed53.rangeSplit 981
            (Packed53.rangeOne case4MRow_980_bind)
            (Packed53.rangeOne case4MRow_981_bind)))
        (Packed53.rangeSplit 984
          (Packed53.rangeSplit 983
            (Packed53.rangeOne case4MRow_982_bind)
            (Packed53.rangeOne case4MRow_983_bind))
          (Packed53.rangeSplit 985
            (Packed53.rangeOne case4MRow_984_bind)
            (Packed53.rangeSplit 986
              (Packed53.rangeOne case4MRow_985_bind)
              (Packed53.rangeOne case4MRow_986_bind)))))
      (Packed53.rangeSplit 991
        (Packed53.rangeSplit 989
          (Packed53.rangeSplit 988
            (Packed53.rangeOne case4MRow_987_bind)
            (Packed53.rangeOne case4MRow_988_bind))
          (Packed53.rangeSplit 990
            (Packed53.rangeOne case4MRow_989_bind)
            (Packed53.rangeOne case4MRow_990_bind)))
        (Packed53.rangeSplit 993
          (Packed53.rangeSplit 992
            (Packed53.rangeOne case4MRow_991_bind)
            (Packed53.rangeOne case4MRow_992_bind))
          (Packed53.rangeSplit 994
            (Packed53.rangeOne case4MRow_993_bind)
            (Packed53.rangeSplit 995
              (Packed53.rangeOne case4MRow_994_bind)
              (Packed53.rangeOne case4MRow_995_bind))))))
    (Packed53.rangeSplit 1005
      (Packed53.rangeSplit 1000
        (Packed53.rangeSplit 998
          (Packed53.rangeSplit 997
            (Packed53.rangeOne case4MRow_996_bind)
            (Packed53.rangeOne case4MRow_997_bind))
          (Packed53.rangeSplit 999
            (Packed53.rangeOne case4MRow_998_bind)
            (Packed53.rangeOne case4MRow_999_bind)))
        (Packed53.rangeSplit 1002
          (Packed53.rangeSplit 1001
            (Packed53.rangeOne case4MRow_1000_bind)
            (Packed53.rangeOne case4MRow_1001_bind))
          (Packed53.rangeSplit 1003
            (Packed53.rangeOne case4MRow_1002_bind)
            (Packed53.rangeSplit 1004
              (Packed53.rangeOne case4MRow_1003_bind)
              (Packed53.rangeOne case4MRow_1004_bind)))))
      (Packed53.rangeSplit 1009
        (Packed53.rangeSplit 1007
          (Packed53.rangeSplit 1006
            (Packed53.rangeOne case4MRow_1005_bind)
            (Packed53.rangeOne case4MRow_1006_bind))
          (Packed53.rangeSplit 1008
            (Packed53.rangeOne case4MRow_1007_bind)
            (Packed53.rangeOne case4MRow_1008_bind)))
        (Packed53.rangeSplit 1011
          (Packed53.rangeSplit 1010
            (Packed53.rangeOne case4MRow_1009_bind)
            (Packed53.rangeOne case4MRow_1010_bind))
          (Packed53.rangeSplit 1012
            (Packed53.rangeOne case4MRow_1011_bind)
            (Packed53.rangeSplit 1013
              (Packed53.rangeOne case4MRow_1012_bind)
              (Packed53.rangeOne case4MRow_1013_bind)))))))

theorem case4Row_ok_c27 (i : ℕ) (h1 : 978 ≤ i) (h2 : i < 1014) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_27.getD (i - 978) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 996
    (Packed53.rangeSplit 987
      (Packed53.rangeSplit 982
        (Packed53.rangeSplit 980
          (Packed53.rangeSplit 979
            (Packed53.rangeOne case4Row_978_ok)
            (Packed53.rangeOne case4Row_979_ok))
          (Packed53.rangeSplit 981
            (Packed53.rangeOne case4Row_980_ok)
            (Packed53.rangeOne case4Row_981_ok)))
        (Packed53.rangeSplit 984
          (Packed53.rangeSplit 983
            (Packed53.rangeOne case4Row_982_ok)
            (Packed53.rangeOne case4Row_983_ok))
          (Packed53.rangeSplit 985
            (Packed53.rangeOne case4Row_984_ok)
            (Packed53.rangeSplit 986
              (Packed53.rangeOne case4Row_985_ok)
              (Packed53.rangeOne case4Row_986_ok)))))
      (Packed53.rangeSplit 991
        (Packed53.rangeSplit 989
          (Packed53.rangeSplit 988
            (Packed53.rangeOne case4Row_987_ok)
            (Packed53.rangeOne case4Row_988_ok))
          (Packed53.rangeSplit 990
            (Packed53.rangeOne case4Row_989_ok)
            (Packed53.rangeOne case4Row_990_ok)))
        (Packed53.rangeSplit 993
          (Packed53.rangeSplit 992
            (Packed53.rangeOne case4Row_991_ok)
            (Packed53.rangeOne case4Row_992_ok))
          (Packed53.rangeSplit 994
            (Packed53.rangeOne case4Row_993_ok)
            (Packed53.rangeSplit 995
              (Packed53.rangeOne case4Row_994_ok)
              (Packed53.rangeOne case4Row_995_ok))))))
    (Packed53.rangeSplit 1005
      (Packed53.rangeSplit 1000
        (Packed53.rangeSplit 998
          (Packed53.rangeSplit 997
            (Packed53.rangeOne case4Row_996_ok)
            (Packed53.rangeOne case4Row_997_ok))
          (Packed53.rangeSplit 999
            (Packed53.rangeOne case4Row_998_ok)
            (Packed53.rangeOne case4Row_999_ok)))
        (Packed53.rangeSplit 1002
          (Packed53.rangeSplit 1001
            (Packed53.rangeOne case4Row_1000_ok)
            (Packed53.rangeOne case4Row_1001_ok))
          (Packed53.rangeSplit 1003
            (Packed53.rangeOne case4Row_1002_ok)
            (Packed53.rangeSplit 1004
              (Packed53.rangeOne case4Row_1003_ok)
              (Packed53.rangeOne case4Row_1004_ok)))))
      (Packed53.rangeSplit 1009
        (Packed53.rangeSplit 1007
          (Packed53.rangeSplit 1006
            (Packed53.rangeOne case4Row_1005_ok)
            (Packed53.rangeOne case4Row_1006_ok))
          (Packed53.rangeSplit 1008
            (Packed53.rangeOne case4Row_1007_ok)
            (Packed53.rangeOne case4Row_1008_ok)))
        (Packed53.rangeSplit 1011
          (Packed53.rangeSplit 1010
            (Packed53.rangeOne case4Row_1009_ok)
            (Packed53.rangeOne case4Row_1010_ok))
          (Packed53.rangeSplit 1012
            (Packed53.rangeOne case4Row_1011_ok)
            (Packed53.rangeSplit 1013
              (Packed53.rangeOne case4Row_1012_ok)
              (Packed53.rangeOne case4Row_1013_ok)))))))

end Conjectures.Erdos.P931
