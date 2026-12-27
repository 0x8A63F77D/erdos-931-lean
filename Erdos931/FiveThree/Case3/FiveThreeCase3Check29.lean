module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_980 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 980 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_980_bind : case3MRow_980 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 980 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_980_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 980 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_980_ok : checkLimbsB 32 4294967296 1009 1649 980 0 (spComb 0 case3MRow_980 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_981 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 981 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_981_bind : case3MRow_981 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 981 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_981_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 981 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_981_ok : checkLimbsB 32 4294967296 1009 1649 981 0 (spComb 0 case3MRow_981 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_982 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 982 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_982_bind : case3MRow_982 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 982 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_982_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 982 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_982_ok : checkLimbsB 32 4294967296 1009 1649 982 0 (spComb 0 case3MRow_982 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_983 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 983 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_983_bind : case3MRow_983 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 983 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_983_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 983 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_983_ok : checkLimbsB 32 4294967296 1009 1649 983 0 (spComb 0 case3MRow_983 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_984 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 984 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_984_bind : case3MRow_984 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 984 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_984_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 984 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_984_ok : checkLimbsB 32 4294967296 1009 1649 984 0 (spComb 0 case3MRow_984 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_985 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 985 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_985_bind : case3MRow_985 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 985 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_985_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 985 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_985_ok : checkLimbsB 32 4294967296 1009 1649 985 0 (spComb 0 case3MRow_985 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_986 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 986 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_986_bind : case3MRow_986 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 986 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_986_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 986 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_986_ok : checkLimbsB 32 4294967296 1009 1649 986 0 (spComb 0 case3MRow_986 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_987 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 987 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_987_bind : case3MRow_987 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 987 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_987_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 987 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_987_ok : checkLimbsB 32 4294967296 1009 1649 987 0 (spComb 0 case3MRow_987 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_988 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 988 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_988_bind : case3MRow_988 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 988 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_988_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 988 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_988_ok : checkLimbsB 32 4294967296 1009 1649 988 0 (spComb 0 case3MRow_988 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_989 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 989 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_989_bind : case3MRow_989 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 989 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_989_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 989 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_989_ok : checkLimbsB 32 4294967296 1009 1649 989 0 (spComb 0 case3MRow_989 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_990 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 990 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_990_bind : case3MRow_990 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 990 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_990_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 990 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_990_ok : checkLimbsB 32 4294967296 1009 1649 990 0 (spComb 0 case3MRow_990 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_991 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 991 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_991_bind : case3MRow_991 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 991 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_991_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 991 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_991_ok : checkLimbsB 32 4294967296 1009 1649 991 0 (spComb 0 case3MRow_991 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_992 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 992 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_992_bind : case3MRow_992 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 992 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_992_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 992 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_992_ok : checkLimbsB 32 4294967296 1009 1649 992 0 (spComb 0 case3MRow_992 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_993 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 993 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_993_bind : case3MRow_993 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 993 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_993_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 993 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_993_ok : checkLimbsB 32 4294967296 1009 1649 993 0 (spComb 0 case3MRow_993 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_994 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 994 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_994_bind : case3MRow_994 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 994 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_994_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 994 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_994_ok : checkLimbsB 32 4294967296 1009 1649 994 0 (spComb 0 case3MRow_994 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_995 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 995 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_995_bind : case3MRow_995 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 995 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_995_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 995 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_995_ok : checkLimbsB 32 4294967296 1009 1649 995 0 (spComb 0 case3MRow_995 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_996 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 996 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_996_bind : case3MRow_996 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 996 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_996_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 996 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_996_ok : checkLimbsB 32 4294967296 1009 1649 996 0 (spComb 0 case3MRow_996 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_997 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 997 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_997_bind : case3MRow_997 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 997 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_997_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 997 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_997_ok : checkLimbsB 32 4294967296 1009 1649 997 0 (spComb 0 case3MRow_997 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_998 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 998 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_998_bind : case3MRow_998 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 998 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_998_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 998 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_998_ok : checkLimbsB 32 4294967296 1009 1649 998 0 (spComb 0 case3MRow_998 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_999 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 999 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_999_bind : case3MRow_999 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 999 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_999_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 999 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_999_ok : checkLimbsB 32 4294967296 1009 1649 999 0 (spComb 0 case3MRow_999 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1000 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1000 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1000_bind : case3MRow_1000 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1000 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1000_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1000 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1000_ok : checkLimbsB 32 4294967296 1009 1649 1000 0 (spComb 0 case3MRow_1000 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1001 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1001 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1001_bind : case3MRow_1001 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1001 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1001_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1001 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1001_ok : checkLimbsB 32 4294967296 1009 1649 1001 0 (spComb 0 case3MRow_1001 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1002 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1002 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1002_bind : case3MRow_1002 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1002 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1002_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1002 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1002_ok : checkLimbsB 32 4294967296 1009 1649 1002 0 (spComb 0 case3MRow_1002 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1003 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1003 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1003_bind : case3MRow_1003 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1003 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1003_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1003 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1003_ok : checkLimbsB 32 4294967296 1009 1649 1003 0 (spComb 0 case3MRow_1003 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1004 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1004 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1004_bind : case3MRow_1004 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1004 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1004_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1004 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1004_ok : checkLimbsB 32 4294967296 1009 1649 1004 0 (spComb 0 case3MRow_1004 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1005 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1005 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1005_bind : case3MRow_1005 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1005 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1005_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1005 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1005_ok : checkLimbsB 32 4294967296 1009 1649 1005 0 (spComb 0 case3MRow_1005 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1006 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1006 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1006_bind : case3MRow_1006 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1006 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1006_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1006 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1006_ok : checkLimbsB 32 4294967296 1009 1649 1006 0 (spComb 0 case3MRow_1006 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1007 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1007 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1007_bind : case3MRow_1007 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1007 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1007_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1007 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1007_ok : checkLimbsB 32 4294967296 1009 1649 1007 0 (spComb 0 case3MRow_1007 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1008 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1008 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1008_bind : case3MRow_1008 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1008 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1008_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1008 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1008_ok : checkLimbsB 32 4294967296 1009 1649 1008 0 (spComb 0 case3MRow_1008 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1009 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1009 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1009_bind : case3MRow_1009 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1009 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1009_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1009 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1009_ok : checkLimbsB 32 4294967296 1009 1649 1009 0 (spComb 0 case3MRow_1009 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1010 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1010 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1010_bind : case3MRow_1010 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1010 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1010_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1010 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1010_ok : checkLimbsB 32 4294967296 1009 1649 1010 0 (spComb 0 case3MRow_1010 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1011 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1011 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1011_bind : case3MRow_1011 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1011 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1011_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1011 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1011_ok : checkLimbsB 32 4294967296 1009 1649 1011 0 (spComb 0 case3MRow_1011 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1012 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1012 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1012_bind : case3MRow_1012 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1012 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1012_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1012 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1012_ok : checkLimbsB 32 4294967296 1009 1649 1012 0 (spComb 0 case3MRow_1012 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1013 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1013 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1013_bind : case3MRow_1013 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1013 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1013_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1013 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1013_ok : checkLimbsB 32 4294967296 1009 1649 1013 0 (spComb 0 case3MRow_1013 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1014 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1014 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1014_bind : case3MRow_1014 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1014 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1014_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1014 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1014_ok : checkLimbsB 32 4294967296 1009 1649 1014 0 (spComb 0 case3MRow_1014 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1015 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1015 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1015_bind : case3MRow_1015 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1015 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1015_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1015 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1015_ok : checkLimbsB 32 4294967296 1009 1649 1015 0 (spComb 0 case3MRow_1015 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1016 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1016 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1016_bind : case3MRow_1016 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1016 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1016_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1016 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1016_ok : checkLimbsB 32 4294967296 1009 1649 1016 0 (spComb 0 case3MRow_1016 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1017 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1017 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1017_bind : case3MRow_1017 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1017 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1017_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1017 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1017_ok : checkLimbsB 32 4294967296 1009 1649 1017 0 (spComb 0 case3MRow_1017 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1018 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1018 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1018_bind : case3MRow_1018 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1018 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1018_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1018 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1018_ok : checkLimbsB 32 4294967296 1009 1649 1018 0 (spComb 0 case3MRow_1018 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1019 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1019 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1019_bind : case3MRow_1019 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1019 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1019_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1019 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1019_ok : checkLimbsB 32 4294967296 1009 1649 1019 0 (spComb 0 case3MRow_1019 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1020 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1020 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1020_bind : case3MRow_1020 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1020 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1020_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1020 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1020_ok : checkLimbsB 32 4294967296 1009 1649 1020 0 (spComb 0 case3MRow_1020 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1021 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1021 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1021_bind : case3MRow_1021 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1021 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1021_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1021 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1021_ok : checkLimbsB 32 4294967296 1009 1649 1021 0 (spComb 0 case3MRow_1021 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1022 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1022 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1022_bind : case3MRow_1022 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1022 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1022_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1022 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1022_ok : checkLimbsB 32 4294967296 1009 1649 1022 0 (spComb 0 case3MRow_1022 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1023 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1023 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1023_bind : case3MRow_1023 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1023 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1023_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1023 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1023_ok : checkLimbsB 32 4294967296 1009 1649 1023 0 (spComb 0 case3MRow_1023 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1024 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1024 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1024_bind : case3MRow_1024 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1024 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1024_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1024 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1024_ok : checkLimbsB 32 4294967296 1009 1649 1024 0 (spComb 0 case3MRow_1024 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_29 : List (List ℕ) := [
  case3MRow_980, case3MRow_981, case3MRow_982, case3MRow_983, case3MRow_984, case3MRow_985, case3MRow_986, case3MRow_987,
  case3MRow_988, case3MRow_989, case3MRow_990, case3MRow_991, case3MRow_992, case3MRow_993, case3MRow_994, case3MRow_995,
  case3MRow_996, case3MRow_997, case3MRow_998, case3MRow_999, case3MRow_1000, case3MRow_1001, case3MRow_1002, case3MRow_1003,
  case3MRow_1004, case3MRow_1005, case3MRow_1006, case3MRow_1007, case3MRow_1008, case3MRow_1009, case3MRow_1010, case3MRow_1011,
  case3MRow_1012, case3MRow_1013, case3MRow_1014, case3MRow_1015, case3MRow_1016, case3MRow_1017, case3MRow_1018, case3MRow_1019,
  case3MRow_1020, case3MRow_1021, case3MRow_1022, case3MRow_1023, case3MRow_1024
]
theorem case3MRows_29_len : case3MRows_29.length = 45 := by simp only [case3MRows_29, List.length_cons, List.length_nil]

theorem case3NBound_c29 (i : ℕ) (h1 : 980 ≤ i) (h2 : i < 1025) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1002
    (Packed53.rangeSplit 991
      (Packed53.rangeSplit 985
        (Packed53.rangeSplit 982
          (Packed53.rangeSplit 981
            (Packed53.rangeOne case3NBound_980_ok)
            (Packed53.rangeOne case3NBound_981_ok))
          (Packed53.rangeSplit 983
            (Packed53.rangeOne case3NBound_982_ok)
            (Packed53.rangeSplit 984
              (Packed53.rangeOne case3NBound_983_ok)
              (Packed53.rangeOne case3NBound_984_ok))))
        (Packed53.rangeSplit 988
          (Packed53.rangeSplit 986
            (Packed53.rangeOne case3NBound_985_ok)
            (Packed53.rangeSplit 987
              (Packed53.rangeOne case3NBound_986_ok)
              (Packed53.rangeOne case3NBound_987_ok)))
          (Packed53.rangeSplit 989
            (Packed53.rangeOne case3NBound_988_ok)
            (Packed53.rangeSplit 990
              (Packed53.rangeOne case3NBound_989_ok)
              (Packed53.rangeOne case3NBound_990_ok)))))
      (Packed53.rangeSplit 996
        (Packed53.rangeSplit 993
          (Packed53.rangeSplit 992
            (Packed53.rangeOne case3NBound_991_ok)
            (Packed53.rangeOne case3NBound_992_ok))
          (Packed53.rangeSplit 994
            (Packed53.rangeOne case3NBound_993_ok)
            (Packed53.rangeSplit 995
              (Packed53.rangeOne case3NBound_994_ok)
              (Packed53.rangeOne case3NBound_995_ok))))
        (Packed53.rangeSplit 999
          (Packed53.rangeSplit 997
            (Packed53.rangeOne case3NBound_996_ok)
            (Packed53.rangeSplit 998
              (Packed53.rangeOne case3NBound_997_ok)
              (Packed53.rangeOne case3NBound_998_ok)))
          (Packed53.rangeSplit 1000
            (Packed53.rangeOne case3NBound_999_ok)
            (Packed53.rangeSplit 1001
              (Packed53.rangeOne case3NBound_1000_ok)
              (Packed53.rangeOne case3NBound_1001_ok))))))
    (Packed53.rangeSplit 1013
      (Packed53.rangeSplit 1007
        (Packed53.rangeSplit 1004
          (Packed53.rangeSplit 1003
            (Packed53.rangeOne case3NBound_1002_ok)
            (Packed53.rangeOne case3NBound_1003_ok))
          (Packed53.rangeSplit 1005
            (Packed53.rangeOne case3NBound_1004_ok)
            (Packed53.rangeSplit 1006
              (Packed53.rangeOne case3NBound_1005_ok)
              (Packed53.rangeOne case3NBound_1006_ok))))
        (Packed53.rangeSplit 1010
          (Packed53.rangeSplit 1008
            (Packed53.rangeOne case3NBound_1007_ok)
            (Packed53.rangeSplit 1009
              (Packed53.rangeOne case3NBound_1008_ok)
              (Packed53.rangeOne case3NBound_1009_ok)))
          (Packed53.rangeSplit 1011
            (Packed53.rangeOne case3NBound_1010_ok)
            (Packed53.rangeSplit 1012
              (Packed53.rangeOne case3NBound_1011_ok)
              (Packed53.rangeOne case3NBound_1012_ok)))))
      (Packed53.rangeSplit 1019
        (Packed53.rangeSplit 1016
          (Packed53.rangeSplit 1014
            (Packed53.rangeOne case3NBound_1013_ok)
            (Packed53.rangeSplit 1015
              (Packed53.rangeOne case3NBound_1014_ok)
              (Packed53.rangeOne case3NBound_1015_ok)))
          (Packed53.rangeSplit 1017
            (Packed53.rangeOne case3NBound_1016_ok)
            (Packed53.rangeSplit 1018
              (Packed53.rangeOne case3NBound_1017_ok)
              (Packed53.rangeOne case3NBound_1018_ok))))
        (Packed53.rangeSplit 1022
          (Packed53.rangeSplit 1020
            (Packed53.rangeOne case3NBound_1019_ok)
            (Packed53.rangeSplit 1021
              (Packed53.rangeOne case3NBound_1020_ok)
              (Packed53.rangeOne case3NBound_1021_ok)))
          (Packed53.rangeSplit 1023
            (Packed53.rangeOne case3NBound_1022_ok)
            (Packed53.rangeSplit 1024
              (Packed53.rangeOne case3NBound_1023_ok)
              (Packed53.rangeOne case3NBound_1024_ok)))))))

theorem case3MRow_bind_c29 (i : ℕ) (h1 : 980 ≤ i) (h2 : i < 1025) :
    case3MRows_29.getD (i - 980) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1002
    (Packed53.rangeSplit 991
      (Packed53.rangeSplit 985
        (Packed53.rangeSplit 982
          (Packed53.rangeSplit 981
            (Packed53.rangeOne case3MRow_980_bind)
            (Packed53.rangeOne case3MRow_981_bind))
          (Packed53.rangeSplit 983
            (Packed53.rangeOne case3MRow_982_bind)
            (Packed53.rangeSplit 984
              (Packed53.rangeOne case3MRow_983_bind)
              (Packed53.rangeOne case3MRow_984_bind))))
        (Packed53.rangeSplit 988
          (Packed53.rangeSplit 986
            (Packed53.rangeOne case3MRow_985_bind)
            (Packed53.rangeSplit 987
              (Packed53.rangeOne case3MRow_986_bind)
              (Packed53.rangeOne case3MRow_987_bind)))
          (Packed53.rangeSplit 989
            (Packed53.rangeOne case3MRow_988_bind)
            (Packed53.rangeSplit 990
              (Packed53.rangeOne case3MRow_989_bind)
              (Packed53.rangeOne case3MRow_990_bind)))))
      (Packed53.rangeSplit 996
        (Packed53.rangeSplit 993
          (Packed53.rangeSplit 992
            (Packed53.rangeOne case3MRow_991_bind)
            (Packed53.rangeOne case3MRow_992_bind))
          (Packed53.rangeSplit 994
            (Packed53.rangeOne case3MRow_993_bind)
            (Packed53.rangeSplit 995
              (Packed53.rangeOne case3MRow_994_bind)
              (Packed53.rangeOne case3MRow_995_bind))))
        (Packed53.rangeSplit 999
          (Packed53.rangeSplit 997
            (Packed53.rangeOne case3MRow_996_bind)
            (Packed53.rangeSplit 998
              (Packed53.rangeOne case3MRow_997_bind)
              (Packed53.rangeOne case3MRow_998_bind)))
          (Packed53.rangeSplit 1000
            (Packed53.rangeOne case3MRow_999_bind)
            (Packed53.rangeSplit 1001
              (Packed53.rangeOne case3MRow_1000_bind)
              (Packed53.rangeOne case3MRow_1001_bind))))))
    (Packed53.rangeSplit 1013
      (Packed53.rangeSplit 1007
        (Packed53.rangeSplit 1004
          (Packed53.rangeSplit 1003
            (Packed53.rangeOne case3MRow_1002_bind)
            (Packed53.rangeOne case3MRow_1003_bind))
          (Packed53.rangeSplit 1005
            (Packed53.rangeOne case3MRow_1004_bind)
            (Packed53.rangeSplit 1006
              (Packed53.rangeOne case3MRow_1005_bind)
              (Packed53.rangeOne case3MRow_1006_bind))))
        (Packed53.rangeSplit 1010
          (Packed53.rangeSplit 1008
            (Packed53.rangeOne case3MRow_1007_bind)
            (Packed53.rangeSplit 1009
              (Packed53.rangeOne case3MRow_1008_bind)
              (Packed53.rangeOne case3MRow_1009_bind)))
          (Packed53.rangeSplit 1011
            (Packed53.rangeOne case3MRow_1010_bind)
            (Packed53.rangeSplit 1012
              (Packed53.rangeOne case3MRow_1011_bind)
              (Packed53.rangeOne case3MRow_1012_bind)))))
      (Packed53.rangeSplit 1019
        (Packed53.rangeSplit 1016
          (Packed53.rangeSplit 1014
            (Packed53.rangeOne case3MRow_1013_bind)
            (Packed53.rangeSplit 1015
              (Packed53.rangeOne case3MRow_1014_bind)
              (Packed53.rangeOne case3MRow_1015_bind)))
          (Packed53.rangeSplit 1017
            (Packed53.rangeOne case3MRow_1016_bind)
            (Packed53.rangeSplit 1018
              (Packed53.rangeOne case3MRow_1017_bind)
              (Packed53.rangeOne case3MRow_1018_bind))))
        (Packed53.rangeSplit 1022
          (Packed53.rangeSplit 1020
            (Packed53.rangeOne case3MRow_1019_bind)
            (Packed53.rangeSplit 1021
              (Packed53.rangeOne case3MRow_1020_bind)
              (Packed53.rangeOne case3MRow_1021_bind)))
          (Packed53.rangeSplit 1023
            (Packed53.rangeOne case3MRow_1022_bind)
            (Packed53.rangeSplit 1024
              (Packed53.rangeOne case3MRow_1023_bind)
              (Packed53.rangeOne case3MRow_1024_bind)))))))

theorem case3Row_ok_c29 (i : ℕ) (h1 : 980 ≤ i) (h2 : i < 1025) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_29.getD (i - 980) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1002
    (Packed53.rangeSplit 991
      (Packed53.rangeSplit 985
        (Packed53.rangeSplit 982
          (Packed53.rangeSplit 981
            (Packed53.rangeOne case3Row_980_ok)
            (Packed53.rangeOne case3Row_981_ok))
          (Packed53.rangeSplit 983
            (Packed53.rangeOne case3Row_982_ok)
            (Packed53.rangeSplit 984
              (Packed53.rangeOne case3Row_983_ok)
              (Packed53.rangeOne case3Row_984_ok))))
        (Packed53.rangeSplit 988
          (Packed53.rangeSplit 986
            (Packed53.rangeOne case3Row_985_ok)
            (Packed53.rangeSplit 987
              (Packed53.rangeOne case3Row_986_ok)
              (Packed53.rangeOne case3Row_987_ok)))
          (Packed53.rangeSplit 989
            (Packed53.rangeOne case3Row_988_ok)
            (Packed53.rangeSplit 990
              (Packed53.rangeOne case3Row_989_ok)
              (Packed53.rangeOne case3Row_990_ok)))))
      (Packed53.rangeSplit 996
        (Packed53.rangeSplit 993
          (Packed53.rangeSplit 992
            (Packed53.rangeOne case3Row_991_ok)
            (Packed53.rangeOne case3Row_992_ok))
          (Packed53.rangeSplit 994
            (Packed53.rangeOne case3Row_993_ok)
            (Packed53.rangeSplit 995
              (Packed53.rangeOne case3Row_994_ok)
              (Packed53.rangeOne case3Row_995_ok))))
        (Packed53.rangeSplit 999
          (Packed53.rangeSplit 997
            (Packed53.rangeOne case3Row_996_ok)
            (Packed53.rangeSplit 998
              (Packed53.rangeOne case3Row_997_ok)
              (Packed53.rangeOne case3Row_998_ok)))
          (Packed53.rangeSplit 1000
            (Packed53.rangeOne case3Row_999_ok)
            (Packed53.rangeSplit 1001
              (Packed53.rangeOne case3Row_1000_ok)
              (Packed53.rangeOne case3Row_1001_ok))))))
    (Packed53.rangeSplit 1013
      (Packed53.rangeSplit 1007
        (Packed53.rangeSplit 1004
          (Packed53.rangeSplit 1003
            (Packed53.rangeOne case3Row_1002_ok)
            (Packed53.rangeOne case3Row_1003_ok))
          (Packed53.rangeSplit 1005
            (Packed53.rangeOne case3Row_1004_ok)
            (Packed53.rangeSplit 1006
              (Packed53.rangeOne case3Row_1005_ok)
              (Packed53.rangeOne case3Row_1006_ok))))
        (Packed53.rangeSplit 1010
          (Packed53.rangeSplit 1008
            (Packed53.rangeOne case3Row_1007_ok)
            (Packed53.rangeSplit 1009
              (Packed53.rangeOne case3Row_1008_ok)
              (Packed53.rangeOne case3Row_1009_ok)))
          (Packed53.rangeSplit 1011
            (Packed53.rangeOne case3Row_1010_ok)
            (Packed53.rangeSplit 1012
              (Packed53.rangeOne case3Row_1011_ok)
              (Packed53.rangeOne case3Row_1012_ok)))))
      (Packed53.rangeSplit 1019
        (Packed53.rangeSplit 1016
          (Packed53.rangeSplit 1014
            (Packed53.rangeOne case3Row_1013_ok)
            (Packed53.rangeSplit 1015
              (Packed53.rangeOne case3Row_1014_ok)
              (Packed53.rangeOne case3Row_1015_ok)))
          (Packed53.rangeSplit 1017
            (Packed53.rangeOne case3Row_1016_ok)
            (Packed53.rangeSplit 1018
              (Packed53.rangeOne case3Row_1017_ok)
              (Packed53.rangeOne case3Row_1018_ok))))
        (Packed53.rangeSplit 1022
          (Packed53.rangeSplit 1020
            (Packed53.rangeOne case3Row_1019_ok)
            (Packed53.rangeSplit 1021
              (Packed53.rangeOne case3Row_1020_ok)
              (Packed53.rangeOne case3Row_1021_ok)))
          (Packed53.rangeSplit 1023
            (Packed53.rangeOne case3Row_1022_ok)
            (Packed53.rangeSplit 1024
              (Packed53.rangeOne case3Row_1023_ok)
              (Packed53.rangeOne case3Row_1024_ok)))))))

end Conjectures.Erdos.P931
