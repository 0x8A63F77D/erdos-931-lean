module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_992 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 992 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_992_bind : case9MRow_992 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 992 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_992_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 992 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_992_ok : checkLimbsB 32 4294967296 1009 1919 992 0 (spComb 0 case9MRow_992 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_993 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 993 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_993_bind : case9MRow_993 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 993 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_993_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 993 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_993_ok : checkLimbsB 32 4294967296 1009 1919 993 0 (spComb 0 case9MRow_993 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_994 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 994 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_994_bind : case9MRow_994 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 994 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_994_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 994 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_994_ok : checkLimbsB 32 4294967296 1009 1919 994 0 (spComb 0 case9MRow_994 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_995 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 995 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_995_bind : case9MRow_995 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 995 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_995_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 995 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_995_ok : checkLimbsB 32 4294967296 1009 1919 995 0 (spComb 0 case9MRow_995 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_996 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 996 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_996_bind : case9MRow_996 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 996 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_996_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 996 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_996_ok : checkLimbsB 32 4294967296 1009 1919 996 0 (spComb 0 case9MRow_996 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_997 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 997 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_997_bind : case9MRow_997 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 997 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_997_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 997 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_997_ok : checkLimbsB 32 4294967296 1009 1919 997 0 (spComb 0 case9MRow_997 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_998 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 998 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_998_bind : case9MRow_998 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 998 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_998_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 998 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_998_ok : checkLimbsB 32 4294967296 1009 1919 998 0 (spComb 0 case9MRow_998 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_999 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 999 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_999_bind : case9MRow_999 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 999 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_999_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 999 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_999_ok : checkLimbsB 32 4294967296 1009 1919 999 0 (spComb 0 case9MRow_999 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1000 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1000 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1000_bind : case9MRow_1000 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1000 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1000_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1000 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1000_ok : checkLimbsB 32 4294967296 1009 1919 1000 0 (spComb 0 case9MRow_1000 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1001 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1001 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1001_bind : case9MRow_1001 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1001 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1001_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1001 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1001_ok : checkLimbsB 32 4294967296 1009 1919 1001 0 (spComb 0 case9MRow_1001 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1002 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1002 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1002_bind : case9MRow_1002 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1002 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1002_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1002 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1002_ok : checkLimbsB 32 4294967296 1009 1919 1002 0 (spComb 0 case9MRow_1002 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1003 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1003 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1003_bind : case9MRow_1003 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1003 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1003_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1003 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1003_ok : checkLimbsB 32 4294967296 1009 1919 1003 0 (spComb 0 case9MRow_1003 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1004 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1004 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1004_bind : case9MRow_1004 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1004 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1004_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1004 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1004_ok : checkLimbsB 32 4294967296 1009 1919 1004 0 (spComb 0 case9MRow_1004 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1005 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1005 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1005_bind : case9MRow_1005 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1005 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1005_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1005 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1005_ok : checkLimbsB 32 4294967296 1009 1919 1005 0 (spComb 0 case9MRow_1005 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1006 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1006 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1006_bind : case9MRow_1006 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1006 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1006_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1006 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1006_ok : checkLimbsB 32 4294967296 1009 1919 1006 0 (spComb 0 case9MRow_1006 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1007 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1007 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1007_bind : case9MRow_1007 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1007 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1007_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1007 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1007_ok : checkLimbsB 32 4294967296 1009 1919 1007 0 (spComb 0 case9MRow_1007 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1008 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1008 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1008_bind : case9MRow_1008 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1008 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1008_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1008 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1008_ok : checkLimbsB 32 4294967296 1009 1919 1008 0 (spComb 0 case9MRow_1008 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1009 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1009 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1009_bind : case9MRow_1009 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1009 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1009_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1009 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1009_ok : checkLimbsB 32 4294967296 1009 1919 1009 0 (spComb 0 case9MRow_1009 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1010 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1010 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1010_bind : case9MRow_1010 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1010 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1010_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1010 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1010_ok : checkLimbsB 32 4294967296 1009 1919 1010 0 (spComb 0 case9MRow_1010 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1011 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1011 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1011_bind : case9MRow_1011 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1011 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1011_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1011 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1011_ok : checkLimbsB 32 4294967296 1009 1919 1011 0 (spComb 0 case9MRow_1011 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1012 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1012 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1012_bind : case9MRow_1012 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1012 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1012_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1012 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1012_ok : checkLimbsB 32 4294967296 1009 1919 1012 0 (spComb 0 case9MRow_1012 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1013 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1013 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1013_bind : case9MRow_1013 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1013 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1013_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1013 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1013_ok : checkLimbsB 32 4294967296 1009 1919 1013 0 (spComb 0 case9MRow_1013 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
