module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_1093 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1093 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1093_bind : case3MRow_1093 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1093 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1093_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1093 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1093_ok : checkLimbsB 32 4294967296 1009 1649 1093 0 (spComb 0 case3MRow_1093 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1094 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1094 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1094_bind : case3MRow_1094 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1094 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1094_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1094 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1094_ok : checkLimbsB 32 4294967296 1009 1649 1094 0 (spComb 0 case3MRow_1094 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1095 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1095 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1095_bind : case3MRow_1095 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1095 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1095_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1095 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1095_ok : checkLimbsB 32 4294967296 1009 1649 1095 0 (spComb 0 case3MRow_1095 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1096 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1096 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1096_bind : case3MRow_1096 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1096 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1096_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1096 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1096_ok : checkLimbsB 32 4294967296 1009 1649 1096 0 (spComb 0 case3MRow_1096 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1097 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1097 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1097_bind : case3MRow_1097 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1097 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1097_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1097 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1097_ok : checkLimbsB 32 4294967296 1009 1649 1097 0 (spComb 0 case3MRow_1097 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1098 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1098 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1098_bind : case3MRow_1098 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1098 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1098_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1098 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1098_ok : checkLimbsB 32 4294967296 1009 1649 1098 0 (spComb 0 case3MRow_1098 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1099 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1099 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1099_bind : case3MRow_1099 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1099 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1099_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1099 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1099_ok : checkLimbsB 32 4294967296 1009 1649 1099 0 (spComb 0 case3MRow_1099 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1100 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1100_bind : case3MRow_1100 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1100_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1100 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1100_ok : checkLimbsB 32 4294967296 1009 1649 1100 0 (spComb 0 case3MRow_1100 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1101 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1101_bind : case3MRow_1101 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1101_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1101 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1101_ok : checkLimbsB 32 4294967296 1009 1649 1101 0 (spComb 0 case3MRow_1101 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1102 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1102_bind : case3MRow_1102 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1102_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1102 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1102_ok : checkLimbsB 32 4294967296 1009 1649 1102 0 (spComb 0 case3MRow_1102 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1103 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1103_bind : case3MRow_1103 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1103_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1103 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1103_ok : checkLimbsB 32 4294967296 1009 1649 1103 0 (spComb 0 case3MRow_1103 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1104 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1104_bind : case3MRow_1104 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1104_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1104 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1104_ok : checkLimbsB 32 4294967296 1009 1649 1104 0 (spComb 0 case3MRow_1104 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1105 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1105_bind : case3MRow_1105 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1105_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1105 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1105_ok : checkLimbsB 32 4294967296 1009 1649 1105 0 (spComb 0 case3MRow_1105 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1106 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1106_bind : case3MRow_1106 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1106_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1106 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1106_ok : checkLimbsB 32 4294967296 1009 1649 1106 0 (spComb 0 case3MRow_1106 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1107 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1107_bind : case3MRow_1107 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1107_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1107 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1107_ok : checkLimbsB 32 4294967296 1009 1649 1107 0 (spComb 0 case3MRow_1107 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1108 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1108_bind : case3MRow_1108 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1108_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1108 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1108_ok : checkLimbsB 32 4294967296 1009 1649 1108 0 (spComb 0 case3MRow_1108 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1109 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1109_bind : case3MRow_1109 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1109_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1109 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1109_ok : checkLimbsB 32 4294967296 1009 1649 1109 0 (spComb 0 case3MRow_1109 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1110 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1110_bind : case3MRow_1110 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1110_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1110 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1110_ok : checkLimbsB 32 4294967296 1009 1649 1110 0 (spComb 0 case3MRow_1110 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1111 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1111_bind : case3MRow_1111 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1111_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1111 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1111_ok : checkLimbsB 32 4294967296 1009 1649 1111 0 (spComb 0 case3MRow_1111 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1112 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1112_bind : case3MRow_1112 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1112_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1112 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1112_ok : checkLimbsB 32 4294967296 1009 1649 1112 0 (spComb 0 case3MRow_1112 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1113 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1113_bind : case3MRow_1113 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1113_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1113 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1113_ok : checkLimbsB 32 4294967296 1009 1649 1113 0 (spComb 0 case3MRow_1113 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1114 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1114_bind : case3MRow_1114 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1114_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1114 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1114_ok : checkLimbsB 32 4294967296 1009 1649 1114 0 (spComb 0 case3MRow_1114 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1115 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1115_bind : case3MRow_1115 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1115_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1115 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1115_ok : checkLimbsB 32 4294967296 1009 1649 1115 0 (spComb 0 case3MRow_1115 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1116 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1116_bind : case3MRow_1116 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1116_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1116 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1116_ok : checkLimbsB 32 4294967296 1009 1649 1116 0 (spComb 0 case3MRow_1116 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1117 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1117_bind : case3MRow_1117 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1117_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1117 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1117_ok : checkLimbsB 32 4294967296 1009 1649 1117 0 (spComb 0 case3MRow_1117 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1118 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1118_bind : case3MRow_1118 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1118_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1118 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1118_ok : checkLimbsB 32 4294967296 1009 1649 1118 0 (spComb 0 case3MRow_1118 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1119 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1119_bind : case3MRow_1119 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1119_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1119 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1119_ok : checkLimbsB 32 4294967296 1009 1649 1119 0 (spComb 0 case3MRow_1119 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1120 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1120_bind : case3MRow_1120 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1120_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1120 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1120_ok : checkLimbsB 32 4294967296 1009 1649 1120 0 (spComb 0 case3MRow_1120 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1121 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1121_bind : case3MRow_1121 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1121_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1121 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1121_ok : checkLimbsB 32 4294967296 1009 1649 1121 0 (spComb 0 case3MRow_1121 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1122 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1122_bind : case3MRow_1122 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1122_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1122 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1122_ok : checkLimbsB 32 4294967296 1009 1649 1122 0 (spComb 0 case3MRow_1122 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1123 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1123_bind : case3MRow_1123 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1123_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1123 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1123_ok : checkLimbsB 32 4294967296 1009 1649 1123 0 (spComb 0 case3MRow_1123 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1124 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1124_bind : case3MRow_1124 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1124_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1124 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1124_ok : checkLimbsB 32 4294967296 1009 1649 1124 0 (spComb 0 case3MRow_1124 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1125 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1125_bind : case3MRow_1125 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1125_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1125 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1125_ok : checkLimbsB 32 4294967296 1009 1649 1125 0 (spComb 0 case3MRow_1125 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1126 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1126_bind : case3MRow_1126 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1126_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1126 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1126_ok : checkLimbsB 32 4294967296 1009 1649 1126 0 (spComb 0 case3MRow_1126 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1127 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1127_bind : case3MRow_1127 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1127_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1127 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1127_ok : checkLimbsB 32 4294967296 1009 1649 1127 0 (spComb 0 case3MRow_1127 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1128 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1128_bind : case3MRow_1128 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1128_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1128 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1128_ok : checkLimbsB 32 4294967296 1009 1649 1128 0 (spComb 0 case3MRow_1128 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1129 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1129_bind : case3MRow_1129 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1129_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1129 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1129_ok : checkLimbsB 32 4294967296 1009 1649 1129 0 (spComb 0 case3MRow_1129 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1130 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1130_bind : case3MRow_1130 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1130_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1130 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1130_ok : checkLimbsB 32 4294967296 1009 1649 1130 0 (spComb 0 case3MRow_1130 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1131 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1131_bind : case3MRow_1131 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1131_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1131 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1131_ok : checkLimbsB 32 4294967296 1009 1649 1131 0 (spComb 0 case3MRow_1131 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1132 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1132_bind : case3MRow_1132 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1132_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1132 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1132_ok : checkLimbsB 32 4294967296 1009 1649 1132 0 (spComb 0 case3MRow_1132 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1133 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1133_bind : case3MRow_1133 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1133_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1133 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1133_ok : checkLimbsB 32 4294967296 1009 1649 1133 0 (spComb 0 case3MRow_1133 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1134 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1134_bind : case3MRow_1134 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1134_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1134 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1134_ok : checkLimbsB 32 4294967296 1009 1649 1134 0 (spComb 0 case3MRow_1134 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1135 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1135_bind : case3MRow_1135 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1135_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1135 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1135_ok : checkLimbsB 32 4294967296 1009 1649 1135 0 (spComb 0 case3MRow_1135 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1136 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1136_bind : case3MRow_1136 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1136_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1136 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1136_ok : checkLimbsB 32 4294967296 1009 1649 1136 0 (spComb 0 case3MRow_1136 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1137 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1137_bind : case3MRow_1137 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1137_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1137 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1137_ok : checkLimbsB 32 4294967296 1009 1649 1137 0 (spComb 0 case3MRow_1137 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_33 : List (List ℕ) := [
  case3MRow_1093, case3MRow_1094, case3MRow_1095, case3MRow_1096, case3MRow_1097, case3MRow_1098, case3MRow_1099, case3MRow_1100,
  case3MRow_1101, case3MRow_1102, case3MRow_1103, case3MRow_1104, case3MRow_1105, case3MRow_1106, case3MRow_1107, case3MRow_1108,
  case3MRow_1109, case3MRow_1110, case3MRow_1111, case3MRow_1112, case3MRow_1113, case3MRow_1114, case3MRow_1115, case3MRow_1116,
  case3MRow_1117, case3MRow_1118, case3MRow_1119, case3MRow_1120, case3MRow_1121, case3MRow_1122, case3MRow_1123, case3MRow_1124,
  case3MRow_1125, case3MRow_1126, case3MRow_1127, case3MRow_1128, case3MRow_1129, case3MRow_1130, case3MRow_1131, case3MRow_1132,
  case3MRow_1133, case3MRow_1134, case3MRow_1135, case3MRow_1136, case3MRow_1137
]
theorem case3MRows_33_len : case3MRows_33.length = 45 := by simp only [case3MRows_33, List.length_cons, List.length_nil]

theorem case3NBound_c33 (i : ℕ) (h1 : 1093 ≤ i) (h2 : i < 1138) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1115
    (Packed53.rangeSplit 1104
      (Packed53.rangeSplit 1098
        (Packed53.rangeSplit 1095
          (Packed53.rangeSplit 1094
            (Packed53.rangeOne case3NBound_1093_ok)
            (Packed53.rangeOne case3NBound_1094_ok))
          (Packed53.rangeSplit 1096
            (Packed53.rangeOne case3NBound_1095_ok)
            (Packed53.rangeSplit 1097
              (Packed53.rangeOne case3NBound_1096_ok)
              (Packed53.rangeOne case3NBound_1097_ok))))
        (Packed53.rangeSplit 1101
          (Packed53.rangeSplit 1099
            (Packed53.rangeOne case3NBound_1098_ok)
            (Packed53.rangeSplit 1100
              (Packed53.rangeOne case3NBound_1099_ok)
              (Packed53.rangeOne case3NBound_1100_ok)))
          (Packed53.rangeSplit 1102
            (Packed53.rangeOne case3NBound_1101_ok)
            (Packed53.rangeSplit 1103
              (Packed53.rangeOne case3NBound_1102_ok)
              (Packed53.rangeOne case3NBound_1103_ok)))))
      (Packed53.rangeSplit 1109
        (Packed53.rangeSplit 1106
          (Packed53.rangeSplit 1105
            (Packed53.rangeOne case3NBound_1104_ok)
            (Packed53.rangeOne case3NBound_1105_ok))
          (Packed53.rangeSplit 1107
            (Packed53.rangeOne case3NBound_1106_ok)
            (Packed53.rangeSplit 1108
              (Packed53.rangeOne case3NBound_1107_ok)
              (Packed53.rangeOne case3NBound_1108_ok))))
        (Packed53.rangeSplit 1112
          (Packed53.rangeSplit 1110
            (Packed53.rangeOne case3NBound_1109_ok)
            (Packed53.rangeSplit 1111
              (Packed53.rangeOne case3NBound_1110_ok)
              (Packed53.rangeOne case3NBound_1111_ok)))
          (Packed53.rangeSplit 1113
            (Packed53.rangeOne case3NBound_1112_ok)
            (Packed53.rangeSplit 1114
              (Packed53.rangeOne case3NBound_1113_ok)
              (Packed53.rangeOne case3NBound_1114_ok))))))
    (Packed53.rangeSplit 1126
      (Packed53.rangeSplit 1120
        (Packed53.rangeSplit 1117
          (Packed53.rangeSplit 1116
            (Packed53.rangeOne case3NBound_1115_ok)
            (Packed53.rangeOne case3NBound_1116_ok))
          (Packed53.rangeSplit 1118
            (Packed53.rangeOne case3NBound_1117_ok)
            (Packed53.rangeSplit 1119
              (Packed53.rangeOne case3NBound_1118_ok)
              (Packed53.rangeOne case3NBound_1119_ok))))
        (Packed53.rangeSplit 1123
          (Packed53.rangeSplit 1121
            (Packed53.rangeOne case3NBound_1120_ok)
            (Packed53.rangeSplit 1122
              (Packed53.rangeOne case3NBound_1121_ok)
              (Packed53.rangeOne case3NBound_1122_ok)))
          (Packed53.rangeSplit 1124
            (Packed53.rangeOne case3NBound_1123_ok)
            (Packed53.rangeSplit 1125
              (Packed53.rangeOne case3NBound_1124_ok)
              (Packed53.rangeOne case3NBound_1125_ok)))))
      (Packed53.rangeSplit 1132
        (Packed53.rangeSplit 1129
          (Packed53.rangeSplit 1127
            (Packed53.rangeOne case3NBound_1126_ok)
            (Packed53.rangeSplit 1128
              (Packed53.rangeOne case3NBound_1127_ok)
              (Packed53.rangeOne case3NBound_1128_ok)))
          (Packed53.rangeSplit 1130
            (Packed53.rangeOne case3NBound_1129_ok)
            (Packed53.rangeSplit 1131
              (Packed53.rangeOne case3NBound_1130_ok)
              (Packed53.rangeOne case3NBound_1131_ok))))
        (Packed53.rangeSplit 1135
          (Packed53.rangeSplit 1133
            (Packed53.rangeOne case3NBound_1132_ok)
            (Packed53.rangeSplit 1134
              (Packed53.rangeOne case3NBound_1133_ok)
              (Packed53.rangeOne case3NBound_1134_ok)))
          (Packed53.rangeSplit 1136
            (Packed53.rangeOne case3NBound_1135_ok)
            (Packed53.rangeSplit 1137
              (Packed53.rangeOne case3NBound_1136_ok)
              (Packed53.rangeOne case3NBound_1137_ok)))))))

theorem case3MRow_bind_c33 (i : ℕ) (h1 : 1093 ≤ i) (h2 : i < 1138) :
    case3MRows_33.getD (i - 1093) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1115
    (Packed53.rangeSplit 1104
      (Packed53.rangeSplit 1098
        (Packed53.rangeSplit 1095
          (Packed53.rangeSplit 1094
            (Packed53.rangeOne case3MRow_1093_bind)
            (Packed53.rangeOne case3MRow_1094_bind))
          (Packed53.rangeSplit 1096
            (Packed53.rangeOne case3MRow_1095_bind)
            (Packed53.rangeSplit 1097
              (Packed53.rangeOne case3MRow_1096_bind)
              (Packed53.rangeOne case3MRow_1097_bind))))
        (Packed53.rangeSplit 1101
          (Packed53.rangeSplit 1099
            (Packed53.rangeOne case3MRow_1098_bind)
            (Packed53.rangeSplit 1100
              (Packed53.rangeOne case3MRow_1099_bind)
              (Packed53.rangeOne case3MRow_1100_bind)))
          (Packed53.rangeSplit 1102
            (Packed53.rangeOne case3MRow_1101_bind)
            (Packed53.rangeSplit 1103
              (Packed53.rangeOne case3MRow_1102_bind)
              (Packed53.rangeOne case3MRow_1103_bind)))))
      (Packed53.rangeSplit 1109
        (Packed53.rangeSplit 1106
          (Packed53.rangeSplit 1105
            (Packed53.rangeOne case3MRow_1104_bind)
            (Packed53.rangeOne case3MRow_1105_bind))
          (Packed53.rangeSplit 1107
            (Packed53.rangeOne case3MRow_1106_bind)
            (Packed53.rangeSplit 1108
              (Packed53.rangeOne case3MRow_1107_bind)
              (Packed53.rangeOne case3MRow_1108_bind))))
        (Packed53.rangeSplit 1112
          (Packed53.rangeSplit 1110
            (Packed53.rangeOne case3MRow_1109_bind)
            (Packed53.rangeSplit 1111
              (Packed53.rangeOne case3MRow_1110_bind)
              (Packed53.rangeOne case3MRow_1111_bind)))
          (Packed53.rangeSplit 1113
            (Packed53.rangeOne case3MRow_1112_bind)
            (Packed53.rangeSplit 1114
              (Packed53.rangeOne case3MRow_1113_bind)
              (Packed53.rangeOne case3MRow_1114_bind))))))
    (Packed53.rangeSplit 1126
      (Packed53.rangeSplit 1120
        (Packed53.rangeSplit 1117
          (Packed53.rangeSplit 1116
            (Packed53.rangeOne case3MRow_1115_bind)
            (Packed53.rangeOne case3MRow_1116_bind))
          (Packed53.rangeSplit 1118
            (Packed53.rangeOne case3MRow_1117_bind)
            (Packed53.rangeSplit 1119
              (Packed53.rangeOne case3MRow_1118_bind)
              (Packed53.rangeOne case3MRow_1119_bind))))
        (Packed53.rangeSplit 1123
          (Packed53.rangeSplit 1121
            (Packed53.rangeOne case3MRow_1120_bind)
            (Packed53.rangeSplit 1122
              (Packed53.rangeOne case3MRow_1121_bind)
              (Packed53.rangeOne case3MRow_1122_bind)))
          (Packed53.rangeSplit 1124
            (Packed53.rangeOne case3MRow_1123_bind)
            (Packed53.rangeSplit 1125
              (Packed53.rangeOne case3MRow_1124_bind)
              (Packed53.rangeOne case3MRow_1125_bind)))))
      (Packed53.rangeSplit 1132
        (Packed53.rangeSplit 1129
          (Packed53.rangeSplit 1127
            (Packed53.rangeOne case3MRow_1126_bind)
            (Packed53.rangeSplit 1128
              (Packed53.rangeOne case3MRow_1127_bind)
              (Packed53.rangeOne case3MRow_1128_bind)))
          (Packed53.rangeSplit 1130
            (Packed53.rangeOne case3MRow_1129_bind)
            (Packed53.rangeSplit 1131
              (Packed53.rangeOne case3MRow_1130_bind)
              (Packed53.rangeOne case3MRow_1131_bind))))
        (Packed53.rangeSplit 1135
          (Packed53.rangeSplit 1133
            (Packed53.rangeOne case3MRow_1132_bind)
            (Packed53.rangeSplit 1134
              (Packed53.rangeOne case3MRow_1133_bind)
              (Packed53.rangeOne case3MRow_1134_bind)))
          (Packed53.rangeSplit 1136
            (Packed53.rangeOne case3MRow_1135_bind)
            (Packed53.rangeSplit 1137
              (Packed53.rangeOne case3MRow_1136_bind)
              (Packed53.rangeOne case3MRow_1137_bind)))))))

theorem case3Row_ok_c33 (i : ℕ) (h1 : 1093 ≤ i) (h2 : i < 1138) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_33.getD (i - 1093) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1115
    (Packed53.rangeSplit 1104
      (Packed53.rangeSplit 1098
        (Packed53.rangeSplit 1095
          (Packed53.rangeSplit 1094
            (Packed53.rangeOne case3Row_1093_ok)
            (Packed53.rangeOne case3Row_1094_ok))
          (Packed53.rangeSplit 1096
            (Packed53.rangeOne case3Row_1095_ok)
            (Packed53.rangeSplit 1097
              (Packed53.rangeOne case3Row_1096_ok)
              (Packed53.rangeOne case3Row_1097_ok))))
        (Packed53.rangeSplit 1101
          (Packed53.rangeSplit 1099
            (Packed53.rangeOne case3Row_1098_ok)
            (Packed53.rangeSplit 1100
              (Packed53.rangeOne case3Row_1099_ok)
              (Packed53.rangeOne case3Row_1100_ok)))
          (Packed53.rangeSplit 1102
            (Packed53.rangeOne case3Row_1101_ok)
            (Packed53.rangeSplit 1103
              (Packed53.rangeOne case3Row_1102_ok)
              (Packed53.rangeOne case3Row_1103_ok)))))
      (Packed53.rangeSplit 1109
        (Packed53.rangeSplit 1106
          (Packed53.rangeSplit 1105
            (Packed53.rangeOne case3Row_1104_ok)
            (Packed53.rangeOne case3Row_1105_ok))
          (Packed53.rangeSplit 1107
            (Packed53.rangeOne case3Row_1106_ok)
            (Packed53.rangeSplit 1108
              (Packed53.rangeOne case3Row_1107_ok)
              (Packed53.rangeOne case3Row_1108_ok))))
        (Packed53.rangeSplit 1112
          (Packed53.rangeSplit 1110
            (Packed53.rangeOne case3Row_1109_ok)
            (Packed53.rangeSplit 1111
              (Packed53.rangeOne case3Row_1110_ok)
              (Packed53.rangeOne case3Row_1111_ok)))
          (Packed53.rangeSplit 1113
            (Packed53.rangeOne case3Row_1112_ok)
            (Packed53.rangeSplit 1114
              (Packed53.rangeOne case3Row_1113_ok)
              (Packed53.rangeOne case3Row_1114_ok))))))
    (Packed53.rangeSplit 1126
      (Packed53.rangeSplit 1120
        (Packed53.rangeSplit 1117
          (Packed53.rangeSplit 1116
            (Packed53.rangeOne case3Row_1115_ok)
            (Packed53.rangeOne case3Row_1116_ok))
          (Packed53.rangeSplit 1118
            (Packed53.rangeOne case3Row_1117_ok)
            (Packed53.rangeSplit 1119
              (Packed53.rangeOne case3Row_1118_ok)
              (Packed53.rangeOne case3Row_1119_ok))))
        (Packed53.rangeSplit 1123
          (Packed53.rangeSplit 1121
            (Packed53.rangeOne case3Row_1120_ok)
            (Packed53.rangeSplit 1122
              (Packed53.rangeOne case3Row_1121_ok)
              (Packed53.rangeOne case3Row_1122_ok)))
          (Packed53.rangeSplit 1124
            (Packed53.rangeOne case3Row_1123_ok)
            (Packed53.rangeSplit 1125
              (Packed53.rangeOne case3Row_1124_ok)
              (Packed53.rangeOne case3Row_1125_ok)))))
      (Packed53.rangeSplit 1132
        (Packed53.rangeSplit 1129
          (Packed53.rangeSplit 1127
            (Packed53.rangeOne case3Row_1126_ok)
            (Packed53.rangeSplit 1128
              (Packed53.rangeOne case3Row_1127_ok)
              (Packed53.rangeOne case3Row_1128_ok)))
          (Packed53.rangeSplit 1130
            (Packed53.rangeOne case3Row_1129_ok)
            (Packed53.rangeSplit 1131
              (Packed53.rangeOne case3Row_1130_ok)
              (Packed53.rangeOne case3Row_1131_ok))))
        (Packed53.rangeSplit 1135
          (Packed53.rangeSplit 1133
            (Packed53.rangeOne case3Row_1132_ok)
            (Packed53.rangeSplit 1134
              (Packed53.rangeOne case3Row_1133_ok)
              (Packed53.rangeOne case3Row_1134_ok)))
          (Packed53.rangeSplit 1136
            (Packed53.rangeOne case3Row_1135_ok)
            (Packed53.rangeSplit 1137
              (Packed53.rangeOne case3Row_1136_ok)
              (Packed53.rangeOne case3Row_1137_ok)))))))

end Conjectures.Erdos.P931
