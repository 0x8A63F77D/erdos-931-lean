module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_1138 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1138_bind : case3MRow_1138 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1138_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1138 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1138_ok : checkLimbsB 32 4294967296 1009 1649 1138 0 (spComb 0 case3MRow_1138 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1139 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1139_bind : case3MRow_1139 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1139_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1139 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1139_ok : checkLimbsB 32 4294967296 1009 1649 1139 0 (spComb 0 case3MRow_1139 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1140 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1140_bind : case3MRow_1140 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1140_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1140 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1140_ok : checkLimbsB 32 4294967296 1009 1649 1140 0 (spComb 0 case3MRow_1140 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1141 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1141_bind : case3MRow_1141 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1141_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1141 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1141_ok : checkLimbsB 32 4294967296 1009 1649 1141 0 (spComb 0 case3MRow_1141 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1142 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1142_bind : case3MRow_1142 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1142_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1142 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1142_ok : checkLimbsB 32 4294967296 1009 1649 1142 0 (spComb 0 case3MRow_1142 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1143 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1143_bind : case3MRow_1143 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1143_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1143 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1143_ok : checkLimbsB 32 4294967296 1009 1649 1143 0 (spComb 0 case3MRow_1143 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1144 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1144_bind : case3MRow_1144 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1144_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1144 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1144_ok : checkLimbsB 32 4294967296 1009 1649 1144 0 (spComb 0 case3MRow_1144 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1145 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1145_bind : case3MRow_1145 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1145_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1145 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1145_ok : checkLimbsB 32 4294967296 1009 1649 1145 0 (spComb 0 case3MRow_1145 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1146 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1146_bind : case3MRow_1146 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1146_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1146 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1146_ok : checkLimbsB 32 4294967296 1009 1649 1146 0 (spComb 0 case3MRow_1146 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1147 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1147_bind : case3MRow_1147 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1147_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1147 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1147_ok : checkLimbsB 32 4294967296 1009 1649 1147 0 (spComb 0 case3MRow_1147 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1148 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1148_bind : case3MRow_1148 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1148_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1148 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1148_ok : checkLimbsB 32 4294967296 1009 1649 1148 0 (spComb 0 case3MRow_1148 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1149 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1149_bind : case3MRow_1149 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1149_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1149 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1149_ok : checkLimbsB 32 4294967296 1009 1649 1149 0 (spComb 0 case3MRow_1149 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1150 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1150_bind : case3MRow_1150 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1150_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1150 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1150_ok : checkLimbsB 32 4294967296 1009 1649 1150 0 (spComb 0 case3MRow_1150 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1151 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1151_bind : case3MRow_1151 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1151_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1151 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1151_ok : checkLimbsB 32 4294967296 1009 1649 1151 0 (spComb 0 case3MRow_1151 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1152 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1152_bind : case3MRow_1152 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1152_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1152 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1152_ok : checkLimbsB 32 4294967296 1009 1649 1152 0 (spComb 0 case3MRow_1152 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1153 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1153_bind : case3MRow_1153 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1153_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1153 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1153_ok : checkLimbsB 32 4294967296 1009 1649 1153 0 (spComb 0 case3MRow_1153 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1154 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1154_bind : case3MRow_1154 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1154_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1154 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1154_ok : checkLimbsB 32 4294967296 1009 1649 1154 0 (spComb 0 case3MRow_1154 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1155 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1155_bind : case3MRow_1155 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1155_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1155 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1155_ok : checkLimbsB 32 4294967296 1009 1649 1155 0 (spComb 0 case3MRow_1155 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1156 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1156_bind : case3MRow_1156 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1156_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1156 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1156_ok : checkLimbsB 32 4294967296 1009 1649 1156 0 (spComb 0 case3MRow_1156 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1157 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1157_bind : case3MRow_1157 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1157_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1157 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1157_ok : checkLimbsB 32 4294967296 1009 1649 1157 0 (spComb 0 case3MRow_1157 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1158 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1158_bind : case3MRow_1158 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1158_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1158 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1158_ok : checkLimbsB 32 4294967296 1009 1649 1158 0 (spComb 0 case3MRow_1158 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1159 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1159_bind : case3MRow_1159 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1159_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1159 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1159_ok : checkLimbsB 32 4294967296 1009 1649 1159 0 (spComb 0 case3MRow_1159 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1160 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1160_bind : case3MRow_1160 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1160_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1160 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1160_ok : checkLimbsB 32 4294967296 1009 1649 1160 0 (spComb 0 case3MRow_1160 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1161 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1161_bind : case3MRow_1161 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1161_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1161 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1161_ok : checkLimbsB 32 4294967296 1009 1649 1161 0 (spComb 0 case3MRow_1161 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1162 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1162_bind : case3MRow_1162 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1162_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1162 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1162_ok : checkLimbsB 32 4294967296 1009 1649 1162 0 (spComb 0 case3MRow_1162 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1163 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1163_bind : case3MRow_1163 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1163_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1163 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1163_ok : checkLimbsB 32 4294967296 1009 1649 1163 0 (spComb 0 case3MRow_1163 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1164 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1164_bind : case3MRow_1164 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1164_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1164 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1164_ok : checkLimbsB 32 4294967296 1009 1649 1164 0 (spComb 0 case3MRow_1164 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1165 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1165_bind : case3MRow_1165 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1165_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1165 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1165_ok : checkLimbsB 32 4294967296 1009 1649 1165 0 (spComb 0 case3MRow_1165 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1166 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1166_bind : case3MRow_1166 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1166_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1166 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1166_ok : checkLimbsB 32 4294967296 1009 1649 1166 0 (spComb 0 case3MRow_1166 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1167 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1167_bind : case3MRow_1167 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1167_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1167 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1167_ok : checkLimbsB 32 4294967296 1009 1649 1167 0 (spComb 0 case3MRow_1167 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1168 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1168_bind : case3MRow_1168 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1168_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1168 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1168_ok : checkLimbsB 32 4294967296 1009 1649 1168 0 (spComb 0 case3MRow_1168 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1169 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1169_bind : case3MRow_1169 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1169_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1169 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1169_ok : checkLimbsB 32 4294967296 1009 1649 1169 0 (spComb 0 case3MRow_1169 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1170 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1170_bind : case3MRow_1170 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1170_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1170 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1170_ok : checkLimbsB 32 4294967296 1009 1649 1170 0 (spComb 0 case3MRow_1170 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1171 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1171_bind : case3MRow_1171 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1171_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1171 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1171_ok : checkLimbsB 32 4294967296 1009 1649 1171 0 (spComb 0 case3MRow_1171 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1172 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1172_bind : case3MRow_1172 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1172_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1172 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1172_ok : checkLimbsB 32 4294967296 1009 1649 1172 0 (spComb 0 case3MRow_1172 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1173 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1173_bind : case3MRow_1173 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1173_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1173 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1173_ok : checkLimbsB 32 4294967296 1009 1649 1173 0 (spComb 0 case3MRow_1173 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1174 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1174_bind : case3MRow_1174 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1174_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1174 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1174_ok : checkLimbsB 32 4294967296 1009 1649 1174 0 (spComb 0 case3MRow_1174 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1175 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1175_bind : case3MRow_1175 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1175_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1175 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1175_ok : checkLimbsB 32 4294967296 1009 1649 1175 0 (spComb 0 case3MRow_1175 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1176 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1176_bind : case3MRow_1176 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1176_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1176 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1176_ok : checkLimbsB 32 4294967296 1009 1649 1176 0 (spComb 0 case3MRow_1176 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1177 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1177_bind : case3MRow_1177 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1177_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1177 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1177_ok : checkLimbsB 32 4294967296 1009 1649 1177 0 (spComb 0 case3MRow_1177 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1178 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1178_bind : case3MRow_1178 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1178_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1178 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1178_ok : checkLimbsB 32 4294967296 1009 1649 1178 0 (spComb 0 case3MRow_1178 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1179 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1179_bind : case3MRow_1179 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1179_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1179 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1179_ok : checkLimbsB 32 4294967296 1009 1649 1179 0 (spComb 0 case3MRow_1179 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1180 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1180_bind : case3MRow_1180 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1180_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1180 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1180_ok : checkLimbsB 32 4294967296 1009 1649 1180 0 (spComb 0 case3MRow_1180 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1181 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1181_bind : case3MRow_1181 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1181_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1181 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1181_ok : checkLimbsB 32 4294967296 1009 1649 1181 0 (spComb 0 case3MRow_1181 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1182 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1182_bind : case3MRow_1182 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1182_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1182 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1182_ok : checkLimbsB 32 4294967296 1009 1649 1182 0 (spComb 0 case3MRow_1182 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_34 : List (List ℕ) := [
  case3MRow_1138, case3MRow_1139, case3MRow_1140, case3MRow_1141, case3MRow_1142, case3MRow_1143, case3MRow_1144, case3MRow_1145,
  case3MRow_1146, case3MRow_1147, case3MRow_1148, case3MRow_1149, case3MRow_1150, case3MRow_1151, case3MRow_1152, case3MRow_1153,
  case3MRow_1154, case3MRow_1155, case3MRow_1156, case3MRow_1157, case3MRow_1158, case3MRow_1159, case3MRow_1160, case3MRow_1161,
  case3MRow_1162, case3MRow_1163, case3MRow_1164, case3MRow_1165, case3MRow_1166, case3MRow_1167, case3MRow_1168, case3MRow_1169,
  case3MRow_1170, case3MRow_1171, case3MRow_1172, case3MRow_1173, case3MRow_1174, case3MRow_1175, case3MRow_1176, case3MRow_1177,
  case3MRow_1178, case3MRow_1179, case3MRow_1180, case3MRow_1181, case3MRow_1182
]
theorem case3MRows_34_len : case3MRows_34.length = 45 := by simp only [case3MRows_34, List.length_cons, List.length_nil]

theorem case3NBound_c34 (i : ℕ) (h1 : 1138 ≤ i) (h2 : i < 1183) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1160
    (Packed53.rangeSplit 1149
      (Packed53.rangeSplit 1143
        (Packed53.rangeSplit 1140
          (Packed53.rangeSplit 1139
            (Packed53.rangeOne case3NBound_1138_ok)
            (Packed53.rangeOne case3NBound_1139_ok))
          (Packed53.rangeSplit 1141
            (Packed53.rangeOne case3NBound_1140_ok)
            (Packed53.rangeSplit 1142
              (Packed53.rangeOne case3NBound_1141_ok)
              (Packed53.rangeOne case3NBound_1142_ok))))
        (Packed53.rangeSplit 1146
          (Packed53.rangeSplit 1144
            (Packed53.rangeOne case3NBound_1143_ok)
            (Packed53.rangeSplit 1145
              (Packed53.rangeOne case3NBound_1144_ok)
              (Packed53.rangeOne case3NBound_1145_ok)))
          (Packed53.rangeSplit 1147
            (Packed53.rangeOne case3NBound_1146_ok)
            (Packed53.rangeSplit 1148
              (Packed53.rangeOne case3NBound_1147_ok)
              (Packed53.rangeOne case3NBound_1148_ok)))))
      (Packed53.rangeSplit 1154
        (Packed53.rangeSplit 1151
          (Packed53.rangeSplit 1150
            (Packed53.rangeOne case3NBound_1149_ok)
            (Packed53.rangeOne case3NBound_1150_ok))
          (Packed53.rangeSplit 1152
            (Packed53.rangeOne case3NBound_1151_ok)
            (Packed53.rangeSplit 1153
              (Packed53.rangeOne case3NBound_1152_ok)
              (Packed53.rangeOne case3NBound_1153_ok))))
        (Packed53.rangeSplit 1157
          (Packed53.rangeSplit 1155
            (Packed53.rangeOne case3NBound_1154_ok)
            (Packed53.rangeSplit 1156
              (Packed53.rangeOne case3NBound_1155_ok)
              (Packed53.rangeOne case3NBound_1156_ok)))
          (Packed53.rangeSplit 1158
            (Packed53.rangeOne case3NBound_1157_ok)
            (Packed53.rangeSplit 1159
              (Packed53.rangeOne case3NBound_1158_ok)
              (Packed53.rangeOne case3NBound_1159_ok))))))
    (Packed53.rangeSplit 1171
      (Packed53.rangeSplit 1165
        (Packed53.rangeSplit 1162
          (Packed53.rangeSplit 1161
            (Packed53.rangeOne case3NBound_1160_ok)
            (Packed53.rangeOne case3NBound_1161_ok))
          (Packed53.rangeSplit 1163
            (Packed53.rangeOne case3NBound_1162_ok)
            (Packed53.rangeSplit 1164
              (Packed53.rangeOne case3NBound_1163_ok)
              (Packed53.rangeOne case3NBound_1164_ok))))
        (Packed53.rangeSplit 1168
          (Packed53.rangeSplit 1166
            (Packed53.rangeOne case3NBound_1165_ok)
            (Packed53.rangeSplit 1167
              (Packed53.rangeOne case3NBound_1166_ok)
              (Packed53.rangeOne case3NBound_1167_ok)))
          (Packed53.rangeSplit 1169
            (Packed53.rangeOne case3NBound_1168_ok)
            (Packed53.rangeSplit 1170
              (Packed53.rangeOne case3NBound_1169_ok)
              (Packed53.rangeOne case3NBound_1170_ok)))))
      (Packed53.rangeSplit 1177
        (Packed53.rangeSplit 1174
          (Packed53.rangeSplit 1172
            (Packed53.rangeOne case3NBound_1171_ok)
            (Packed53.rangeSplit 1173
              (Packed53.rangeOne case3NBound_1172_ok)
              (Packed53.rangeOne case3NBound_1173_ok)))
          (Packed53.rangeSplit 1175
            (Packed53.rangeOne case3NBound_1174_ok)
            (Packed53.rangeSplit 1176
              (Packed53.rangeOne case3NBound_1175_ok)
              (Packed53.rangeOne case3NBound_1176_ok))))
        (Packed53.rangeSplit 1180
          (Packed53.rangeSplit 1178
            (Packed53.rangeOne case3NBound_1177_ok)
            (Packed53.rangeSplit 1179
              (Packed53.rangeOne case3NBound_1178_ok)
              (Packed53.rangeOne case3NBound_1179_ok)))
          (Packed53.rangeSplit 1181
            (Packed53.rangeOne case3NBound_1180_ok)
            (Packed53.rangeSplit 1182
              (Packed53.rangeOne case3NBound_1181_ok)
              (Packed53.rangeOne case3NBound_1182_ok)))))))

theorem case3MRow_bind_c34 (i : ℕ) (h1 : 1138 ≤ i) (h2 : i < 1183) :
    case3MRows_34.getD (i - 1138) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1160
    (Packed53.rangeSplit 1149
      (Packed53.rangeSplit 1143
        (Packed53.rangeSplit 1140
          (Packed53.rangeSplit 1139
            (Packed53.rangeOne case3MRow_1138_bind)
            (Packed53.rangeOne case3MRow_1139_bind))
          (Packed53.rangeSplit 1141
            (Packed53.rangeOne case3MRow_1140_bind)
            (Packed53.rangeSplit 1142
              (Packed53.rangeOne case3MRow_1141_bind)
              (Packed53.rangeOne case3MRow_1142_bind))))
        (Packed53.rangeSplit 1146
          (Packed53.rangeSplit 1144
            (Packed53.rangeOne case3MRow_1143_bind)
            (Packed53.rangeSplit 1145
              (Packed53.rangeOne case3MRow_1144_bind)
              (Packed53.rangeOne case3MRow_1145_bind)))
          (Packed53.rangeSplit 1147
            (Packed53.rangeOne case3MRow_1146_bind)
            (Packed53.rangeSplit 1148
              (Packed53.rangeOne case3MRow_1147_bind)
              (Packed53.rangeOne case3MRow_1148_bind)))))
      (Packed53.rangeSplit 1154
        (Packed53.rangeSplit 1151
          (Packed53.rangeSplit 1150
            (Packed53.rangeOne case3MRow_1149_bind)
            (Packed53.rangeOne case3MRow_1150_bind))
          (Packed53.rangeSplit 1152
            (Packed53.rangeOne case3MRow_1151_bind)
            (Packed53.rangeSplit 1153
              (Packed53.rangeOne case3MRow_1152_bind)
              (Packed53.rangeOne case3MRow_1153_bind))))
        (Packed53.rangeSplit 1157
          (Packed53.rangeSplit 1155
            (Packed53.rangeOne case3MRow_1154_bind)
            (Packed53.rangeSplit 1156
              (Packed53.rangeOne case3MRow_1155_bind)
              (Packed53.rangeOne case3MRow_1156_bind)))
          (Packed53.rangeSplit 1158
            (Packed53.rangeOne case3MRow_1157_bind)
            (Packed53.rangeSplit 1159
              (Packed53.rangeOne case3MRow_1158_bind)
              (Packed53.rangeOne case3MRow_1159_bind))))))
    (Packed53.rangeSplit 1171
      (Packed53.rangeSplit 1165
        (Packed53.rangeSplit 1162
          (Packed53.rangeSplit 1161
            (Packed53.rangeOne case3MRow_1160_bind)
            (Packed53.rangeOne case3MRow_1161_bind))
          (Packed53.rangeSplit 1163
            (Packed53.rangeOne case3MRow_1162_bind)
            (Packed53.rangeSplit 1164
              (Packed53.rangeOne case3MRow_1163_bind)
              (Packed53.rangeOne case3MRow_1164_bind))))
        (Packed53.rangeSplit 1168
          (Packed53.rangeSplit 1166
            (Packed53.rangeOne case3MRow_1165_bind)
            (Packed53.rangeSplit 1167
              (Packed53.rangeOne case3MRow_1166_bind)
              (Packed53.rangeOne case3MRow_1167_bind)))
          (Packed53.rangeSplit 1169
            (Packed53.rangeOne case3MRow_1168_bind)
            (Packed53.rangeSplit 1170
              (Packed53.rangeOne case3MRow_1169_bind)
              (Packed53.rangeOne case3MRow_1170_bind)))))
      (Packed53.rangeSplit 1177
        (Packed53.rangeSplit 1174
          (Packed53.rangeSplit 1172
            (Packed53.rangeOne case3MRow_1171_bind)
            (Packed53.rangeSplit 1173
              (Packed53.rangeOne case3MRow_1172_bind)
              (Packed53.rangeOne case3MRow_1173_bind)))
          (Packed53.rangeSplit 1175
            (Packed53.rangeOne case3MRow_1174_bind)
            (Packed53.rangeSplit 1176
              (Packed53.rangeOne case3MRow_1175_bind)
              (Packed53.rangeOne case3MRow_1176_bind))))
        (Packed53.rangeSplit 1180
          (Packed53.rangeSplit 1178
            (Packed53.rangeOne case3MRow_1177_bind)
            (Packed53.rangeSplit 1179
              (Packed53.rangeOne case3MRow_1178_bind)
              (Packed53.rangeOne case3MRow_1179_bind)))
          (Packed53.rangeSplit 1181
            (Packed53.rangeOne case3MRow_1180_bind)
            (Packed53.rangeSplit 1182
              (Packed53.rangeOne case3MRow_1181_bind)
              (Packed53.rangeOne case3MRow_1182_bind)))))))

theorem case3Row_ok_c34 (i : ℕ) (h1 : 1138 ≤ i) (h2 : i < 1183) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_34.getD (i - 1138) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1160
    (Packed53.rangeSplit 1149
      (Packed53.rangeSplit 1143
        (Packed53.rangeSplit 1140
          (Packed53.rangeSplit 1139
            (Packed53.rangeOne case3Row_1138_ok)
            (Packed53.rangeOne case3Row_1139_ok))
          (Packed53.rangeSplit 1141
            (Packed53.rangeOne case3Row_1140_ok)
            (Packed53.rangeSplit 1142
              (Packed53.rangeOne case3Row_1141_ok)
              (Packed53.rangeOne case3Row_1142_ok))))
        (Packed53.rangeSplit 1146
          (Packed53.rangeSplit 1144
            (Packed53.rangeOne case3Row_1143_ok)
            (Packed53.rangeSplit 1145
              (Packed53.rangeOne case3Row_1144_ok)
              (Packed53.rangeOne case3Row_1145_ok)))
          (Packed53.rangeSplit 1147
            (Packed53.rangeOne case3Row_1146_ok)
            (Packed53.rangeSplit 1148
              (Packed53.rangeOne case3Row_1147_ok)
              (Packed53.rangeOne case3Row_1148_ok)))))
      (Packed53.rangeSplit 1154
        (Packed53.rangeSplit 1151
          (Packed53.rangeSplit 1150
            (Packed53.rangeOne case3Row_1149_ok)
            (Packed53.rangeOne case3Row_1150_ok))
          (Packed53.rangeSplit 1152
            (Packed53.rangeOne case3Row_1151_ok)
            (Packed53.rangeSplit 1153
              (Packed53.rangeOne case3Row_1152_ok)
              (Packed53.rangeOne case3Row_1153_ok))))
        (Packed53.rangeSplit 1157
          (Packed53.rangeSplit 1155
            (Packed53.rangeOne case3Row_1154_ok)
            (Packed53.rangeSplit 1156
              (Packed53.rangeOne case3Row_1155_ok)
              (Packed53.rangeOne case3Row_1156_ok)))
          (Packed53.rangeSplit 1158
            (Packed53.rangeOne case3Row_1157_ok)
            (Packed53.rangeSplit 1159
              (Packed53.rangeOne case3Row_1158_ok)
              (Packed53.rangeOne case3Row_1159_ok))))))
    (Packed53.rangeSplit 1171
      (Packed53.rangeSplit 1165
        (Packed53.rangeSplit 1162
          (Packed53.rangeSplit 1161
            (Packed53.rangeOne case3Row_1160_ok)
            (Packed53.rangeOne case3Row_1161_ok))
          (Packed53.rangeSplit 1163
            (Packed53.rangeOne case3Row_1162_ok)
            (Packed53.rangeSplit 1164
              (Packed53.rangeOne case3Row_1163_ok)
              (Packed53.rangeOne case3Row_1164_ok))))
        (Packed53.rangeSplit 1168
          (Packed53.rangeSplit 1166
            (Packed53.rangeOne case3Row_1165_ok)
            (Packed53.rangeSplit 1167
              (Packed53.rangeOne case3Row_1166_ok)
              (Packed53.rangeOne case3Row_1167_ok)))
          (Packed53.rangeSplit 1169
            (Packed53.rangeOne case3Row_1168_ok)
            (Packed53.rangeSplit 1170
              (Packed53.rangeOne case3Row_1169_ok)
              (Packed53.rangeOne case3Row_1170_ok)))))
      (Packed53.rangeSplit 1177
        (Packed53.rangeSplit 1174
          (Packed53.rangeSplit 1172
            (Packed53.rangeOne case3Row_1171_ok)
            (Packed53.rangeSplit 1173
              (Packed53.rangeOne case3Row_1172_ok)
              (Packed53.rangeOne case3Row_1173_ok)))
          (Packed53.rangeSplit 1175
            (Packed53.rangeOne case3Row_1174_ok)
            (Packed53.rangeSplit 1176
              (Packed53.rangeOne case3Row_1175_ok)
              (Packed53.rangeOne case3Row_1176_ok))))
        (Packed53.rangeSplit 1180
          (Packed53.rangeSplit 1178
            (Packed53.rangeOne case3Row_1177_ok)
            (Packed53.rangeSplit 1179
              (Packed53.rangeOne case3Row_1178_ok)
              (Packed53.rangeOne case3Row_1179_ok)))
          (Packed53.rangeSplit 1181
            (Packed53.rangeOne case3Row_1180_ok)
            (Packed53.rangeSplit 1182
              (Packed53.rangeOne case3Row_1181_ok)
              (Packed53.rangeOne case3Row_1182_ok)))))))

end Conjectures.Erdos.P931
