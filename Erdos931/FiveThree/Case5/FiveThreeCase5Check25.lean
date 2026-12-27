module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_1136 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1136_bind : case5MRow_1136 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1136_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1136 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1136_ok : checkLimbsB 32 4294967296 1009 1397 1136 0 (spComb 0 case5MRow_1136 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1137 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1137_bind : case5MRow_1137 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1137_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1137 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1137_ok : checkLimbsB 32 4294967296 1009 1397 1137 0 (spComb 0 case5MRow_1137 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1138 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1138_bind : case5MRow_1138 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1138_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1138 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1138_ok : checkLimbsB 32 4294967296 1009 1397 1138 0 (spComb 0 case5MRow_1138 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1139 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1139_bind : case5MRow_1139 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1139_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1139 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1139_ok : checkLimbsB 32 4294967296 1009 1397 1139 0 (spComb 0 case5MRow_1139 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1140 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1140_bind : case5MRow_1140 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1140_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1140 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1140_ok : checkLimbsB 32 4294967296 1009 1397 1140 0 (spComb 0 case5MRow_1140 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1141 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1141_bind : case5MRow_1141 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1141_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1141 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1141_ok : checkLimbsB 32 4294967296 1009 1397 1141 0 (spComb 0 case5MRow_1141 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1142 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1142_bind : case5MRow_1142 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1142_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1142 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1142_ok : checkLimbsB 32 4294967296 1009 1397 1142 0 (spComb 0 case5MRow_1142 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1143 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1143_bind : case5MRow_1143 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1143_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1143 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1143_ok : checkLimbsB 32 4294967296 1009 1397 1143 0 (spComb 0 case5MRow_1143 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1144 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1144_bind : case5MRow_1144 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1144_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1144 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1144_ok : checkLimbsB 32 4294967296 1009 1397 1144 0 (spComb 0 case5MRow_1144 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1145 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1145_bind : case5MRow_1145 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1145_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1145 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1145_ok : checkLimbsB 32 4294967296 1009 1397 1145 0 (spComb 0 case5MRow_1145 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1146 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1146_bind : case5MRow_1146 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1146_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1146 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1146_ok : checkLimbsB 32 4294967296 1009 1397 1146 0 (spComb 0 case5MRow_1146 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1147 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1147_bind : case5MRow_1147 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1147_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1147 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1147_ok : checkLimbsB 32 4294967296 1009 1397 1147 0 (spComb 0 case5MRow_1147 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1148 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1148_bind : case5MRow_1148 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1148_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1148 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1148_ok : checkLimbsB 32 4294967296 1009 1397 1148 0 (spComb 0 case5MRow_1148 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1149 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1149_bind : case5MRow_1149 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1149_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1149 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1149_ok : checkLimbsB 32 4294967296 1009 1397 1149 0 (spComb 0 case5MRow_1149 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1150 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1150_bind : case5MRow_1150 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1150_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1150 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1150_ok : checkLimbsB 32 4294967296 1009 1397 1150 0 (spComb 0 case5MRow_1150 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1151 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1151_bind : case5MRow_1151 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1151_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1151 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1151_ok : checkLimbsB 32 4294967296 1009 1397 1151 0 (spComb 0 case5MRow_1151 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1152 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1152_bind : case5MRow_1152 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1152_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1152 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1152_ok : checkLimbsB 32 4294967296 1009 1397 1152 0 (spComb 0 case5MRow_1152 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1153 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1153_bind : case5MRow_1153 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1153_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1153 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1153_ok : checkLimbsB 32 4294967296 1009 1397 1153 0 (spComb 0 case5MRow_1153 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1154 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1154_bind : case5MRow_1154 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1154_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1154 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1154_ok : checkLimbsB 32 4294967296 1009 1397 1154 0 (spComb 0 case5MRow_1154 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1155 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1155_bind : case5MRow_1155 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1155_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1155 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1155_ok : checkLimbsB 32 4294967296 1009 1397 1155 0 (spComb 0 case5MRow_1155 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1156 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1156_bind : case5MRow_1156 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1156_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1156 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1156_ok : checkLimbsB 32 4294967296 1009 1397 1156 0 (spComb 0 case5MRow_1156 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1157 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1157_bind : case5MRow_1157 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1157_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1157 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1157_ok : checkLimbsB 32 4294967296 1009 1397 1157 0 (spComb 0 case5MRow_1157 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1158 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1158_bind : case5MRow_1158 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1158_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1158 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1158_ok : checkLimbsB 32 4294967296 1009 1397 1158 0 (spComb 0 case5MRow_1158 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1159 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1159_bind : case5MRow_1159 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1159_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1159 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1159_ok : checkLimbsB 32 4294967296 1009 1397 1159 0 (spComb 0 case5MRow_1159 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1160 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1160_bind : case5MRow_1160 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1160_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1160 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1160_ok : checkLimbsB 32 4294967296 1009 1397 1160 0 (spComb 0 case5MRow_1160 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1161 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1161_bind : case5MRow_1161 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1161_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1161 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1161_ok : checkLimbsB 32 4294967296 1009 1397 1161 0 (spComb 0 case5MRow_1161 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1162 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1162_bind : case5MRow_1162 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1162_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1162 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1162_ok : checkLimbsB 32 4294967296 1009 1397 1162 0 (spComb 0 case5MRow_1162 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1163 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1163_bind : case5MRow_1163 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1163_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1163 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1163_ok : checkLimbsB 32 4294967296 1009 1397 1163 0 (spComb 0 case5MRow_1163 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1164 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1164_bind : case5MRow_1164 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1164_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1164 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1164_ok : checkLimbsB 32 4294967296 1009 1397 1164 0 (spComb 0 case5MRow_1164 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1165 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1165_bind : case5MRow_1165 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1165_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1165 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1165_ok : checkLimbsB 32 4294967296 1009 1397 1165 0 (spComb 0 case5MRow_1165 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1166 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1166_bind : case5MRow_1166 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1166_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1166 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1166_ok : checkLimbsB 32 4294967296 1009 1397 1166 0 (spComb 0 case5MRow_1166 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1167 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1167_bind : case5MRow_1167 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1167_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1167 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1167_ok : checkLimbsB 32 4294967296 1009 1397 1167 0 (spComb 0 case5MRow_1167 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1168 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1168_bind : case5MRow_1168 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1168_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1168 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1168_ok : checkLimbsB 32 4294967296 1009 1397 1168 0 (spComb 0 case5MRow_1168 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1169 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1169_bind : case5MRow_1169 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1169_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1169 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1169_ok : checkLimbsB 32 4294967296 1009 1397 1169 0 (spComb 0 case5MRow_1169 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1170 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1170_bind : case5MRow_1170 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1170_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1170 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1170_ok : checkLimbsB 32 4294967296 1009 1397 1170 0 (spComb 0 case5MRow_1170 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1171 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1171_bind : case5MRow_1171 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1171_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1171 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1171_ok : checkLimbsB 32 4294967296 1009 1397 1171 0 (spComb 0 case5MRow_1171 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1172 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1172_bind : case5MRow_1172 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1172_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1172 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1172_ok : checkLimbsB 32 4294967296 1009 1397 1172 0 (spComb 0 case5MRow_1172 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_25 : List (List ℕ) := [
  case5MRow_1136, case5MRow_1137, case5MRow_1138, case5MRow_1139, case5MRow_1140, case5MRow_1141, case5MRow_1142, case5MRow_1143,
  case5MRow_1144, case5MRow_1145, case5MRow_1146, case5MRow_1147, case5MRow_1148, case5MRow_1149, case5MRow_1150, case5MRow_1151,
  case5MRow_1152, case5MRow_1153, case5MRow_1154, case5MRow_1155, case5MRow_1156, case5MRow_1157, case5MRow_1158, case5MRow_1159,
  case5MRow_1160, case5MRow_1161, case5MRow_1162, case5MRow_1163, case5MRow_1164, case5MRow_1165, case5MRow_1166, case5MRow_1167,
  case5MRow_1168, case5MRow_1169, case5MRow_1170, case5MRow_1171, case5MRow_1172
]
theorem case5MRows_25_len : case5MRows_25.length = 37 := by simp only [case5MRows_25, List.length_cons, List.length_nil]

theorem case5NBound_c25 (i : ℕ) (h1 : 1136 ≤ i) (h2 : i < 1173) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1154
    (Packed53.rangeSplit 1145
      (Packed53.rangeSplit 1140
        (Packed53.rangeSplit 1138
          (Packed53.rangeSplit 1137
            (Packed53.rangeOne case5NBound_1136_ok)
            (Packed53.rangeOne case5NBound_1137_ok))
          (Packed53.rangeSplit 1139
            (Packed53.rangeOne case5NBound_1138_ok)
            (Packed53.rangeOne case5NBound_1139_ok)))
        (Packed53.rangeSplit 1142
          (Packed53.rangeSplit 1141
            (Packed53.rangeOne case5NBound_1140_ok)
            (Packed53.rangeOne case5NBound_1141_ok))
          (Packed53.rangeSplit 1143
            (Packed53.rangeOne case5NBound_1142_ok)
            (Packed53.rangeSplit 1144
              (Packed53.rangeOne case5NBound_1143_ok)
              (Packed53.rangeOne case5NBound_1144_ok)))))
      (Packed53.rangeSplit 1149
        (Packed53.rangeSplit 1147
          (Packed53.rangeSplit 1146
            (Packed53.rangeOne case5NBound_1145_ok)
            (Packed53.rangeOne case5NBound_1146_ok))
          (Packed53.rangeSplit 1148
            (Packed53.rangeOne case5NBound_1147_ok)
            (Packed53.rangeOne case5NBound_1148_ok)))
        (Packed53.rangeSplit 1151
          (Packed53.rangeSplit 1150
            (Packed53.rangeOne case5NBound_1149_ok)
            (Packed53.rangeOne case5NBound_1150_ok))
          (Packed53.rangeSplit 1152
            (Packed53.rangeOne case5NBound_1151_ok)
            (Packed53.rangeSplit 1153
              (Packed53.rangeOne case5NBound_1152_ok)
              (Packed53.rangeOne case5NBound_1153_ok))))))
    (Packed53.rangeSplit 1163
      (Packed53.rangeSplit 1158
        (Packed53.rangeSplit 1156
          (Packed53.rangeSplit 1155
            (Packed53.rangeOne case5NBound_1154_ok)
            (Packed53.rangeOne case5NBound_1155_ok))
          (Packed53.rangeSplit 1157
            (Packed53.rangeOne case5NBound_1156_ok)
            (Packed53.rangeOne case5NBound_1157_ok)))
        (Packed53.rangeSplit 1160
          (Packed53.rangeSplit 1159
            (Packed53.rangeOne case5NBound_1158_ok)
            (Packed53.rangeOne case5NBound_1159_ok))
          (Packed53.rangeSplit 1161
            (Packed53.rangeOne case5NBound_1160_ok)
            (Packed53.rangeSplit 1162
              (Packed53.rangeOne case5NBound_1161_ok)
              (Packed53.rangeOne case5NBound_1162_ok)))))
      (Packed53.rangeSplit 1168
        (Packed53.rangeSplit 1165
          (Packed53.rangeSplit 1164
            (Packed53.rangeOne case5NBound_1163_ok)
            (Packed53.rangeOne case5NBound_1164_ok))
          (Packed53.rangeSplit 1166
            (Packed53.rangeOne case5NBound_1165_ok)
            (Packed53.rangeSplit 1167
              (Packed53.rangeOne case5NBound_1166_ok)
              (Packed53.rangeOne case5NBound_1167_ok))))
        (Packed53.rangeSplit 1170
          (Packed53.rangeSplit 1169
            (Packed53.rangeOne case5NBound_1168_ok)
            (Packed53.rangeOne case5NBound_1169_ok))
          (Packed53.rangeSplit 1171
            (Packed53.rangeOne case5NBound_1170_ok)
            (Packed53.rangeSplit 1172
              (Packed53.rangeOne case5NBound_1171_ok)
              (Packed53.rangeOne case5NBound_1172_ok)))))))

theorem case5MRow_bind_c25 (i : ℕ) (h1 : 1136 ≤ i) (h2 : i < 1173) :
    case5MRows_25.getD (i - 1136) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1154
    (Packed53.rangeSplit 1145
      (Packed53.rangeSplit 1140
        (Packed53.rangeSplit 1138
          (Packed53.rangeSplit 1137
            (Packed53.rangeOne case5MRow_1136_bind)
            (Packed53.rangeOne case5MRow_1137_bind))
          (Packed53.rangeSplit 1139
            (Packed53.rangeOne case5MRow_1138_bind)
            (Packed53.rangeOne case5MRow_1139_bind)))
        (Packed53.rangeSplit 1142
          (Packed53.rangeSplit 1141
            (Packed53.rangeOne case5MRow_1140_bind)
            (Packed53.rangeOne case5MRow_1141_bind))
          (Packed53.rangeSplit 1143
            (Packed53.rangeOne case5MRow_1142_bind)
            (Packed53.rangeSplit 1144
              (Packed53.rangeOne case5MRow_1143_bind)
              (Packed53.rangeOne case5MRow_1144_bind)))))
      (Packed53.rangeSplit 1149
        (Packed53.rangeSplit 1147
          (Packed53.rangeSplit 1146
            (Packed53.rangeOne case5MRow_1145_bind)
            (Packed53.rangeOne case5MRow_1146_bind))
          (Packed53.rangeSplit 1148
            (Packed53.rangeOne case5MRow_1147_bind)
            (Packed53.rangeOne case5MRow_1148_bind)))
        (Packed53.rangeSplit 1151
          (Packed53.rangeSplit 1150
            (Packed53.rangeOne case5MRow_1149_bind)
            (Packed53.rangeOne case5MRow_1150_bind))
          (Packed53.rangeSplit 1152
            (Packed53.rangeOne case5MRow_1151_bind)
            (Packed53.rangeSplit 1153
              (Packed53.rangeOne case5MRow_1152_bind)
              (Packed53.rangeOne case5MRow_1153_bind))))))
    (Packed53.rangeSplit 1163
      (Packed53.rangeSplit 1158
        (Packed53.rangeSplit 1156
          (Packed53.rangeSplit 1155
            (Packed53.rangeOne case5MRow_1154_bind)
            (Packed53.rangeOne case5MRow_1155_bind))
          (Packed53.rangeSplit 1157
            (Packed53.rangeOne case5MRow_1156_bind)
            (Packed53.rangeOne case5MRow_1157_bind)))
        (Packed53.rangeSplit 1160
          (Packed53.rangeSplit 1159
            (Packed53.rangeOne case5MRow_1158_bind)
            (Packed53.rangeOne case5MRow_1159_bind))
          (Packed53.rangeSplit 1161
            (Packed53.rangeOne case5MRow_1160_bind)
            (Packed53.rangeSplit 1162
              (Packed53.rangeOne case5MRow_1161_bind)
              (Packed53.rangeOne case5MRow_1162_bind)))))
      (Packed53.rangeSplit 1168
        (Packed53.rangeSplit 1165
          (Packed53.rangeSplit 1164
            (Packed53.rangeOne case5MRow_1163_bind)
            (Packed53.rangeOne case5MRow_1164_bind))
          (Packed53.rangeSplit 1166
            (Packed53.rangeOne case5MRow_1165_bind)
            (Packed53.rangeSplit 1167
              (Packed53.rangeOne case5MRow_1166_bind)
              (Packed53.rangeOne case5MRow_1167_bind))))
        (Packed53.rangeSplit 1170
          (Packed53.rangeSplit 1169
            (Packed53.rangeOne case5MRow_1168_bind)
            (Packed53.rangeOne case5MRow_1169_bind))
          (Packed53.rangeSplit 1171
            (Packed53.rangeOne case5MRow_1170_bind)
            (Packed53.rangeSplit 1172
              (Packed53.rangeOne case5MRow_1171_bind)
              (Packed53.rangeOne case5MRow_1172_bind)))))))

theorem case5Row_ok_c25 (i : ℕ) (h1 : 1136 ≤ i) (h2 : i < 1173) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_25.getD (i - 1136) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1154
    (Packed53.rangeSplit 1145
      (Packed53.rangeSplit 1140
        (Packed53.rangeSplit 1138
          (Packed53.rangeSplit 1137
            (Packed53.rangeOne case5Row_1136_ok)
            (Packed53.rangeOne case5Row_1137_ok))
          (Packed53.rangeSplit 1139
            (Packed53.rangeOne case5Row_1138_ok)
            (Packed53.rangeOne case5Row_1139_ok)))
        (Packed53.rangeSplit 1142
          (Packed53.rangeSplit 1141
            (Packed53.rangeOne case5Row_1140_ok)
            (Packed53.rangeOne case5Row_1141_ok))
          (Packed53.rangeSplit 1143
            (Packed53.rangeOne case5Row_1142_ok)
            (Packed53.rangeSplit 1144
              (Packed53.rangeOne case5Row_1143_ok)
              (Packed53.rangeOne case5Row_1144_ok)))))
      (Packed53.rangeSplit 1149
        (Packed53.rangeSplit 1147
          (Packed53.rangeSplit 1146
            (Packed53.rangeOne case5Row_1145_ok)
            (Packed53.rangeOne case5Row_1146_ok))
          (Packed53.rangeSplit 1148
            (Packed53.rangeOne case5Row_1147_ok)
            (Packed53.rangeOne case5Row_1148_ok)))
        (Packed53.rangeSplit 1151
          (Packed53.rangeSplit 1150
            (Packed53.rangeOne case5Row_1149_ok)
            (Packed53.rangeOne case5Row_1150_ok))
          (Packed53.rangeSplit 1152
            (Packed53.rangeOne case5Row_1151_ok)
            (Packed53.rangeSplit 1153
              (Packed53.rangeOne case5Row_1152_ok)
              (Packed53.rangeOne case5Row_1153_ok))))))
    (Packed53.rangeSplit 1163
      (Packed53.rangeSplit 1158
        (Packed53.rangeSplit 1156
          (Packed53.rangeSplit 1155
            (Packed53.rangeOne case5Row_1154_ok)
            (Packed53.rangeOne case5Row_1155_ok))
          (Packed53.rangeSplit 1157
            (Packed53.rangeOne case5Row_1156_ok)
            (Packed53.rangeOne case5Row_1157_ok)))
        (Packed53.rangeSplit 1160
          (Packed53.rangeSplit 1159
            (Packed53.rangeOne case5Row_1158_ok)
            (Packed53.rangeOne case5Row_1159_ok))
          (Packed53.rangeSplit 1161
            (Packed53.rangeOne case5Row_1160_ok)
            (Packed53.rangeSplit 1162
              (Packed53.rangeOne case5Row_1161_ok)
              (Packed53.rangeOne case5Row_1162_ok)))))
      (Packed53.rangeSplit 1168
        (Packed53.rangeSplit 1165
          (Packed53.rangeSplit 1164
            (Packed53.rangeOne case5Row_1163_ok)
            (Packed53.rangeOne case5Row_1164_ok))
          (Packed53.rangeSplit 1166
            (Packed53.rangeOne case5Row_1165_ok)
            (Packed53.rangeSplit 1167
              (Packed53.rangeOne case5Row_1166_ok)
              (Packed53.rangeOne case5Row_1167_ok))))
        (Packed53.rangeSplit 1170
          (Packed53.rangeSplit 1169
            (Packed53.rangeOne case5Row_1168_ok)
            (Packed53.rangeOne case5Row_1169_ok))
          (Packed53.rangeSplit 1171
            (Packed53.rangeOne case5Row_1170_ok)
            (Packed53.rangeSplit 1172
              (Packed53.rangeOne case5Row_1171_ok)
              (Packed53.rangeOne case5Row_1172_ok)))))))

end Conjectures.Erdos.P931
