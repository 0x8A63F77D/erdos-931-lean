module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_1145 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1145_bind : case7MRow_1145 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1145_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1145 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1145_ok : checkLimbsB 32 4294967296 1009 1601 1145 0 (spComb 0 case7MRow_1145 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1146 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1146_bind : case7MRow_1146 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1146_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1146 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1146_ok : checkLimbsB 32 4294967296 1009 1601 1146 0 (spComb 0 case7MRow_1146 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1147 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1147_bind : case7MRow_1147 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1147_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1147 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1147_ok : checkLimbsB 32 4294967296 1009 1601 1147 0 (spComb 0 case7MRow_1147 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1148 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1148_bind : case7MRow_1148 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1148_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1148 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1148_ok : checkLimbsB 32 4294967296 1009 1601 1148 0 (spComb 0 case7MRow_1148 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1149 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1149_bind : case7MRow_1149 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1149_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1149 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1149_ok : checkLimbsB 32 4294967296 1009 1601 1149 0 (spComb 0 case7MRow_1149 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1150 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1150_bind : case7MRow_1150 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1150_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1150 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1150_ok : checkLimbsB 32 4294967296 1009 1601 1150 0 (spComb 0 case7MRow_1150 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1151 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1151_bind : case7MRow_1151 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1151_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1151 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1151_ok : checkLimbsB 32 4294967296 1009 1601 1151 0 (spComb 0 case7MRow_1151 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1152 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1152_bind : case7MRow_1152 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1152_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1152 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1152_ok : checkLimbsB 32 4294967296 1009 1601 1152 0 (spComb 0 case7MRow_1152 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1153 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1153_bind : case7MRow_1153 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1153_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1153 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1153_ok : checkLimbsB 32 4294967296 1009 1601 1153 0 (spComb 0 case7MRow_1153 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1154 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1154_bind : case7MRow_1154 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1154_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1154 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1154_ok : checkLimbsB 32 4294967296 1009 1601 1154 0 (spComb 0 case7MRow_1154 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1155 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1155_bind : case7MRow_1155 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1155_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1155 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1155_ok : checkLimbsB 32 4294967296 1009 1601 1155 0 (spComb 0 case7MRow_1155 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1156 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1156_bind : case7MRow_1156 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1156_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1156 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1156_ok : checkLimbsB 32 4294967296 1009 1601 1156 0 (spComb 0 case7MRow_1156 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1157 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1157_bind : case7MRow_1157 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1157_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1157 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1157_ok : checkLimbsB 32 4294967296 1009 1601 1157 0 (spComb 0 case7MRow_1157 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1158 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1158_bind : case7MRow_1158 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1158_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1158 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1158_ok : checkLimbsB 32 4294967296 1009 1601 1158 0 (spComb 0 case7MRow_1158 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1159 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1159_bind : case7MRow_1159 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1159_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1159 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1159_ok : checkLimbsB 32 4294967296 1009 1601 1159 0 (spComb 0 case7MRow_1159 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1160 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1160_bind : case7MRow_1160 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1160_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1160 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1160_ok : checkLimbsB 32 4294967296 1009 1601 1160 0 (spComb 0 case7MRow_1160 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1161 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1161_bind : case7MRow_1161 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1161_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1161 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1161_ok : checkLimbsB 32 4294967296 1009 1601 1161 0 (spComb 0 case7MRow_1161 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1162 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1162_bind : case7MRow_1162 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1162_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1162 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1162_ok : checkLimbsB 32 4294967296 1009 1601 1162 0 (spComb 0 case7MRow_1162 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1163 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1163_bind : case7MRow_1163 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1163_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1163 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1163_ok : checkLimbsB 32 4294967296 1009 1601 1163 0 (spComb 0 case7MRow_1163 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1164 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1164_bind : case7MRow_1164 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1164_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1164 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1164_ok : checkLimbsB 32 4294967296 1009 1601 1164 0 (spComb 0 case7MRow_1164 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1165 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1165_bind : case7MRow_1165 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1165_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1165 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1165_ok : checkLimbsB 32 4294967296 1009 1601 1165 0 (spComb 0 case7MRow_1165 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1166 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1166_bind : case7MRow_1166 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1166_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1166 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1166_ok : checkLimbsB 32 4294967296 1009 1601 1166 0 (spComb 0 case7MRow_1166 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1167 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1167_bind : case7MRow_1167 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1167_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1167 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1167_ok : checkLimbsB 32 4294967296 1009 1601 1167 0 (spComb 0 case7MRow_1167 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1168 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1168_bind : case7MRow_1168 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1168_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1168 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1168_ok : checkLimbsB 32 4294967296 1009 1601 1168 0 (spComb 0 case7MRow_1168 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1169 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1169_bind : case7MRow_1169 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1169_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1169 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1169_ok : checkLimbsB 32 4294967296 1009 1601 1169 0 (spComb 0 case7MRow_1169 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1170 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1170_bind : case7MRow_1170 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1170_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1170 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1170_ok : checkLimbsB 32 4294967296 1009 1601 1170 0 (spComb 0 case7MRow_1170 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_32 : List (List ℕ) := [
  case7MRow_1145, case7MRow_1146, case7MRow_1147, case7MRow_1148, case7MRow_1149, case7MRow_1150, case7MRow_1151, case7MRow_1152,
  case7MRow_1153, case7MRow_1154, case7MRow_1155, case7MRow_1156, case7MRow_1157, case7MRow_1158, case7MRow_1159, case7MRow_1160,
  case7MRow_1161, case7MRow_1162, case7MRow_1163, case7MRow_1164, case7MRow_1165, case7MRow_1166, case7MRow_1167, case7MRow_1168,
  case7MRow_1169, case7MRow_1170
]
theorem case7MRows_32_len : case7MRows_32.length = 26 := by simp only [case7MRows_32, List.length_cons, List.length_nil]

theorem case7NBound_c32 (i : ℕ) (h1 : 1145 ≤ i) (h2 : i < 1171) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1158
    (Packed53.rangeSplit 1151
      (Packed53.rangeSplit 1148
        (Packed53.rangeSplit 1146
          (Packed53.rangeOne case7NBound_1145_ok)
          (Packed53.rangeSplit 1147
            (Packed53.rangeOne case7NBound_1146_ok)
            (Packed53.rangeOne case7NBound_1147_ok)))
        (Packed53.rangeSplit 1149
          (Packed53.rangeOne case7NBound_1148_ok)
          (Packed53.rangeSplit 1150
            (Packed53.rangeOne case7NBound_1149_ok)
            (Packed53.rangeOne case7NBound_1150_ok))))
      (Packed53.rangeSplit 1154
        (Packed53.rangeSplit 1152
          (Packed53.rangeOne case7NBound_1151_ok)
          (Packed53.rangeSplit 1153
            (Packed53.rangeOne case7NBound_1152_ok)
            (Packed53.rangeOne case7NBound_1153_ok)))
        (Packed53.rangeSplit 1156
          (Packed53.rangeSplit 1155
            (Packed53.rangeOne case7NBound_1154_ok)
            (Packed53.rangeOne case7NBound_1155_ok))
          (Packed53.rangeSplit 1157
            (Packed53.rangeOne case7NBound_1156_ok)
            (Packed53.rangeOne case7NBound_1157_ok)))))
    (Packed53.rangeSplit 1164
      (Packed53.rangeSplit 1161
        (Packed53.rangeSplit 1159
          (Packed53.rangeOne case7NBound_1158_ok)
          (Packed53.rangeSplit 1160
            (Packed53.rangeOne case7NBound_1159_ok)
            (Packed53.rangeOne case7NBound_1160_ok)))
        (Packed53.rangeSplit 1162
          (Packed53.rangeOne case7NBound_1161_ok)
          (Packed53.rangeSplit 1163
            (Packed53.rangeOne case7NBound_1162_ok)
            (Packed53.rangeOne case7NBound_1163_ok))))
      (Packed53.rangeSplit 1167
        (Packed53.rangeSplit 1165
          (Packed53.rangeOne case7NBound_1164_ok)
          (Packed53.rangeSplit 1166
            (Packed53.rangeOne case7NBound_1165_ok)
            (Packed53.rangeOne case7NBound_1166_ok)))
        (Packed53.rangeSplit 1169
          (Packed53.rangeSplit 1168
            (Packed53.rangeOne case7NBound_1167_ok)
            (Packed53.rangeOne case7NBound_1168_ok))
          (Packed53.rangeSplit 1170
            (Packed53.rangeOne case7NBound_1169_ok)
            (Packed53.rangeOne case7NBound_1170_ok))))))

theorem case7MRow_bind_c32 (i : ℕ) (h1 : 1145 ≤ i) (h2 : i < 1171) :
    case7MRows_32.getD (i - 1145) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1158
    (Packed53.rangeSplit 1151
      (Packed53.rangeSplit 1148
        (Packed53.rangeSplit 1146
          (Packed53.rangeOne case7MRow_1145_bind)
          (Packed53.rangeSplit 1147
            (Packed53.rangeOne case7MRow_1146_bind)
            (Packed53.rangeOne case7MRow_1147_bind)))
        (Packed53.rangeSplit 1149
          (Packed53.rangeOne case7MRow_1148_bind)
          (Packed53.rangeSplit 1150
            (Packed53.rangeOne case7MRow_1149_bind)
            (Packed53.rangeOne case7MRow_1150_bind))))
      (Packed53.rangeSplit 1154
        (Packed53.rangeSplit 1152
          (Packed53.rangeOne case7MRow_1151_bind)
          (Packed53.rangeSplit 1153
            (Packed53.rangeOne case7MRow_1152_bind)
            (Packed53.rangeOne case7MRow_1153_bind)))
        (Packed53.rangeSplit 1156
          (Packed53.rangeSplit 1155
            (Packed53.rangeOne case7MRow_1154_bind)
            (Packed53.rangeOne case7MRow_1155_bind))
          (Packed53.rangeSplit 1157
            (Packed53.rangeOne case7MRow_1156_bind)
            (Packed53.rangeOne case7MRow_1157_bind)))))
    (Packed53.rangeSplit 1164
      (Packed53.rangeSplit 1161
        (Packed53.rangeSplit 1159
          (Packed53.rangeOne case7MRow_1158_bind)
          (Packed53.rangeSplit 1160
            (Packed53.rangeOne case7MRow_1159_bind)
            (Packed53.rangeOne case7MRow_1160_bind)))
        (Packed53.rangeSplit 1162
          (Packed53.rangeOne case7MRow_1161_bind)
          (Packed53.rangeSplit 1163
            (Packed53.rangeOne case7MRow_1162_bind)
            (Packed53.rangeOne case7MRow_1163_bind))))
      (Packed53.rangeSplit 1167
        (Packed53.rangeSplit 1165
          (Packed53.rangeOne case7MRow_1164_bind)
          (Packed53.rangeSplit 1166
            (Packed53.rangeOne case7MRow_1165_bind)
            (Packed53.rangeOne case7MRow_1166_bind)))
        (Packed53.rangeSplit 1169
          (Packed53.rangeSplit 1168
            (Packed53.rangeOne case7MRow_1167_bind)
            (Packed53.rangeOne case7MRow_1168_bind))
          (Packed53.rangeSplit 1170
            (Packed53.rangeOne case7MRow_1169_bind)
            (Packed53.rangeOne case7MRow_1170_bind))))))

theorem case7Row_ok_c32 (i : ℕ) (h1 : 1145 ≤ i) (h2 : i < 1171) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_32.getD (i - 1145) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1158
    (Packed53.rangeSplit 1151
      (Packed53.rangeSplit 1148
        (Packed53.rangeSplit 1146
          (Packed53.rangeOne case7Row_1145_ok)
          (Packed53.rangeSplit 1147
            (Packed53.rangeOne case7Row_1146_ok)
            (Packed53.rangeOne case7Row_1147_ok)))
        (Packed53.rangeSplit 1149
          (Packed53.rangeOne case7Row_1148_ok)
          (Packed53.rangeSplit 1150
            (Packed53.rangeOne case7Row_1149_ok)
            (Packed53.rangeOne case7Row_1150_ok))))
      (Packed53.rangeSplit 1154
        (Packed53.rangeSplit 1152
          (Packed53.rangeOne case7Row_1151_ok)
          (Packed53.rangeSplit 1153
            (Packed53.rangeOne case7Row_1152_ok)
            (Packed53.rangeOne case7Row_1153_ok)))
        (Packed53.rangeSplit 1156
          (Packed53.rangeSplit 1155
            (Packed53.rangeOne case7Row_1154_ok)
            (Packed53.rangeOne case7Row_1155_ok))
          (Packed53.rangeSplit 1157
            (Packed53.rangeOne case7Row_1156_ok)
            (Packed53.rangeOne case7Row_1157_ok)))))
    (Packed53.rangeSplit 1164
      (Packed53.rangeSplit 1161
        (Packed53.rangeSplit 1159
          (Packed53.rangeOne case7Row_1158_ok)
          (Packed53.rangeSplit 1160
            (Packed53.rangeOne case7Row_1159_ok)
            (Packed53.rangeOne case7Row_1160_ok)))
        (Packed53.rangeSplit 1162
          (Packed53.rangeOne case7Row_1161_ok)
          (Packed53.rangeSplit 1163
            (Packed53.rangeOne case7Row_1162_ok)
            (Packed53.rangeOne case7Row_1163_ok))))
      (Packed53.rangeSplit 1167
        (Packed53.rangeSplit 1165
          (Packed53.rangeOne case7Row_1164_ok)
          (Packed53.rangeSplit 1166
            (Packed53.rangeOne case7Row_1165_ok)
            (Packed53.rangeOne case7Row_1166_ok)))
        (Packed53.rangeSplit 1169
          (Packed53.rangeSplit 1168
            (Packed53.rangeOne case7Row_1167_ok)
            (Packed53.rangeOne case7Row_1168_ok))
          (Packed53.rangeSplit 1170
            (Packed53.rangeOne case7Row_1169_ok)
            (Packed53.rangeOne case7Row_1170_ok))))))

end Conjectures.Erdos.P931
