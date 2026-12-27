module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_1193 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1193_bind : case7MRow_1193 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1193_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1193 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1193_ok : checkLimbsB 32 4294967296 1009 1601 1193 0 (spComb 0 case7MRow_1193 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1194 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1194_bind : case7MRow_1194 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1194_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1194 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1194_ok : checkLimbsB 32 4294967296 1009 1601 1194 0 (spComb 0 case7MRow_1194 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1195 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1195_bind : case7MRow_1195 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1195_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1195 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1195_ok : checkLimbsB 32 4294967296 1009 1601 1195 0 (spComb 0 case7MRow_1195 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1196 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1196_bind : case7MRow_1196 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1196_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1196 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1196_ok : checkLimbsB 32 4294967296 1009 1601 1196 0 (spComb 0 case7MRow_1196 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1197 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1197_bind : case7MRow_1197 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1197_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1197 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1197_ok : checkLimbsB 32 4294967296 1009 1601 1197 0 (spComb 0 case7MRow_1197 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1198 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1198_bind : case7MRow_1198 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1198_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1198 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1198_ok : checkLimbsB 32 4294967296 1009 1601 1198 0 (spComb 0 case7MRow_1198 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1199 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1199_bind : case7MRow_1199 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1199_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1199 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1199_ok : checkLimbsB 32 4294967296 1009 1601 1199 0 (spComb 0 case7MRow_1199 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1200 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1200_bind : case7MRow_1200 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1200_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1200 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1200_ok : checkLimbsB 32 4294967296 1009 1601 1200 0 (spComb 0 case7MRow_1200 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1201 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1201_bind : case7MRow_1201 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1201_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1201 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1201_ok : checkLimbsB 32 4294967296 1009 1601 1201 0 (spComb 0 case7MRow_1201 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1202 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1202_bind : case7MRow_1202 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1202_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1202 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1202_ok : checkLimbsB 32 4294967296 1009 1601 1202 0 (spComb 0 case7MRow_1202 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1203 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1203_bind : case7MRow_1203 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1203_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1203 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1203_ok : checkLimbsB 32 4294967296 1009 1601 1203 0 (spComb 0 case7MRow_1203 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1204 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1204_bind : case7MRow_1204 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1204_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1204 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1204_ok : checkLimbsB 32 4294967296 1009 1601 1204 0 (spComb 0 case7MRow_1204 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1205 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1205_bind : case7MRow_1205 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1205_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1205 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1205_ok : checkLimbsB 32 4294967296 1009 1601 1205 0 (spComb 0 case7MRow_1205 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1206 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1206_bind : case7MRow_1206 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1206_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1206 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1206_ok : checkLimbsB 32 4294967296 1009 1601 1206 0 (spComb 0 case7MRow_1206 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1207 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1207_bind : case7MRow_1207 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1207_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1207 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1207_ok : checkLimbsB 32 4294967296 1009 1601 1207 0 (spComb 0 case7MRow_1207 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1208 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1208_bind : case7MRow_1208 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1208_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1208 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1208_ok : checkLimbsB 32 4294967296 1009 1601 1208 0 (spComb 0 case7MRow_1208 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1209 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1209_bind : case7MRow_1209 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1209_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1209 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1209_ok : checkLimbsB 32 4294967296 1009 1601 1209 0 (spComb 0 case7MRow_1209 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1210 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1210_bind : case7MRow_1210 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1210_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1210 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1210_ok : checkLimbsB 32 4294967296 1009 1601 1210 0 (spComb 0 case7MRow_1210 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1211 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1211_bind : case7MRow_1211 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1211_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1211 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1211_ok : checkLimbsB 32 4294967296 1009 1601 1211 0 (spComb 0 case7MRow_1211 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1212 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1212_bind : case7MRow_1212 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1212_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1212 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1212_ok : checkLimbsB 32 4294967296 1009 1601 1212 0 (spComb 0 case7MRow_1212 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1213 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1213_bind : case7MRow_1213 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1213_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1213 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1213_ok : checkLimbsB 32 4294967296 1009 1601 1213 0 (spComb 0 case7MRow_1213 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1214 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1214_bind : case7MRow_1214 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1214_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1214 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1214_ok : checkLimbsB 32 4294967296 1009 1601 1214 0 (spComb 0 case7MRow_1214 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1215 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1215_bind : case7MRow_1215 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1215_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1215 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1215_ok : checkLimbsB 32 4294967296 1009 1601 1215 0 (spComb 0 case7MRow_1215 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1216 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1216_bind : case7MRow_1216 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1216_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1216 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1216_ok : checkLimbsB 32 4294967296 1009 1601 1216 0 (spComb 0 case7MRow_1216 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1217 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1217_bind : case7MRow_1217 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1217_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1217 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1217_ok : checkLimbsB 32 4294967296 1009 1601 1217 0 (spComb 0 case7MRow_1217 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1218 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1218_bind : case7MRow_1218 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1218_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1218 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1218_ok : checkLimbsB 32 4294967296 1009 1601 1218 0 (spComb 0 case7MRow_1218 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1219 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1219_bind : case7MRow_1219 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1219_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1219 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1219_ok : checkLimbsB 32 4294967296 1009 1601 1219 0 (spComb 0 case7MRow_1219 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1220 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1220_bind : case7MRow_1220 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1220_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1220 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1220_ok : checkLimbsB 32 4294967296 1009 1601 1220 0 (spComb 0 case7MRow_1220 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1221 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1221_bind : case7MRow_1221 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1221_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1221 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1221_ok : checkLimbsB 32 4294967296 1009 1601 1221 0 (spComb 0 case7MRow_1221 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1222 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1222_bind : case7MRow_1222 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1222_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1222 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1222_ok : checkLimbsB 32 4294967296 1009 1601 1222 0 (spComb 0 case7MRow_1222 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1223 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1223_bind : case7MRow_1223 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1223_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1223 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1223_ok : checkLimbsB 32 4294967296 1009 1601 1223 0 (spComb 0 case7MRow_1223 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1224 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1224_bind : case7MRow_1224 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1224_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1224 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1224_ok : checkLimbsB 32 4294967296 1009 1601 1224 0 (spComb 0 case7MRow_1224 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1225 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1225_bind : case7MRow_1225 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1225_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1225 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1225_ok : checkLimbsB 32 4294967296 1009 1601 1225 0 (spComb 0 case7MRow_1225 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1226 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1226_bind : case7MRow_1226 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1226_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1226 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1226_ok : checkLimbsB 32 4294967296 1009 1601 1226 0 (spComb 0 case7MRow_1226 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1227 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1227_bind : case7MRow_1227 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1227_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1227 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1227_ok : checkLimbsB 32 4294967296 1009 1601 1227 0 (spComb 0 case7MRow_1227 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1228 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1228_bind : case7MRow_1228 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1228_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1228 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1228_ok : checkLimbsB 32 4294967296 1009 1601 1228 0 (spComb 0 case7MRow_1228 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1229 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1229_bind : case7MRow_1229 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1229_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1229 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1229_ok : checkLimbsB 32 4294967296 1009 1601 1229 0 (spComb 0 case7MRow_1229 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1230 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1230_bind : case7MRow_1230 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1230_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1230 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1230_ok : checkLimbsB 32 4294967296 1009 1601 1230 0 (spComb 0 case7MRow_1230 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1231 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1231_bind : case7MRow_1231 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1231_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1231 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1231_ok : checkLimbsB 32 4294967296 1009 1601 1231 0 (spComb 0 case7MRow_1231 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1232 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1232_bind : case7MRow_1232 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1232_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1232 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1232_ok : checkLimbsB 32 4294967296 1009 1601 1232 0 (spComb 0 case7MRow_1232 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1233 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1233_bind : case7MRow_1233 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1233_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1233 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1233_ok : checkLimbsB 32 4294967296 1009 1601 1233 0 (spComb 0 case7MRow_1233 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_34 : List (List ℕ) := [
  case7MRow_1193, case7MRow_1194, case7MRow_1195, case7MRow_1196, case7MRow_1197, case7MRow_1198, case7MRow_1199, case7MRow_1200,
  case7MRow_1201, case7MRow_1202, case7MRow_1203, case7MRow_1204, case7MRow_1205, case7MRow_1206, case7MRow_1207, case7MRow_1208,
  case7MRow_1209, case7MRow_1210, case7MRow_1211, case7MRow_1212, case7MRow_1213, case7MRow_1214, case7MRow_1215, case7MRow_1216,
  case7MRow_1217, case7MRow_1218, case7MRow_1219, case7MRow_1220, case7MRow_1221, case7MRow_1222, case7MRow_1223, case7MRow_1224,
  case7MRow_1225, case7MRow_1226, case7MRow_1227, case7MRow_1228, case7MRow_1229, case7MRow_1230, case7MRow_1231, case7MRow_1232,
  case7MRow_1233
]
theorem case7MRows_34_len : case7MRows_34.length = 41 := by simp only [case7MRows_34, List.length_cons, List.length_nil]

theorem case7NBound_c34 (i : ℕ) (h1 : 1193 ≤ i) (h2 : i < 1234) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1213
    (Packed53.rangeSplit 1203
      (Packed53.rangeSplit 1198
        (Packed53.rangeSplit 1195
          (Packed53.rangeSplit 1194
            (Packed53.rangeOne case7NBound_1193_ok)
            (Packed53.rangeOne case7NBound_1194_ok))
          (Packed53.rangeSplit 1196
            (Packed53.rangeOne case7NBound_1195_ok)
            (Packed53.rangeSplit 1197
              (Packed53.rangeOne case7NBound_1196_ok)
              (Packed53.rangeOne case7NBound_1197_ok))))
        (Packed53.rangeSplit 1200
          (Packed53.rangeSplit 1199
            (Packed53.rangeOne case7NBound_1198_ok)
            (Packed53.rangeOne case7NBound_1199_ok))
          (Packed53.rangeSplit 1201
            (Packed53.rangeOne case7NBound_1200_ok)
            (Packed53.rangeSplit 1202
              (Packed53.rangeOne case7NBound_1201_ok)
              (Packed53.rangeOne case7NBound_1202_ok)))))
      (Packed53.rangeSplit 1208
        (Packed53.rangeSplit 1205
          (Packed53.rangeSplit 1204
            (Packed53.rangeOne case7NBound_1203_ok)
            (Packed53.rangeOne case7NBound_1204_ok))
          (Packed53.rangeSplit 1206
            (Packed53.rangeOne case7NBound_1205_ok)
            (Packed53.rangeSplit 1207
              (Packed53.rangeOne case7NBound_1206_ok)
              (Packed53.rangeOne case7NBound_1207_ok))))
        (Packed53.rangeSplit 1210
          (Packed53.rangeSplit 1209
            (Packed53.rangeOne case7NBound_1208_ok)
            (Packed53.rangeOne case7NBound_1209_ok))
          (Packed53.rangeSplit 1211
            (Packed53.rangeOne case7NBound_1210_ok)
            (Packed53.rangeSplit 1212
              (Packed53.rangeOne case7NBound_1211_ok)
              (Packed53.rangeOne case7NBound_1212_ok))))))
    (Packed53.rangeSplit 1223
      (Packed53.rangeSplit 1218
        (Packed53.rangeSplit 1215
          (Packed53.rangeSplit 1214
            (Packed53.rangeOne case7NBound_1213_ok)
            (Packed53.rangeOne case7NBound_1214_ok))
          (Packed53.rangeSplit 1216
            (Packed53.rangeOne case7NBound_1215_ok)
            (Packed53.rangeSplit 1217
              (Packed53.rangeOne case7NBound_1216_ok)
              (Packed53.rangeOne case7NBound_1217_ok))))
        (Packed53.rangeSplit 1220
          (Packed53.rangeSplit 1219
            (Packed53.rangeOne case7NBound_1218_ok)
            (Packed53.rangeOne case7NBound_1219_ok))
          (Packed53.rangeSplit 1221
            (Packed53.rangeOne case7NBound_1220_ok)
            (Packed53.rangeSplit 1222
              (Packed53.rangeOne case7NBound_1221_ok)
              (Packed53.rangeOne case7NBound_1222_ok)))))
      (Packed53.rangeSplit 1228
        (Packed53.rangeSplit 1225
          (Packed53.rangeSplit 1224
            (Packed53.rangeOne case7NBound_1223_ok)
            (Packed53.rangeOne case7NBound_1224_ok))
          (Packed53.rangeSplit 1226
            (Packed53.rangeOne case7NBound_1225_ok)
            (Packed53.rangeSplit 1227
              (Packed53.rangeOne case7NBound_1226_ok)
              (Packed53.rangeOne case7NBound_1227_ok))))
        (Packed53.rangeSplit 1231
          (Packed53.rangeSplit 1229
            (Packed53.rangeOne case7NBound_1228_ok)
            (Packed53.rangeSplit 1230
              (Packed53.rangeOne case7NBound_1229_ok)
              (Packed53.rangeOne case7NBound_1230_ok)))
          (Packed53.rangeSplit 1232
            (Packed53.rangeOne case7NBound_1231_ok)
            (Packed53.rangeSplit 1233
              (Packed53.rangeOne case7NBound_1232_ok)
              (Packed53.rangeOne case7NBound_1233_ok)))))))

theorem case7MRow_bind_c34 (i : ℕ) (h1 : 1193 ≤ i) (h2 : i < 1234) :
    case7MRows_34.getD (i - 1193) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1213
    (Packed53.rangeSplit 1203
      (Packed53.rangeSplit 1198
        (Packed53.rangeSplit 1195
          (Packed53.rangeSplit 1194
            (Packed53.rangeOne case7MRow_1193_bind)
            (Packed53.rangeOne case7MRow_1194_bind))
          (Packed53.rangeSplit 1196
            (Packed53.rangeOne case7MRow_1195_bind)
            (Packed53.rangeSplit 1197
              (Packed53.rangeOne case7MRow_1196_bind)
              (Packed53.rangeOne case7MRow_1197_bind))))
        (Packed53.rangeSplit 1200
          (Packed53.rangeSplit 1199
            (Packed53.rangeOne case7MRow_1198_bind)
            (Packed53.rangeOne case7MRow_1199_bind))
          (Packed53.rangeSplit 1201
            (Packed53.rangeOne case7MRow_1200_bind)
            (Packed53.rangeSplit 1202
              (Packed53.rangeOne case7MRow_1201_bind)
              (Packed53.rangeOne case7MRow_1202_bind)))))
      (Packed53.rangeSplit 1208
        (Packed53.rangeSplit 1205
          (Packed53.rangeSplit 1204
            (Packed53.rangeOne case7MRow_1203_bind)
            (Packed53.rangeOne case7MRow_1204_bind))
          (Packed53.rangeSplit 1206
            (Packed53.rangeOne case7MRow_1205_bind)
            (Packed53.rangeSplit 1207
              (Packed53.rangeOne case7MRow_1206_bind)
              (Packed53.rangeOne case7MRow_1207_bind))))
        (Packed53.rangeSplit 1210
          (Packed53.rangeSplit 1209
            (Packed53.rangeOne case7MRow_1208_bind)
            (Packed53.rangeOne case7MRow_1209_bind))
          (Packed53.rangeSplit 1211
            (Packed53.rangeOne case7MRow_1210_bind)
            (Packed53.rangeSplit 1212
              (Packed53.rangeOne case7MRow_1211_bind)
              (Packed53.rangeOne case7MRow_1212_bind))))))
    (Packed53.rangeSplit 1223
      (Packed53.rangeSplit 1218
        (Packed53.rangeSplit 1215
          (Packed53.rangeSplit 1214
            (Packed53.rangeOne case7MRow_1213_bind)
            (Packed53.rangeOne case7MRow_1214_bind))
          (Packed53.rangeSplit 1216
            (Packed53.rangeOne case7MRow_1215_bind)
            (Packed53.rangeSplit 1217
              (Packed53.rangeOne case7MRow_1216_bind)
              (Packed53.rangeOne case7MRow_1217_bind))))
        (Packed53.rangeSplit 1220
          (Packed53.rangeSplit 1219
            (Packed53.rangeOne case7MRow_1218_bind)
            (Packed53.rangeOne case7MRow_1219_bind))
          (Packed53.rangeSplit 1221
            (Packed53.rangeOne case7MRow_1220_bind)
            (Packed53.rangeSplit 1222
              (Packed53.rangeOne case7MRow_1221_bind)
              (Packed53.rangeOne case7MRow_1222_bind)))))
      (Packed53.rangeSplit 1228
        (Packed53.rangeSplit 1225
          (Packed53.rangeSplit 1224
            (Packed53.rangeOne case7MRow_1223_bind)
            (Packed53.rangeOne case7MRow_1224_bind))
          (Packed53.rangeSplit 1226
            (Packed53.rangeOne case7MRow_1225_bind)
            (Packed53.rangeSplit 1227
              (Packed53.rangeOne case7MRow_1226_bind)
              (Packed53.rangeOne case7MRow_1227_bind))))
        (Packed53.rangeSplit 1231
          (Packed53.rangeSplit 1229
            (Packed53.rangeOne case7MRow_1228_bind)
            (Packed53.rangeSplit 1230
              (Packed53.rangeOne case7MRow_1229_bind)
              (Packed53.rangeOne case7MRow_1230_bind)))
          (Packed53.rangeSplit 1232
            (Packed53.rangeOne case7MRow_1231_bind)
            (Packed53.rangeSplit 1233
              (Packed53.rangeOne case7MRow_1232_bind)
              (Packed53.rangeOne case7MRow_1233_bind)))))))

theorem case7Row_ok_c34 (i : ℕ) (h1 : 1193 ≤ i) (h2 : i < 1234) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_34.getD (i - 1193) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1213
    (Packed53.rangeSplit 1203
      (Packed53.rangeSplit 1198
        (Packed53.rangeSplit 1195
          (Packed53.rangeSplit 1194
            (Packed53.rangeOne case7Row_1193_ok)
            (Packed53.rangeOne case7Row_1194_ok))
          (Packed53.rangeSplit 1196
            (Packed53.rangeOne case7Row_1195_ok)
            (Packed53.rangeSplit 1197
              (Packed53.rangeOne case7Row_1196_ok)
              (Packed53.rangeOne case7Row_1197_ok))))
        (Packed53.rangeSplit 1200
          (Packed53.rangeSplit 1199
            (Packed53.rangeOne case7Row_1198_ok)
            (Packed53.rangeOne case7Row_1199_ok))
          (Packed53.rangeSplit 1201
            (Packed53.rangeOne case7Row_1200_ok)
            (Packed53.rangeSplit 1202
              (Packed53.rangeOne case7Row_1201_ok)
              (Packed53.rangeOne case7Row_1202_ok)))))
      (Packed53.rangeSplit 1208
        (Packed53.rangeSplit 1205
          (Packed53.rangeSplit 1204
            (Packed53.rangeOne case7Row_1203_ok)
            (Packed53.rangeOne case7Row_1204_ok))
          (Packed53.rangeSplit 1206
            (Packed53.rangeOne case7Row_1205_ok)
            (Packed53.rangeSplit 1207
              (Packed53.rangeOne case7Row_1206_ok)
              (Packed53.rangeOne case7Row_1207_ok))))
        (Packed53.rangeSplit 1210
          (Packed53.rangeSplit 1209
            (Packed53.rangeOne case7Row_1208_ok)
            (Packed53.rangeOne case7Row_1209_ok))
          (Packed53.rangeSplit 1211
            (Packed53.rangeOne case7Row_1210_ok)
            (Packed53.rangeSplit 1212
              (Packed53.rangeOne case7Row_1211_ok)
              (Packed53.rangeOne case7Row_1212_ok))))))
    (Packed53.rangeSplit 1223
      (Packed53.rangeSplit 1218
        (Packed53.rangeSplit 1215
          (Packed53.rangeSplit 1214
            (Packed53.rangeOne case7Row_1213_ok)
            (Packed53.rangeOne case7Row_1214_ok))
          (Packed53.rangeSplit 1216
            (Packed53.rangeOne case7Row_1215_ok)
            (Packed53.rangeSplit 1217
              (Packed53.rangeOne case7Row_1216_ok)
              (Packed53.rangeOne case7Row_1217_ok))))
        (Packed53.rangeSplit 1220
          (Packed53.rangeSplit 1219
            (Packed53.rangeOne case7Row_1218_ok)
            (Packed53.rangeOne case7Row_1219_ok))
          (Packed53.rangeSplit 1221
            (Packed53.rangeOne case7Row_1220_ok)
            (Packed53.rangeSplit 1222
              (Packed53.rangeOne case7Row_1221_ok)
              (Packed53.rangeOne case7Row_1222_ok)))))
      (Packed53.rangeSplit 1228
        (Packed53.rangeSplit 1225
          (Packed53.rangeSplit 1224
            (Packed53.rangeOne case7Row_1223_ok)
            (Packed53.rangeOne case7Row_1224_ok))
          (Packed53.rangeSplit 1226
            (Packed53.rangeOne case7Row_1225_ok)
            (Packed53.rangeSplit 1227
              (Packed53.rangeOne case7Row_1226_ok)
              (Packed53.rangeOne case7Row_1227_ok))))
        (Packed53.rangeSplit 1231
          (Packed53.rangeSplit 1229
            (Packed53.rangeOne case7Row_1228_ok)
            (Packed53.rangeSplit 1230
              (Packed53.rangeOne case7Row_1229_ok)
              (Packed53.rangeOne case7Row_1230_ok)))
          (Packed53.rangeSplit 1232
            (Packed53.rangeOne case7Row_1231_ok)
            (Packed53.rangeSplit 1233
              (Packed53.rangeOne case7Row_1232_ok)
              (Packed53.rangeOne case7Row_1233_ok)))))))

end Conjectures.Erdos.P931
