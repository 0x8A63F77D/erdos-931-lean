module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1260 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1260_bind : case9MRow_1260 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1260_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1260 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1260_ok : checkLimbsB 32 4294967296 1009 1919 1260 0 (spComb 0 case9MRow_1260 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1261 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1261_bind : case9MRow_1261 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1261_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1261 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1261_ok : checkLimbsB 32 4294967296 1009 1919 1261 0 (spComb 0 case9MRow_1261 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1262 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1262_bind : case9MRow_1262 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1262_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1262 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1262_ok : checkLimbsB 32 4294967296 1009 1919 1262 0 (spComb 0 case9MRow_1262 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1263 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1263_bind : case9MRow_1263 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1263_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1263 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1263_ok : checkLimbsB 32 4294967296 1009 1919 1263 0 (spComb 0 case9MRow_1263 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1264 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1264_bind : case9MRow_1264 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1264_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1264 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1264_ok : checkLimbsB 32 4294967296 1009 1919 1264 0 (spComb 0 case9MRow_1264 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1265 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1265_bind : case9MRow_1265 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1265_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1265 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1265_ok : checkLimbsB 32 4294967296 1009 1919 1265 0 (spComb 0 case9MRow_1265 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1266 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1266_bind : case9MRow_1266 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1266_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1266 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1266_ok : checkLimbsB 32 4294967296 1009 1919 1266 0 (spComb 0 case9MRow_1266 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1267 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1267_bind : case9MRow_1267 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1267_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1267 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1267_ok : checkLimbsB 32 4294967296 1009 1919 1267 0 (spComb 0 case9MRow_1267 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1268 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1268_bind : case9MRow_1268 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1268_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1268 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1268_ok : checkLimbsB 32 4294967296 1009 1919 1268 0 (spComb 0 case9MRow_1268 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1269 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1269_bind : case9MRow_1269 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1269_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1269 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1269_ok : checkLimbsB 32 4294967296 1009 1919 1269 0 (spComb 0 case9MRow_1269 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1270 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1270_bind : case9MRow_1270 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1270_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1270 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1270_ok : checkLimbsB 32 4294967296 1009 1919 1270 0 (spComb 0 case9MRow_1270 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1271 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1271_bind : case9MRow_1271 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1271_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1271 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1271_ok : checkLimbsB 32 4294967296 1009 1919 1271 0 (spComb 0 case9MRow_1271 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1272 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1272_bind : case9MRow_1272 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1272_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1272 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1272_ok : checkLimbsB 32 4294967296 1009 1919 1272 0 (spComb 0 case9MRow_1272 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1273 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1273_bind : case9MRow_1273 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1273_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1273 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1273_ok : checkLimbsB 32 4294967296 1009 1919 1273 0 (spComb 0 case9MRow_1273 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1274 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1274_bind : case9MRow_1274 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1274_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1274 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1274_ok : checkLimbsB 32 4294967296 1009 1919 1274 0 (spComb 0 case9MRow_1274 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1275 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1275_bind : case9MRow_1275 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1275_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1275 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1275_ok : checkLimbsB 32 4294967296 1009 1919 1275 0 (spComb 0 case9MRow_1275 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1276 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1276_bind : case9MRow_1276 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1276_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1276 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1276_ok : checkLimbsB 32 4294967296 1009 1919 1276 0 (spComb 0 case9MRow_1276 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1277 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1277_bind : case9MRow_1277 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1277_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1277 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1277_ok : checkLimbsB 32 4294967296 1009 1919 1277 0 (spComb 0 case9MRow_1277 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
