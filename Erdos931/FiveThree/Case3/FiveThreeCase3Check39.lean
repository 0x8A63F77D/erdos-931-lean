module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_1296 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1296_bind : case3MRow_1296 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1296_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1296 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1296_ok : checkLimbsB 32 4294967296 1009 1649 1296 0 (spComb 0 case3MRow_1296 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1297 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1297_bind : case3MRow_1297 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1297_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1297 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1297_ok : checkLimbsB 32 4294967296 1009 1649 1297 0 (spComb 0 case3MRow_1297 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1298 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1298_bind : case3MRow_1298 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1298_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1298 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1298_ok : checkLimbsB 32 4294967296 1009 1649 1298 0 (spComb 0 case3MRow_1298 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1299 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1299_bind : case3MRow_1299 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1299_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1299 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1299_ok : checkLimbsB 32 4294967296 1009 1649 1299 0 (spComb 0 case3MRow_1299 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1300 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1300_bind : case3MRow_1300 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1300_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1300 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1300_ok : checkLimbsB 32 4294967296 1009 1649 1300 0 (spComb 0 case3MRow_1300 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1301 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1301_bind : case3MRow_1301 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1301_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1301 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1301_ok : checkLimbsB 32 4294967296 1009 1649 1301 0 (spComb 0 case3MRow_1301 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1302 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1302_bind : case3MRow_1302 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1302_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1302 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1302_ok : checkLimbsB 32 4294967296 1009 1649 1302 0 (spComb 0 case3MRow_1302 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1303 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1303_bind : case3MRow_1303 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1303_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1303 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1303_ok : checkLimbsB 32 4294967296 1009 1649 1303 0 (spComb 0 case3MRow_1303 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1304 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1304_bind : case3MRow_1304 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1304_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1304 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1304_ok : checkLimbsB 32 4294967296 1009 1649 1304 0 (spComb 0 case3MRow_1304 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1305 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1305_bind : case3MRow_1305 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1305_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1305 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1305_ok : checkLimbsB 32 4294967296 1009 1649 1305 0 (spComb 0 case3MRow_1305 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1306 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1306_bind : case3MRow_1306 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1306_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1306 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1306_ok : checkLimbsB 32 4294967296 1009 1649 1306 0 (spComb 0 case3MRow_1306 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1307 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1307_bind : case3MRow_1307 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1307_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1307 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1307_ok : checkLimbsB 32 4294967296 1009 1649 1307 0 (spComb 0 case3MRow_1307 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1308 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1308_bind : case3MRow_1308 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1308_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1308 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1308_ok : checkLimbsB 32 4294967296 1009 1649 1308 0 (spComb 0 case3MRow_1308 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1309 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1309_bind : case3MRow_1309 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1309_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1309 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1309_ok : checkLimbsB 32 4294967296 1009 1649 1309 0 (spComb 0 case3MRow_1309 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1310 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1310_bind : case3MRow_1310 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1310_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1310 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1310_ok : checkLimbsB 32 4294967296 1009 1649 1310 0 (spComb 0 case3MRow_1310 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1311 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1311_bind : case3MRow_1311 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1311_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1311 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1311_ok : checkLimbsB 32 4294967296 1009 1649 1311 0 (spComb 0 case3MRow_1311 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1312 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1312_bind : case3MRow_1312 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1312_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1312 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1312_ok : checkLimbsB 32 4294967296 1009 1649 1312 0 (spComb 0 case3MRow_1312 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1313 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1313_bind : case3MRow_1313 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1313_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1313 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1313_ok : checkLimbsB 32 4294967296 1009 1649 1313 0 (spComb 0 case3MRow_1313 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1314 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1314_bind : case3MRow_1314 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1314_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1314 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1314_ok : checkLimbsB 32 4294967296 1009 1649 1314 0 (spComb 0 case3MRow_1314 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1315 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1315_bind : case3MRow_1315 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1315_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1315 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1315_ok : checkLimbsB 32 4294967296 1009 1649 1315 0 (spComb 0 case3MRow_1315 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1316 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1316_bind : case3MRow_1316 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1316_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1316 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1316_ok : checkLimbsB 32 4294967296 1009 1649 1316 0 (spComb 0 case3MRow_1316 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1317 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1317_bind : case3MRow_1317 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1317_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1317 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1317_ok : checkLimbsB 32 4294967296 1009 1649 1317 0 (spComb 0 case3MRow_1317 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1318 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1318_bind : case3MRow_1318 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1318_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1318 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1318_ok : checkLimbsB 32 4294967296 1009 1649 1318 0 (spComb 0 case3MRow_1318 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1319 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1319_bind : case3MRow_1319 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1319_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1319 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1319_ok : checkLimbsB 32 4294967296 1009 1649 1319 0 (spComb 0 case3MRow_1319 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1320 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1320_bind : case3MRow_1320 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1320_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1320 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1320_ok : checkLimbsB 32 4294967296 1009 1649 1320 0 (spComb 0 case3MRow_1320 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1321 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1321_bind : case3MRow_1321 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1321_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1321 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1321_ok : checkLimbsB 32 4294967296 1009 1649 1321 0 (spComb 0 case3MRow_1321 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1322 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1322_bind : case3MRow_1322 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1322_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1322 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1322_ok : checkLimbsB 32 4294967296 1009 1649 1322 0 (spComb 0 case3MRow_1322 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1323 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1323_bind : case3MRow_1323 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1323_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1323 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1323_ok : checkLimbsB 32 4294967296 1009 1649 1323 0 (spComb 0 case3MRow_1323 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1324 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1324_bind : case3MRow_1324 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1324_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1324 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1324_ok : checkLimbsB 32 4294967296 1009 1649 1324 0 (spComb 0 case3MRow_1324 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1325 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1325_bind : case3MRow_1325 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1325_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1325 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1325_ok : checkLimbsB 32 4294967296 1009 1649 1325 0 (spComb 0 case3MRow_1325 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1326 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1326_bind : case3MRow_1326 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1326_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1326 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1326_ok : checkLimbsB 32 4294967296 1009 1649 1326 0 (spComb 0 case3MRow_1326 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1327 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1327_bind : case3MRow_1327 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1327_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1327 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1327_ok : checkLimbsB 32 4294967296 1009 1649 1327 0 (spComb 0 case3MRow_1327 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1328 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1328_bind : case3MRow_1328 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1328_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1328 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1328_ok : checkLimbsB 32 4294967296 1009 1649 1328 0 (spComb 0 case3MRow_1328 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1329 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1329_bind : case3MRow_1329 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1329_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1329 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1329_ok : checkLimbsB 32 4294967296 1009 1649 1329 0 (spComb 0 case3MRow_1329 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1330 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1330_bind : case3MRow_1330 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1330_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1330 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1330_ok : checkLimbsB 32 4294967296 1009 1649 1330 0 (spComb 0 case3MRow_1330 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1331 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1331_bind : case3MRow_1331 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1331_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1331 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1331_ok : checkLimbsB 32 4294967296 1009 1649 1331 0 (spComb 0 case3MRow_1331 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1332 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1332_bind : case3MRow_1332 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1332_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1332 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1332_ok : checkLimbsB 32 4294967296 1009 1649 1332 0 (spComb 0 case3MRow_1332 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1333 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1333_bind : case3MRow_1333 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1333_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1333 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1333_ok : checkLimbsB 32 4294967296 1009 1649 1333 0 (spComb 0 case3MRow_1333 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1334 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1334_bind : case3MRow_1334 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1334_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1334 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1334_ok : checkLimbsB 32 4294967296 1009 1649 1334 0 (spComb 0 case3MRow_1334 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_39 : List (List ℕ) := [
  case3MRow_1296, case3MRow_1297, case3MRow_1298, case3MRow_1299, case3MRow_1300, case3MRow_1301, case3MRow_1302, case3MRow_1303,
  case3MRow_1304, case3MRow_1305, case3MRow_1306, case3MRow_1307, case3MRow_1308, case3MRow_1309, case3MRow_1310, case3MRow_1311,
  case3MRow_1312, case3MRow_1313, case3MRow_1314, case3MRow_1315, case3MRow_1316, case3MRow_1317, case3MRow_1318, case3MRow_1319,
  case3MRow_1320, case3MRow_1321, case3MRow_1322, case3MRow_1323, case3MRow_1324, case3MRow_1325, case3MRow_1326, case3MRow_1327,
  case3MRow_1328, case3MRow_1329, case3MRow_1330, case3MRow_1331, case3MRow_1332, case3MRow_1333, case3MRow_1334
]
theorem case3MRows_39_len : case3MRows_39.length = 39 := by simp only [case3MRows_39, List.length_cons, List.length_nil]

theorem case3NBound_c39 (i : ℕ) (h1 : 1296 ≤ i) (h2 : i < 1335) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1315
    (Packed53.rangeSplit 1305
      (Packed53.rangeSplit 1300
        (Packed53.rangeSplit 1298
          (Packed53.rangeSplit 1297
            (Packed53.rangeOne case3NBound_1296_ok)
            (Packed53.rangeOne case3NBound_1297_ok))
          (Packed53.rangeSplit 1299
            (Packed53.rangeOne case3NBound_1298_ok)
            (Packed53.rangeOne case3NBound_1299_ok)))
        (Packed53.rangeSplit 1302
          (Packed53.rangeSplit 1301
            (Packed53.rangeOne case3NBound_1300_ok)
            (Packed53.rangeOne case3NBound_1301_ok))
          (Packed53.rangeSplit 1303
            (Packed53.rangeOne case3NBound_1302_ok)
            (Packed53.rangeSplit 1304
              (Packed53.rangeOne case3NBound_1303_ok)
              (Packed53.rangeOne case3NBound_1304_ok)))))
      (Packed53.rangeSplit 1310
        (Packed53.rangeSplit 1307
          (Packed53.rangeSplit 1306
            (Packed53.rangeOne case3NBound_1305_ok)
            (Packed53.rangeOne case3NBound_1306_ok))
          (Packed53.rangeSplit 1308
            (Packed53.rangeOne case3NBound_1307_ok)
            (Packed53.rangeSplit 1309
              (Packed53.rangeOne case3NBound_1308_ok)
              (Packed53.rangeOne case3NBound_1309_ok))))
        (Packed53.rangeSplit 1312
          (Packed53.rangeSplit 1311
            (Packed53.rangeOne case3NBound_1310_ok)
            (Packed53.rangeOne case3NBound_1311_ok))
          (Packed53.rangeSplit 1313
            (Packed53.rangeOne case3NBound_1312_ok)
            (Packed53.rangeSplit 1314
              (Packed53.rangeOne case3NBound_1313_ok)
              (Packed53.rangeOne case3NBound_1314_ok))))))
    (Packed53.rangeSplit 1325
      (Packed53.rangeSplit 1320
        (Packed53.rangeSplit 1317
          (Packed53.rangeSplit 1316
            (Packed53.rangeOne case3NBound_1315_ok)
            (Packed53.rangeOne case3NBound_1316_ok))
          (Packed53.rangeSplit 1318
            (Packed53.rangeOne case3NBound_1317_ok)
            (Packed53.rangeSplit 1319
              (Packed53.rangeOne case3NBound_1318_ok)
              (Packed53.rangeOne case3NBound_1319_ok))))
        (Packed53.rangeSplit 1322
          (Packed53.rangeSplit 1321
            (Packed53.rangeOne case3NBound_1320_ok)
            (Packed53.rangeOne case3NBound_1321_ok))
          (Packed53.rangeSplit 1323
            (Packed53.rangeOne case3NBound_1322_ok)
            (Packed53.rangeSplit 1324
              (Packed53.rangeOne case3NBound_1323_ok)
              (Packed53.rangeOne case3NBound_1324_ok)))))
      (Packed53.rangeSplit 1330
        (Packed53.rangeSplit 1327
          (Packed53.rangeSplit 1326
            (Packed53.rangeOne case3NBound_1325_ok)
            (Packed53.rangeOne case3NBound_1326_ok))
          (Packed53.rangeSplit 1328
            (Packed53.rangeOne case3NBound_1327_ok)
            (Packed53.rangeSplit 1329
              (Packed53.rangeOne case3NBound_1328_ok)
              (Packed53.rangeOne case3NBound_1329_ok))))
        (Packed53.rangeSplit 1332
          (Packed53.rangeSplit 1331
            (Packed53.rangeOne case3NBound_1330_ok)
            (Packed53.rangeOne case3NBound_1331_ok))
          (Packed53.rangeSplit 1333
            (Packed53.rangeOne case3NBound_1332_ok)
            (Packed53.rangeSplit 1334
              (Packed53.rangeOne case3NBound_1333_ok)
              (Packed53.rangeOne case3NBound_1334_ok)))))))

theorem case3MRow_bind_c39 (i : ℕ) (h1 : 1296 ≤ i) (h2 : i < 1335) :
    case3MRows_39.getD (i - 1296) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1315
    (Packed53.rangeSplit 1305
      (Packed53.rangeSplit 1300
        (Packed53.rangeSplit 1298
          (Packed53.rangeSplit 1297
            (Packed53.rangeOne case3MRow_1296_bind)
            (Packed53.rangeOne case3MRow_1297_bind))
          (Packed53.rangeSplit 1299
            (Packed53.rangeOne case3MRow_1298_bind)
            (Packed53.rangeOne case3MRow_1299_bind)))
        (Packed53.rangeSplit 1302
          (Packed53.rangeSplit 1301
            (Packed53.rangeOne case3MRow_1300_bind)
            (Packed53.rangeOne case3MRow_1301_bind))
          (Packed53.rangeSplit 1303
            (Packed53.rangeOne case3MRow_1302_bind)
            (Packed53.rangeSplit 1304
              (Packed53.rangeOne case3MRow_1303_bind)
              (Packed53.rangeOne case3MRow_1304_bind)))))
      (Packed53.rangeSplit 1310
        (Packed53.rangeSplit 1307
          (Packed53.rangeSplit 1306
            (Packed53.rangeOne case3MRow_1305_bind)
            (Packed53.rangeOne case3MRow_1306_bind))
          (Packed53.rangeSplit 1308
            (Packed53.rangeOne case3MRow_1307_bind)
            (Packed53.rangeSplit 1309
              (Packed53.rangeOne case3MRow_1308_bind)
              (Packed53.rangeOne case3MRow_1309_bind))))
        (Packed53.rangeSplit 1312
          (Packed53.rangeSplit 1311
            (Packed53.rangeOne case3MRow_1310_bind)
            (Packed53.rangeOne case3MRow_1311_bind))
          (Packed53.rangeSplit 1313
            (Packed53.rangeOne case3MRow_1312_bind)
            (Packed53.rangeSplit 1314
              (Packed53.rangeOne case3MRow_1313_bind)
              (Packed53.rangeOne case3MRow_1314_bind))))))
    (Packed53.rangeSplit 1325
      (Packed53.rangeSplit 1320
        (Packed53.rangeSplit 1317
          (Packed53.rangeSplit 1316
            (Packed53.rangeOne case3MRow_1315_bind)
            (Packed53.rangeOne case3MRow_1316_bind))
          (Packed53.rangeSplit 1318
            (Packed53.rangeOne case3MRow_1317_bind)
            (Packed53.rangeSplit 1319
              (Packed53.rangeOne case3MRow_1318_bind)
              (Packed53.rangeOne case3MRow_1319_bind))))
        (Packed53.rangeSplit 1322
          (Packed53.rangeSplit 1321
            (Packed53.rangeOne case3MRow_1320_bind)
            (Packed53.rangeOne case3MRow_1321_bind))
          (Packed53.rangeSplit 1323
            (Packed53.rangeOne case3MRow_1322_bind)
            (Packed53.rangeSplit 1324
              (Packed53.rangeOne case3MRow_1323_bind)
              (Packed53.rangeOne case3MRow_1324_bind)))))
      (Packed53.rangeSplit 1330
        (Packed53.rangeSplit 1327
          (Packed53.rangeSplit 1326
            (Packed53.rangeOne case3MRow_1325_bind)
            (Packed53.rangeOne case3MRow_1326_bind))
          (Packed53.rangeSplit 1328
            (Packed53.rangeOne case3MRow_1327_bind)
            (Packed53.rangeSplit 1329
              (Packed53.rangeOne case3MRow_1328_bind)
              (Packed53.rangeOne case3MRow_1329_bind))))
        (Packed53.rangeSplit 1332
          (Packed53.rangeSplit 1331
            (Packed53.rangeOne case3MRow_1330_bind)
            (Packed53.rangeOne case3MRow_1331_bind))
          (Packed53.rangeSplit 1333
            (Packed53.rangeOne case3MRow_1332_bind)
            (Packed53.rangeSplit 1334
              (Packed53.rangeOne case3MRow_1333_bind)
              (Packed53.rangeOne case3MRow_1334_bind)))))))

theorem case3Row_ok_c39 (i : ℕ) (h1 : 1296 ≤ i) (h2 : i < 1335) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_39.getD (i - 1296) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1315
    (Packed53.rangeSplit 1305
      (Packed53.rangeSplit 1300
        (Packed53.rangeSplit 1298
          (Packed53.rangeSplit 1297
            (Packed53.rangeOne case3Row_1296_ok)
            (Packed53.rangeOne case3Row_1297_ok))
          (Packed53.rangeSplit 1299
            (Packed53.rangeOne case3Row_1298_ok)
            (Packed53.rangeOne case3Row_1299_ok)))
        (Packed53.rangeSplit 1302
          (Packed53.rangeSplit 1301
            (Packed53.rangeOne case3Row_1300_ok)
            (Packed53.rangeOne case3Row_1301_ok))
          (Packed53.rangeSplit 1303
            (Packed53.rangeOne case3Row_1302_ok)
            (Packed53.rangeSplit 1304
              (Packed53.rangeOne case3Row_1303_ok)
              (Packed53.rangeOne case3Row_1304_ok)))))
      (Packed53.rangeSplit 1310
        (Packed53.rangeSplit 1307
          (Packed53.rangeSplit 1306
            (Packed53.rangeOne case3Row_1305_ok)
            (Packed53.rangeOne case3Row_1306_ok))
          (Packed53.rangeSplit 1308
            (Packed53.rangeOne case3Row_1307_ok)
            (Packed53.rangeSplit 1309
              (Packed53.rangeOne case3Row_1308_ok)
              (Packed53.rangeOne case3Row_1309_ok))))
        (Packed53.rangeSplit 1312
          (Packed53.rangeSplit 1311
            (Packed53.rangeOne case3Row_1310_ok)
            (Packed53.rangeOne case3Row_1311_ok))
          (Packed53.rangeSplit 1313
            (Packed53.rangeOne case3Row_1312_ok)
            (Packed53.rangeSplit 1314
              (Packed53.rangeOne case3Row_1313_ok)
              (Packed53.rangeOne case3Row_1314_ok))))))
    (Packed53.rangeSplit 1325
      (Packed53.rangeSplit 1320
        (Packed53.rangeSplit 1317
          (Packed53.rangeSplit 1316
            (Packed53.rangeOne case3Row_1315_ok)
            (Packed53.rangeOne case3Row_1316_ok))
          (Packed53.rangeSplit 1318
            (Packed53.rangeOne case3Row_1317_ok)
            (Packed53.rangeSplit 1319
              (Packed53.rangeOne case3Row_1318_ok)
              (Packed53.rangeOne case3Row_1319_ok))))
        (Packed53.rangeSplit 1322
          (Packed53.rangeSplit 1321
            (Packed53.rangeOne case3Row_1320_ok)
            (Packed53.rangeOne case3Row_1321_ok))
          (Packed53.rangeSplit 1323
            (Packed53.rangeOne case3Row_1322_ok)
            (Packed53.rangeSplit 1324
              (Packed53.rangeOne case3Row_1323_ok)
              (Packed53.rangeOne case3Row_1324_ok)))))
      (Packed53.rangeSplit 1330
        (Packed53.rangeSplit 1327
          (Packed53.rangeSplit 1326
            (Packed53.rangeOne case3Row_1325_ok)
            (Packed53.rangeOne case3Row_1326_ok))
          (Packed53.rangeSplit 1328
            (Packed53.rangeOne case3Row_1327_ok)
            (Packed53.rangeSplit 1329
              (Packed53.rangeOne case3Row_1328_ok)
              (Packed53.rangeOne case3Row_1329_ok))))
        (Packed53.rangeSplit 1332
          (Packed53.rangeSplit 1331
            (Packed53.rangeOne case3Row_1330_ok)
            (Packed53.rangeOne case3Row_1331_ok))
          (Packed53.rangeSplit 1333
            (Packed53.rangeOne case3Row_1332_ok)
            (Packed53.rangeSplit 1334
              (Packed53.rangeOne case3Row_1333_ok)
              (Packed53.rangeOne case3Row_1334_ok)))))))

end Conjectures.Erdos.P931
