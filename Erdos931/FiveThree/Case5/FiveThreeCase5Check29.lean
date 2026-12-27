module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_1309 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1309_bind : case5MRow_1309 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1309_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1309 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1309_ok : checkLimbsB 32 4294967296 1009 1397 1309 0 (spComb 0 case5MRow_1309 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1310 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1310_bind : case5MRow_1310 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1310_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1310 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1310_ok : checkLimbsB 32 4294967296 1009 1397 1310 0 (spComb 0 case5MRow_1310 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1311 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1311_bind : case5MRow_1311 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1311_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1311 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1311_ok : checkLimbsB 32 4294967296 1009 1397 1311 0 (spComb 0 case5MRow_1311 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1312 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1312_bind : case5MRow_1312 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1312_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1312 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1312_ok : checkLimbsB 32 4294967296 1009 1397 1312 0 (spComb 0 case5MRow_1312 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1313 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1313_bind : case5MRow_1313 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1313_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1313 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1313_ok : checkLimbsB 32 4294967296 1009 1397 1313 0 (spComb 0 case5MRow_1313 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1314 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1314_bind : case5MRow_1314 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1314_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1314 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1314_ok : checkLimbsB 32 4294967296 1009 1397 1314 0 (spComb 0 case5MRow_1314 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1315 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1315_bind : case5MRow_1315 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1315_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1315 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1315_ok : checkLimbsB 32 4294967296 1009 1397 1315 0 (spComb 0 case5MRow_1315 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1316 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1316_bind : case5MRow_1316 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1316_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1316 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1316_ok : checkLimbsB 32 4294967296 1009 1397 1316 0 (spComb 0 case5MRow_1316 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1317 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1317_bind : case5MRow_1317 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1317_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1317 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1317_ok : checkLimbsB 32 4294967296 1009 1397 1317 0 (spComb 0 case5MRow_1317 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1318 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1318_bind : case5MRow_1318 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1318_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1318 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1318_ok : checkLimbsB 32 4294967296 1009 1397 1318 0 (spComb 0 case5MRow_1318 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1319 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1319_bind : case5MRow_1319 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1319_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1319 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1319_ok : checkLimbsB 32 4294967296 1009 1397 1319 0 (spComb 0 case5MRow_1319 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1320 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1320_bind : case5MRow_1320 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1320_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1320 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1320_ok : checkLimbsB 32 4294967296 1009 1397 1320 0 (spComb 0 case5MRow_1320 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1321 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1321_bind : case5MRow_1321 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1321_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1321 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1321_ok : checkLimbsB 32 4294967296 1009 1397 1321 0 (spComb 0 case5MRow_1321 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1322 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1322_bind : case5MRow_1322 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1322_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1322 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1322_ok : checkLimbsB 32 4294967296 1009 1397 1322 0 (spComb 0 case5MRow_1322 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1323 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1323_bind : case5MRow_1323 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1323_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1323 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1323_ok : checkLimbsB 32 4294967296 1009 1397 1323 0 (spComb 0 case5MRow_1323 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1324 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1324_bind : case5MRow_1324 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1324_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1324 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1324_ok : checkLimbsB 32 4294967296 1009 1397 1324 0 (spComb 0 case5MRow_1324 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1325 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1325_bind : case5MRow_1325 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1325_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1325 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1325_ok : checkLimbsB 32 4294967296 1009 1397 1325 0 (spComb 0 case5MRow_1325 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1326 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1326_bind : case5MRow_1326 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1326_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1326 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1326_ok : checkLimbsB 32 4294967296 1009 1397 1326 0 (spComb 0 case5MRow_1326 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1327 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1327_bind : case5MRow_1327 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1327_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1327 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1327_ok : checkLimbsB 32 4294967296 1009 1397 1327 0 (spComb 0 case5MRow_1327 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1328 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1328_bind : case5MRow_1328 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1328_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1328 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1328_ok : checkLimbsB 32 4294967296 1009 1397 1328 0 (spComb 0 case5MRow_1328 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1329 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1329_bind : case5MRow_1329 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1329_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1329 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1329_ok : checkLimbsB 32 4294967296 1009 1397 1329 0 (spComb 0 case5MRow_1329 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1330 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1330_bind : case5MRow_1330 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1330_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1330 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1330_ok : checkLimbsB 32 4294967296 1009 1397 1330 0 (spComb 0 case5MRow_1330 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1331 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1331_bind : case5MRow_1331 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1331_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1331 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1331_ok : checkLimbsB 32 4294967296 1009 1397 1331 0 (spComb 0 case5MRow_1331 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1332 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1332_bind : case5MRow_1332 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1332_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1332 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1332_ok : checkLimbsB 32 4294967296 1009 1397 1332 0 (spComb 0 case5MRow_1332 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1333 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1333_bind : case5MRow_1333 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1333_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1333 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1333_ok : checkLimbsB 32 4294967296 1009 1397 1333 0 (spComb 0 case5MRow_1333 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1334 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1334_bind : case5MRow_1334 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1334_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1334 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1334_ok : checkLimbsB 32 4294967296 1009 1397 1334 0 (spComb 0 case5MRow_1334 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1335 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1335_bind : case5MRow_1335 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1335_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1335 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1335_ok : checkLimbsB 32 4294967296 1009 1397 1335 0 (spComb 0 case5MRow_1335 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1336 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1336_bind : case5MRow_1336 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1336_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1336 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1336_ok : checkLimbsB 32 4294967296 1009 1397 1336 0 (spComb 0 case5MRow_1336 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1337 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1337_bind : case5MRow_1337 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1337_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1337 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1337_ok : checkLimbsB 32 4294967296 1009 1397 1337 0 (spComb 0 case5MRow_1337 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1338 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1338_bind : case5MRow_1338 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1338_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1338 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1338_ok : checkLimbsB 32 4294967296 1009 1397 1338 0 (spComb 0 case5MRow_1338 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1339 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1339_bind : case5MRow_1339 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1339_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1339 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1339_ok : checkLimbsB 32 4294967296 1009 1397 1339 0 (spComb 0 case5MRow_1339 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1340 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1340_bind : case5MRow_1340 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1340_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1340 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1340_ok : checkLimbsB 32 4294967296 1009 1397 1340 0 (spComb 0 case5MRow_1340 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1341 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1341_bind : case5MRow_1341 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1341_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1341 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1341_ok : checkLimbsB 32 4294967296 1009 1397 1341 0 (spComb 0 case5MRow_1341 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1342 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1342_bind : case5MRow_1342 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1342_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1342 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1342_ok : checkLimbsB 32 4294967296 1009 1397 1342 0 (spComb 0 case5MRow_1342 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1343 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1343_bind : case5MRow_1343 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1343_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1343 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1343_ok : checkLimbsB 32 4294967296 1009 1397 1343 0 (spComb 0 case5MRow_1343 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1344 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1344_bind : case5MRow_1344 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1344_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1344 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1344_ok : checkLimbsB 32 4294967296 1009 1397 1344 0 (spComb 0 case5MRow_1344 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1345 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1345_bind : case5MRow_1345 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1345_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1345 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1345_ok : checkLimbsB 32 4294967296 1009 1397 1345 0 (spComb 0 case5MRow_1345 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1346 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1346_bind : case5MRow_1346 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1346_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1346 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1346_ok : checkLimbsB 32 4294967296 1009 1397 1346 0 (spComb 0 case5MRow_1346 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1347 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1347_bind : case5MRow_1347 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1347_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1347 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1347_ok : checkLimbsB 32 4294967296 1009 1397 1347 0 (spComb 0 case5MRow_1347 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1348 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1348_bind : case5MRow_1348 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1348_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1348 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1348_ok : checkLimbsB 32 4294967296 1009 1397 1348 0 (spComb 0 case5MRow_1348 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1349 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1349_bind : case5MRow_1349 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1349_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1349 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1349_ok : checkLimbsB 32 4294967296 1009 1397 1349 0 (spComb 0 case5MRow_1349 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1350 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1350_bind : case5MRow_1350 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1350_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1350 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1350_ok : checkLimbsB 32 4294967296 1009 1397 1350 0 (spComb 0 case5MRow_1350 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1351 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1351_bind : case5MRow_1351 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1351_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1351 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1351_ok : checkLimbsB 32 4294967296 1009 1397 1351 0 (spComb 0 case5MRow_1351 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1352 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1352_bind : case5MRow_1352 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1352_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1352 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1352_ok : checkLimbsB 32 4294967296 1009 1397 1352 0 (spComb 0 case5MRow_1352 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1353 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1353_bind : case5MRow_1353 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1353_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1353 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1353_ok : checkLimbsB 32 4294967296 1009 1397 1353 0 (spComb 0 case5MRow_1353 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1354 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1354_bind : case5MRow_1354 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1354_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1354 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1354_ok : checkLimbsB 32 4294967296 1009 1397 1354 0 (spComb 0 case5MRow_1354 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1355 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1355_bind : case5MRow_1355 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1355_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1355 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1355_ok : checkLimbsB 32 4294967296 1009 1397 1355 0 (spComb 0 case5MRow_1355 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1356 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1356_bind : case5MRow_1356 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1356_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1356 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1356_ok : checkLimbsB 32 4294967296 1009 1397 1356 0 (spComb 0 case5MRow_1356 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1357 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1357_bind : case5MRow_1357 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1357_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1357 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1357_ok : checkLimbsB 32 4294967296 1009 1397 1357 0 (spComb 0 case5MRow_1357 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1358 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1358_bind : case5MRow_1358 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1358_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1358 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1358_ok : checkLimbsB 32 4294967296 1009 1397 1358 0 (spComb 0 case5MRow_1358 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_29 : List (List ℕ) := [
  case5MRow_1309, case5MRow_1310, case5MRow_1311, case5MRow_1312, case5MRow_1313, case5MRow_1314, case5MRow_1315, case5MRow_1316,
  case5MRow_1317, case5MRow_1318, case5MRow_1319, case5MRow_1320, case5MRow_1321, case5MRow_1322, case5MRow_1323, case5MRow_1324,
  case5MRow_1325, case5MRow_1326, case5MRow_1327, case5MRow_1328, case5MRow_1329, case5MRow_1330, case5MRow_1331, case5MRow_1332,
  case5MRow_1333, case5MRow_1334, case5MRow_1335, case5MRow_1336, case5MRow_1337, case5MRow_1338, case5MRow_1339, case5MRow_1340,
  case5MRow_1341, case5MRow_1342, case5MRow_1343, case5MRow_1344, case5MRow_1345, case5MRow_1346, case5MRow_1347, case5MRow_1348,
  case5MRow_1349, case5MRow_1350, case5MRow_1351, case5MRow_1352, case5MRow_1353, case5MRow_1354, case5MRow_1355, case5MRow_1356,
  case5MRow_1357, case5MRow_1358
]
theorem case5MRows_29_len : case5MRows_29.length = 50 := by simp only [case5MRows_29, List.length_cons, List.length_nil]

theorem case5NBound_c29 (i : ℕ) (h1 : 1309 ≤ i) (h2 : i < 1359) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1334
    (Packed53.rangeSplit 1321
      (Packed53.rangeSplit 1315
        (Packed53.rangeSplit 1312
          (Packed53.rangeSplit 1310
            (Packed53.rangeOne case5NBound_1309_ok)
            (Packed53.rangeSplit 1311
              (Packed53.rangeOne case5NBound_1310_ok)
              (Packed53.rangeOne case5NBound_1311_ok)))
          (Packed53.rangeSplit 1313
            (Packed53.rangeOne case5NBound_1312_ok)
            (Packed53.rangeSplit 1314
              (Packed53.rangeOne case5NBound_1313_ok)
              (Packed53.rangeOne case5NBound_1314_ok))))
        (Packed53.rangeSplit 1318
          (Packed53.rangeSplit 1316
            (Packed53.rangeOne case5NBound_1315_ok)
            (Packed53.rangeSplit 1317
              (Packed53.rangeOne case5NBound_1316_ok)
              (Packed53.rangeOne case5NBound_1317_ok)))
          (Packed53.rangeSplit 1319
            (Packed53.rangeOne case5NBound_1318_ok)
            (Packed53.rangeSplit 1320
              (Packed53.rangeOne case5NBound_1319_ok)
              (Packed53.rangeOne case5NBound_1320_ok)))))
      (Packed53.rangeSplit 1327
        (Packed53.rangeSplit 1324
          (Packed53.rangeSplit 1322
            (Packed53.rangeOne case5NBound_1321_ok)
            (Packed53.rangeSplit 1323
              (Packed53.rangeOne case5NBound_1322_ok)
              (Packed53.rangeOne case5NBound_1323_ok)))
          (Packed53.rangeSplit 1325
            (Packed53.rangeOne case5NBound_1324_ok)
            (Packed53.rangeSplit 1326
              (Packed53.rangeOne case5NBound_1325_ok)
              (Packed53.rangeOne case5NBound_1326_ok))))
        (Packed53.rangeSplit 1330
          (Packed53.rangeSplit 1328
            (Packed53.rangeOne case5NBound_1327_ok)
            (Packed53.rangeSplit 1329
              (Packed53.rangeOne case5NBound_1328_ok)
              (Packed53.rangeOne case5NBound_1329_ok)))
          (Packed53.rangeSplit 1332
            (Packed53.rangeSplit 1331
              (Packed53.rangeOne case5NBound_1330_ok)
              (Packed53.rangeOne case5NBound_1331_ok))
            (Packed53.rangeSplit 1333
              (Packed53.rangeOne case5NBound_1332_ok)
              (Packed53.rangeOne case5NBound_1333_ok))))))
    (Packed53.rangeSplit 1346
      (Packed53.rangeSplit 1340
        (Packed53.rangeSplit 1337
          (Packed53.rangeSplit 1335
            (Packed53.rangeOne case5NBound_1334_ok)
            (Packed53.rangeSplit 1336
              (Packed53.rangeOne case5NBound_1335_ok)
              (Packed53.rangeOne case5NBound_1336_ok)))
          (Packed53.rangeSplit 1338
            (Packed53.rangeOne case5NBound_1337_ok)
            (Packed53.rangeSplit 1339
              (Packed53.rangeOne case5NBound_1338_ok)
              (Packed53.rangeOne case5NBound_1339_ok))))
        (Packed53.rangeSplit 1343
          (Packed53.rangeSplit 1341
            (Packed53.rangeOne case5NBound_1340_ok)
            (Packed53.rangeSplit 1342
              (Packed53.rangeOne case5NBound_1341_ok)
              (Packed53.rangeOne case5NBound_1342_ok)))
          (Packed53.rangeSplit 1344
            (Packed53.rangeOne case5NBound_1343_ok)
            (Packed53.rangeSplit 1345
              (Packed53.rangeOne case5NBound_1344_ok)
              (Packed53.rangeOne case5NBound_1345_ok)))))
      (Packed53.rangeSplit 1352
        (Packed53.rangeSplit 1349
          (Packed53.rangeSplit 1347
            (Packed53.rangeOne case5NBound_1346_ok)
            (Packed53.rangeSplit 1348
              (Packed53.rangeOne case5NBound_1347_ok)
              (Packed53.rangeOne case5NBound_1348_ok)))
          (Packed53.rangeSplit 1350
            (Packed53.rangeOne case5NBound_1349_ok)
            (Packed53.rangeSplit 1351
              (Packed53.rangeOne case5NBound_1350_ok)
              (Packed53.rangeOne case5NBound_1351_ok))))
        (Packed53.rangeSplit 1355
          (Packed53.rangeSplit 1353
            (Packed53.rangeOne case5NBound_1352_ok)
            (Packed53.rangeSplit 1354
              (Packed53.rangeOne case5NBound_1353_ok)
              (Packed53.rangeOne case5NBound_1354_ok)))
          (Packed53.rangeSplit 1357
            (Packed53.rangeSplit 1356
              (Packed53.rangeOne case5NBound_1355_ok)
              (Packed53.rangeOne case5NBound_1356_ok))
            (Packed53.rangeSplit 1358
              (Packed53.rangeOne case5NBound_1357_ok)
              (Packed53.rangeOne case5NBound_1358_ok)))))))

theorem case5MRow_bind_c29 (i : ℕ) (h1 : 1309 ≤ i) (h2 : i < 1359) :
    case5MRows_29.getD (i - 1309) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1334
    (Packed53.rangeSplit 1321
      (Packed53.rangeSplit 1315
        (Packed53.rangeSplit 1312
          (Packed53.rangeSplit 1310
            (Packed53.rangeOne case5MRow_1309_bind)
            (Packed53.rangeSplit 1311
              (Packed53.rangeOne case5MRow_1310_bind)
              (Packed53.rangeOne case5MRow_1311_bind)))
          (Packed53.rangeSplit 1313
            (Packed53.rangeOne case5MRow_1312_bind)
            (Packed53.rangeSplit 1314
              (Packed53.rangeOne case5MRow_1313_bind)
              (Packed53.rangeOne case5MRow_1314_bind))))
        (Packed53.rangeSplit 1318
          (Packed53.rangeSplit 1316
            (Packed53.rangeOne case5MRow_1315_bind)
            (Packed53.rangeSplit 1317
              (Packed53.rangeOne case5MRow_1316_bind)
              (Packed53.rangeOne case5MRow_1317_bind)))
          (Packed53.rangeSplit 1319
            (Packed53.rangeOne case5MRow_1318_bind)
            (Packed53.rangeSplit 1320
              (Packed53.rangeOne case5MRow_1319_bind)
              (Packed53.rangeOne case5MRow_1320_bind)))))
      (Packed53.rangeSplit 1327
        (Packed53.rangeSplit 1324
          (Packed53.rangeSplit 1322
            (Packed53.rangeOne case5MRow_1321_bind)
            (Packed53.rangeSplit 1323
              (Packed53.rangeOne case5MRow_1322_bind)
              (Packed53.rangeOne case5MRow_1323_bind)))
          (Packed53.rangeSplit 1325
            (Packed53.rangeOne case5MRow_1324_bind)
            (Packed53.rangeSplit 1326
              (Packed53.rangeOne case5MRow_1325_bind)
              (Packed53.rangeOne case5MRow_1326_bind))))
        (Packed53.rangeSplit 1330
          (Packed53.rangeSplit 1328
            (Packed53.rangeOne case5MRow_1327_bind)
            (Packed53.rangeSplit 1329
              (Packed53.rangeOne case5MRow_1328_bind)
              (Packed53.rangeOne case5MRow_1329_bind)))
          (Packed53.rangeSplit 1332
            (Packed53.rangeSplit 1331
              (Packed53.rangeOne case5MRow_1330_bind)
              (Packed53.rangeOne case5MRow_1331_bind))
            (Packed53.rangeSplit 1333
              (Packed53.rangeOne case5MRow_1332_bind)
              (Packed53.rangeOne case5MRow_1333_bind))))))
    (Packed53.rangeSplit 1346
      (Packed53.rangeSplit 1340
        (Packed53.rangeSplit 1337
          (Packed53.rangeSplit 1335
            (Packed53.rangeOne case5MRow_1334_bind)
            (Packed53.rangeSplit 1336
              (Packed53.rangeOne case5MRow_1335_bind)
              (Packed53.rangeOne case5MRow_1336_bind)))
          (Packed53.rangeSplit 1338
            (Packed53.rangeOne case5MRow_1337_bind)
            (Packed53.rangeSplit 1339
              (Packed53.rangeOne case5MRow_1338_bind)
              (Packed53.rangeOne case5MRow_1339_bind))))
        (Packed53.rangeSplit 1343
          (Packed53.rangeSplit 1341
            (Packed53.rangeOne case5MRow_1340_bind)
            (Packed53.rangeSplit 1342
              (Packed53.rangeOne case5MRow_1341_bind)
              (Packed53.rangeOne case5MRow_1342_bind)))
          (Packed53.rangeSplit 1344
            (Packed53.rangeOne case5MRow_1343_bind)
            (Packed53.rangeSplit 1345
              (Packed53.rangeOne case5MRow_1344_bind)
              (Packed53.rangeOne case5MRow_1345_bind)))))
      (Packed53.rangeSplit 1352
        (Packed53.rangeSplit 1349
          (Packed53.rangeSplit 1347
            (Packed53.rangeOne case5MRow_1346_bind)
            (Packed53.rangeSplit 1348
              (Packed53.rangeOne case5MRow_1347_bind)
              (Packed53.rangeOne case5MRow_1348_bind)))
          (Packed53.rangeSplit 1350
            (Packed53.rangeOne case5MRow_1349_bind)
            (Packed53.rangeSplit 1351
              (Packed53.rangeOne case5MRow_1350_bind)
              (Packed53.rangeOne case5MRow_1351_bind))))
        (Packed53.rangeSplit 1355
          (Packed53.rangeSplit 1353
            (Packed53.rangeOne case5MRow_1352_bind)
            (Packed53.rangeSplit 1354
              (Packed53.rangeOne case5MRow_1353_bind)
              (Packed53.rangeOne case5MRow_1354_bind)))
          (Packed53.rangeSplit 1357
            (Packed53.rangeSplit 1356
              (Packed53.rangeOne case5MRow_1355_bind)
              (Packed53.rangeOne case5MRow_1356_bind))
            (Packed53.rangeSplit 1358
              (Packed53.rangeOne case5MRow_1357_bind)
              (Packed53.rangeOne case5MRow_1358_bind)))))))

theorem case5Row_ok_c29 (i : ℕ) (h1 : 1309 ≤ i) (h2 : i < 1359) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_29.getD (i - 1309) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1334
    (Packed53.rangeSplit 1321
      (Packed53.rangeSplit 1315
        (Packed53.rangeSplit 1312
          (Packed53.rangeSplit 1310
            (Packed53.rangeOne case5Row_1309_ok)
            (Packed53.rangeSplit 1311
              (Packed53.rangeOne case5Row_1310_ok)
              (Packed53.rangeOne case5Row_1311_ok)))
          (Packed53.rangeSplit 1313
            (Packed53.rangeOne case5Row_1312_ok)
            (Packed53.rangeSplit 1314
              (Packed53.rangeOne case5Row_1313_ok)
              (Packed53.rangeOne case5Row_1314_ok))))
        (Packed53.rangeSplit 1318
          (Packed53.rangeSplit 1316
            (Packed53.rangeOne case5Row_1315_ok)
            (Packed53.rangeSplit 1317
              (Packed53.rangeOne case5Row_1316_ok)
              (Packed53.rangeOne case5Row_1317_ok)))
          (Packed53.rangeSplit 1319
            (Packed53.rangeOne case5Row_1318_ok)
            (Packed53.rangeSplit 1320
              (Packed53.rangeOne case5Row_1319_ok)
              (Packed53.rangeOne case5Row_1320_ok)))))
      (Packed53.rangeSplit 1327
        (Packed53.rangeSplit 1324
          (Packed53.rangeSplit 1322
            (Packed53.rangeOne case5Row_1321_ok)
            (Packed53.rangeSplit 1323
              (Packed53.rangeOne case5Row_1322_ok)
              (Packed53.rangeOne case5Row_1323_ok)))
          (Packed53.rangeSplit 1325
            (Packed53.rangeOne case5Row_1324_ok)
            (Packed53.rangeSplit 1326
              (Packed53.rangeOne case5Row_1325_ok)
              (Packed53.rangeOne case5Row_1326_ok))))
        (Packed53.rangeSplit 1330
          (Packed53.rangeSplit 1328
            (Packed53.rangeOne case5Row_1327_ok)
            (Packed53.rangeSplit 1329
              (Packed53.rangeOne case5Row_1328_ok)
              (Packed53.rangeOne case5Row_1329_ok)))
          (Packed53.rangeSplit 1332
            (Packed53.rangeSplit 1331
              (Packed53.rangeOne case5Row_1330_ok)
              (Packed53.rangeOne case5Row_1331_ok))
            (Packed53.rangeSplit 1333
              (Packed53.rangeOne case5Row_1332_ok)
              (Packed53.rangeOne case5Row_1333_ok))))))
    (Packed53.rangeSplit 1346
      (Packed53.rangeSplit 1340
        (Packed53.rangeSplit 1337
          (Packed53.rangeSplit 1335
            (Packed53.rangeOne case5Row_1334_ok)
            (Packed53.rangeSplit 1336
              (Packed53.rangeOne case5Row_1335_ok)
              (Packed53.rangeOne case5Row_1336_ok)))
          (Packed53.rangeSplit 1338
            (Packed53.rangeOne case5Row_1337_ok)
            (Packed53.rangeSplit 1339
              (Packed53.rangeOne case5Row_1338_ok)
              (Packed53.rangeOne case5Row_1339_ok))))
        (Packed53.rangeSplit 1343
          (Packed53.rangeSplit 1341
            (Packed53.rangeOne case5Row_1340_ok)
            (Packed53.rangeSplit 1342
              (Packed53.rangeOne case5Row_1341_ok)
              (Packed53.rangeOne case5Row_1342_ok)))
          (Packed53.rangeSplit 1344
            (Packed53.rangeOne case5Row_1343_ok)
            (Packed53.rangeSplit 1345
              (Packed53.rangeOne case5Row_1344_ok)
              (Packed53.rangeOne case5Row_1345_ok)))))
      (Packed53.rangeSplit 1352
        (Packed53.rangeSplit 1349
          (Packed53.rangeSplit 1347
            (Packed53.rangeOne case5Row_1346_ok)
            (Packed53.rangeSplit 1348
              (Packed53.rangeOne case5Row_1347_ok)
              (Packed53.rangeOne case5Row_1348_ok)))
          (Packed53.rangeSplit 1350
            (Packed53.rangeOne case5Row_1349_ok)
            (Packed53.rangeSplit 1351
              (Packed53.rangeOne case5Row_1350_ok)
              (Packed53.rangeOne case5Row_1351_ok))))
        (Packed53.rangeSplit 1355
          (Packed53.rangeSplit 1353
            (Packed53.rangeOne case5Row_1352_ok)
            (Packed53.rangeSplit 1354
              (Packed53.rangeOne case5Row_1353_ok)
              (Packed53.rangeOne case5Row_1354_ok)))
          (Packed53.rangeSplit 1357
            (Packed53.rangeSplit 1356
              (Packed53.rangeOne case5Row_1355_ok)
              (Packed53.rangeOne case5Row_1356_ok))
            (Packed53.rangeSplit 1358
              (Packed53.rangeOne case5Row_1357_ok)
              (Packed53.rangeOne case5Row_1358_ok)))))))

end Conjectures.Erdos.P931
