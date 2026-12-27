module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_1317 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1317_bind : case4MRow_1317 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1317_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1317 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1317_ok : checkLimbsB 32 4294967296 1009 1664 1317 0 (spComb 0 case4MRow_1317 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1318 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1318_bind : case4MRow_1318 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1318_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1318 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1318_ok : checkLimbsB 32 4294967296 1009 1664 1318 0 (spComb 0 case4MRow_1318 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1319 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1319_bind : case4MRow_1319 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1319_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1319 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1319_ok : checkLimbsB 32 4294967296 1009 1664 1319 0 (spComb 0 case4MRow_1319 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1320 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1320_bind : case4MRow_1320 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1320_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1320 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1320_ok : checkLimbsB 32 4294967296 1009 1664 1320 0 (spComb 0 case4MRow_1320 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1321 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1321_bind : case4MRow_1321 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1321_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1321 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1321_ok : checkLimbsB 32 4294967296 1009 1664 1321 0 (spComb 0 case4MRow_1321 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1322 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1322_bind : case4MRow_1322 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1322_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1322 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1322_ok : checkLimbsB 32 4294967296 1009 1664 1322 0 (spComb 0 case4MRow_1322 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1323 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1323_bind : case4MRow_1323 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1323_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1323 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1323_ok : checkLimbsB 32 4294967296 1009 1664 1323 0 (spComb 0 case4MRow_1323 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1324 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1324_bind : case4MRow_1324 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1324_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1324 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1324_ok : checkLimbsB 32 4294967296 1009 1664 1324 0 (spComb 0 case4MRow_1324 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1325 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1325_bind : case4MRow_1325 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1325_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1325 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1325_ok : checkLimbsB 32 4294967296 1009 1664 1325 0 (spComb 0 case4MRow_1325 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1326 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1326_bind : case4MRow_1326 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1326_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1326 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1326_ok : checkLimbsB 32 4294967296 1009 1664 1326 0 (spComb 0 case4MRow_1326 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1327 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1327_bind : case4MRow_1327 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1327_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1327 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1327_ok : checkLimbsB 32 4294967296 1009 1664 1327 0 (spComb 0 case4MRow_1327 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1328 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1328_bind : case4MRow_1328 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1328_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1328 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1328_ok : checkLimbsB 32 4294967296 1009 1664 1328 0 (spComb 0 case4MRow_1328 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1329 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1329_bind : case4MRow_1329 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1329_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1329 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1329_ok : checkLimbsB 32 4294967296 1009 1664 1329 0 (spComb 0 case4MRow_1329 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1330 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1330_bind : case4MRow_1330 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1330_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1330 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1330_ok : checkLimbsB 32 4294967296 1009 1664 1330 0 (spComb 0 case4MRow_1330 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1331 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1331_bind : case4MRow_1331 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1331_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1331 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1331_ok : checkLimbsB 32 4294967296 1009 1664 1331 0 (spComb 0 case4MRow_1331 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1332 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1332_bind : case4MRow_1332 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1332_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1332 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1332_ok : checkLimbsB 32 4294967296 1009 1664 1332 0 (spComb 0 case4MRow_1332 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1333 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1333_bind : case4MRow_1333 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1333_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1333 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1333_ok : checkLimbsB 32 4294967296 1009 1664 1333 0 (spComb 0 case4MRow_1333 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1334 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1334_bind : case4MRow_1334 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1334_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1334 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1334_ok : checkLimbsB 32 4294967296 1009 1664 1334 0 (spComb 0 case4MRow_1334 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1335 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1335_bind : case4MRow_1335 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1335_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1335 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1335_ok : checkLimbsB 32 4294967296 1009 1664 1335 0 (spComb 0 case4MRow_1335 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1336 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1336_bind : case4MRow_1336 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1336_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1336 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1336_ok : checkLimbsB 32 4294967296 1009 1664 1336 0 (spComb 0 case4MRow_1336 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1337 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1337_bind : case4MRow_1337 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1337_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1337 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1337_ok : checkLimbsB 32 4294967296 1009 1664 1337 0 (spComb 0 case4MRow_1337 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1338 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1338_bind : case4MRow_1338 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1338_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1338 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1338_ok : checkLimbsB 32 4294967296 1009 1664 1338 0 (spComb 0 case4MRow_1338 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1339 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1339_bind : case4MRow_1339 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1339_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1339 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1339_ok : checkLimbsB 32 4294967296 1009 1664 1339 0 (spComb 0 case4MRow_1339 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1340 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1340_bind : case4MRow_1340 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1340_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1340 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1340_ok : checkLimbsB 32 4294967296 1009 1664 1340 0 (spComb 0 case4MRow_1340 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1341 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1341_bind : case4MRow_1341 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1341_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1341 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1341_ok : checkLimbsB 32 4294967296 1009 1664 1341 0 (spComb 0 case4MRow_1341 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1342 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1342_bind : case4MRow_1342 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1342_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1342 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1342_ok : checkLimbsB 32 4294967296 1009 1664 1342 0 (spComb 0 case4MRow_1342 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1343 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1343_bind : case4MRow_1343 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1343_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1343 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1343_ok : checkLimbsB 32 4294967296 1009 1664 1343 0 (spComb 0 case4MRow_1343 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1344 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1344_bind : case4MRow_1344 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1344_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1344 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1344_ok : checkLimbsB 32 4294967296 1009 1664 1344 0 (spComb 0 case4MRow_1344 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1345 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1345_bind : case4MRow_1345 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1345_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1345 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1345_ok : checkLimbsB 32 4294967296 1009 1664 1345 0 (spComb 0 case4MRow_1345 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1346 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1346_bind : case4MRow_1346 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1346_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1346 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1346_ok : checkLimbsB 32 4294967296 1009 1664 1346 0 (spComb 0 case4MRow_1346 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1347 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1347_bind : case4MRow_1347 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1347_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1347 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1347_ok : checkLimbsB 32 4294967296 1009 1664 1347 0 (spComb 0 case4MRow_1347 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1348 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1348_bind : case4MRow_1348 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1348_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1348 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1348_ok : checkLimbsB 32 4294967296 1009 1664 1348 0 (spComb 0 case4MRow_1348 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1349 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1349_bind : case4MRow_1349 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1349_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1349 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1349_ok : checkLimbsB 32 4294967296 1009 1664 1349 0 (spComb 0 case4MRow_1349 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1350 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1350_bind : case4MRow_1350 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1350_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1350 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1350_ok : checkLimbsB 32 4294967296 1009 1664 1350 0 (spComb 0 case4MRow_1350 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1351 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1351_bind : case4MRow_1351 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1351_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1351 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1351_ok : checkLimbsB 32 4294967296 1009 1664 1351 0 (spComb 0 case4MRow_1351 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1352 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1352_bind : case4MRow_1352 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1352_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1352 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1352_ok : checkLimbsB 32 4294967296 1009 1664 1352 0 (spComb 0 case4MRow_1352 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1353 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1353_bind : case4MRow_1353 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1353_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1353 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1353_ok : checkLimbsB 32 4294967296 1009 1664 1353 0 (spComb 0 case4MRow_1353 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1354 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1354_bind : case4MRow_1354 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1354_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1354 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1354_ok : checkLimbsB 32 4294967296 1009 1664 1354 0 (spComb 0 case4MRow_1354 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1355 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1355_bind : case4MRow_1355 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1355_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1355 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1355_ok : checkLimbsB 32 4294967296 1009 1664 1355 0 (spComb 0 case4MRow_1355 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1356 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1356_bind : case4MRow_1356 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1356_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1356 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1356_ok : checkLimbsB 32 4294967296 1009 1664 1356 0 (spComb 0 case4MRow_1356 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1357 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1357_bind : case4MRow_1357 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1357_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1357 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1357_ok : checkLimbsB 32 4294967296 1009 1664 1357 0 (spComb 0 case4MRow_1357 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1358 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1358_bind : case4MRow_1358 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1358_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1358 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1358_ok : checkLimbsB 32 4294967296 1009 1664 1358 0 (spComb 0 case4MRow_1358 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_37 : List (List ℕ) := [
  case4MRow_1317, case4MRow_1318, case4MRow_1319, case4MRow_1320, case4MRow_1321, case4MRow_1322, case4MRow_1323, case4MRow_1324,
  case4MRow_1325, case4MRow_1326, case4MRow_1327, case4MRow_1328, case4MRow_1329, case4MRow_1330, case4MRow_1331, case4MRow_1332,
  case4MRow_1333, case4MRow_1334, case4MRow_1335, case4MRow_1336, case4MRow_1337, case4MRow_1338, case4MRow_1339, case4MRow_1340,
  case4MRow_1341, case4MRow_1342, case4MRow_1343, case4MRow_1344, case4MRow_1345, case4MRow_1346, case4MRow_1347, case4MRow_1348,
  case4MRow_1349, case4MRow_1350, case4MRow_1351, case4MRow_1352, case4MRow_1353, case4MRow_1354, case4MRow_1355, case4MRow_1356,
  case4MRow_1357, case4MRow_1358
]
theorem case4MRows_37_len : case4MRows_37.length = 42 := by simp only [case4MRows_37, List.length_cons, List.length_nil]

theorem case4NBound_c37 (i : ℕ) (h1 : 1317 ≤ i) (h2 : i < 1359) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1338
    (Packed53.rangeSplit 1327
      (Packed53.rangeSplit 1322
        (Packed53.rangeSplit 1319
          (Packed53.rangeSplit 1318
            (Packed53.rangeOne case4NBound_1317_ok)
            (Packed53.rangeOne case4NBound_1318_ok))
          (Packed53.rangeSplit 1320
            (Packed53.rangeOne case4NBound_1319_ok)
            (Packed53.rangeSplit 1321
              (Packed53.rangeOne case4NBound_1320_ok)
              (Packed53.rangeOne case4NBound_1321_ok))))
        (Packed53.rangeSplit 1324
          (Packed53.rangeSplit 1323
            (Packed53.rangeOne case4NBound_1322_ok)
            (Packed53.rangeOne case4NBound_1323_ok))
          (Packed53.rangeSplit 1325
            (Packed53.rangeOne case4NBound_1324_ok)
            (Packed53.rangeSplit 1326
              (Packed53.rangeOne case4NBound_1325_ok)
              (Packed53.rangeOne case4NBound_1326_ok)))))
      (Packed53.rangeSplit 1332
        (Packed53.rangeSplit 1329
          (Packed53.rangeSplit 1328
            (Packed53.rangeOne case4NBound_1327_ok)
            (Packed53.rangeOne case4NBound_1328_ok))
          (Packed53.rangeSplit 1330
            (Packed53.rangeOne case4NBound_1329_ok)
            (Packed53.rangeSplit 1331
              (Packed53.rangeOne case4NBound_1330_ok)
              (Packed53.rangeOne case4NBound_1331_ok))))
        (Packed53.rangeSplit 1335
          (Packed53.rangeSplit 1333
            (Packed53.rangeOne case4NBound_1332_ok)
            (Packed53.rangeSplit 1334
              (Packed53.rangeOne case4NBound_1333_ok)
              (Packed53.rangeOne case4NBound_1334_ok)))
          (Packed53.rangeSplit 1336
            (Packed53.rangeOne case4NBound_1335_ok)
            (Packed53.rangeSplit 1337
              (Packed53.rangeOne case4NBound_1336_ok)
              (Packed53.rangeOne case4NBound_1337_ok))))))
    (Packed53.rangeSplit 1348
      (Packed53.rangeSplit 1343
        (Packed53.rangeSplit 1340
          (Packed53.rangeSplit 1339
            (Packed53.rangeOne case4NBound_1338_ok)
            (Packed53.rangeOne case4NBound_1339_ok))
          (Packed53.rangeSplit 1341
            (Packed53.rangeOne case4NBound_1340_ok)
            (Packed53.rangeSplit 1342
              (Packed53.rangeOne case4NBound_1341_ok)
              (Packed53.rangeOne case4NBound_1342_ok))))
        (Packed53.rangeSplit 1345
          (Packed53.rangeSplit 1344
            (Packed53.rangeOne case4NBound_1343_ok)
            (Packed53.rangeOne case4NBound_1344_ok))
          (Packed53.rangeSplit 1346
            (Packed53.rangeOne case4NBound_1345_ok)
            (Packed53.rangeSplit 1347
              (Packed53.rangeOne case4NBound_1346_ok)
              (Packed53.rangeOne case4NBound_1347_ok)))))
      (Packed53.rangeSplit 1353
        (Packed53.rangeSplit 1350
          (Packed53.rangeSplit 1349
            (Packed53.rangeOne case4NBound_1348_ok)
            (Packed53.rangeOne case4NBound_1349_ok))
          (Packed53.rangeSplit 1351
            (Packed53.rangeOne case4NBound_1350_ok)
            (Packed53.rangeSplit 1352
              (Packed53.rangeOne case4NBound_1351_ok)
              (Packed53.rangeOne case4NBound_1352_ok))))
        (Packed53.rangeSplit 1356
          (Packed53.rangeSplit 1354
            (Packed53.rangeOne case4NBound_1353_ok)
            (Packed53.rangeSplit 1355
              (Packed53.rangeOne case4NBound_1354_ok)
              (Packed53.rangeOne case4NBound_1355_ok)))
          (Packed53.rangeSplit 1357
            (Packed53.rangeOne case4NBound_1356_ok)
            (Packed53.rangeSplit 1358
              (Packed53.rangeOne case4NBound_1357_ok)
              (Packed53.rangeOne case4NBound_1358_ok)))))))

theorem case4MRow_bind_c37 (i : ℕ) (h1 : 1317 ≤ i) (h2 : i < 1359) :
    case4MRows_37.getD (i - 1317) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1338
    (Packed53.rangeSplit 1327
      (Packed53.rangeSplit 1322
        (Packed53.rangeSplit 1319
          (Packed53.rangeSplit 1318
            (Packed53.rangeOne case4MRow_1317_bind)
            (Packed53.rangeOne case4MRow_1318_bind))
          (Packed53.rangeSplit 1320
            (Packed53.rangeOne case4MRow_1319_bind)
            (Packed53.rangeSplit 1321
              (Packed53.rangeOne case4MRow_1320_bind)
              (Packed53.rangeOne case4MRow_1321_bind))))
        (Packed53.rangeSplit 1324
          (Packed53.rangeSplit 1323
            (Packed53.rangeOne case4MRow_1322_bind)
            (Packed53.rangeOne case4MRow_1323_bind))
          (Packed53.rangeSplit 1325
            (Packed53.rangeOne case4MRow_1324_bind)
            (Packed53.rangeSplit 1326
              (Packed53.rangeOne case4MRow_1325_bind)
              (Packed53.rangeOne case4MRow_1326_bind)))))
      (Packed53.rangeSplit 1332
        (Packed53.rangeSplit 1329
          (Packed53.rangeSplit 1328
            (Packed53.rangeOne case4MRow_1327_bind)
            (Packed53.rangeOne case4MRow_1328_bind))
          (Packed53.rangeSplit 1330
            (Packed53.rangeOne case4MRow_1329_bind)
            (Packed53.rangeSplit 1331
              (Packed53.rangeOne case4MRow_1330_bind)
              (Packed53.rangeOne case4MRow_1331_bind))))
        (Packed53.rangeSplit 1335
          (Packed53.rangeSplit 1333
            (Packed53.rangeOne case4MRow_1332_bind)
            (Packed53.rangeSplit 1334
              (Packed53.rangeOne case4MRow_1333_bind)
              (Packed53.rangeOne case4MRow_1334_bind)))
          (Packed53.rangeSplit 1336
            (Packed53.rangeOne case4MRow_1335_bind)
            (Packed53.rangeSplit 1337
              (Packed53.rangeOne case4MRow_1336_bind)
              (Packed53.rangeOne case4MRow_1337_bind))))))
    (Packed53.rangeSplit 1348
      (Packed53.rangeSplit 1343
        (Packed53.rangeSplit 1340
          (Packed53.rangeSplit 1339
            (Packed53.rangeOne case4MRow_1338_bind)
            (Packed53.rangeOne case4MRow_1339_bind))
          (Packed53.rangeSplit 1341
            (Packed53.rangeOne case4MRow_1340_bind)
            (Packed53.rangeSplit 1342
              (Packed53.rangeOne case4MRow_1341_bind)
              (Packed53.rangeOne case4MRow_1342_bind))))
        (Packed53.rangeSplit 1345
          (Packed53.rangeSplit 1344
            (Packed53.rangeOne case4MRow_1343_bind)
            (Packed53.rangeOne case4MRow_1344_bind))
          (Packed53.rangeSplit 1346
            (Packed53.rangeOne case4MRow_1345_bind)
            (Packed53.rangeSplit 1347
              (Packed53.rangeOne case4MRow_1346_bind)
              (Packed53.rangeOne case4MRow_1347_bind)))))
      (Packed53.rangeSplit 1353
        (Packed53.rangeSplit 1350
          (Packed53.rangeSplit 1349
            (Packed53.rangeOne case4MRow_1348_bind)
            (Packed53.rangeOne case4MRow_1349_bind))
          (Packed53.rangeSplit 1351
            (Packed53.rangeOne case4MRow_1350_bind)
            (Packed53.rangeSplit 1352
              (Packed53.rangeOne case4MRow_1351_bind)
              (Packed53.rangeOne case4MRow_1352_bind))))
        (Packed53.rangeSplit 1356
          (Packed53.rangeSplit 1354
            (Packed53.rangeOne case4MRow_1353_bind)
            (Packed53.rangeSplit 1355
              (Packed53.rangeOne case4MRow_1354_bind)
              (Packed53.rangeOne case4MRow_1355_bind)))
          (Packed53.rangeSplit 1357
            (Packed53.rangeOne case4MRow_1356_bind)
            (Packed53.rangeSplit 1358
              (Packed53.rangeOne case4MRow_1357_bind)
              (Packed53.rangeOne case4MRow_1358_bind)))))))

theorem case4Row_ok_c37 (i : ℕ) (h1 : 1317 ≤ i) (h2 : i < 1359) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_37.getD (i - 1317) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1338
    (Packed53.rangeSplit 1327
      (Packed53.rangeSplit 1322
        (Packed53.rangeSplit 1319
          (Packed53.rangeSplit 1318
            (Packed53.rangeOne case4Row_1317_ok)
            (Packed53.rangeOne case4Row_1318_ok))
          (Packed53.rangeSplit 1320
            (Packed53.rangeOne case4Row_1319_ok)
            (Packed53.rangeSplit 1321
              (Packed53.rangeOne case4Row_1320_ok)
              (Packed53.rangeOne case4Row_1321_ok))))
        (Packed53.rangeSplit 1324
          (Packed53.rangeSplit 1323
            (Packed53.rangeOne case4Row_1322_ok)
            (Packed53.rangeOne case4Row_1323_ok))
          (Packed53.rangeSplit 1325
            (Packed53.rangeOne case4Row_1324_ok)
            (Packed53.rangeSplit 1326
              (Packed53.rangeOne case4Row_1325_ok)
              (Packed53.rangeOne case4Row_1326_ok)))))
      (Packed53.rangeSplit 1332
        (Packed53.rangeSplit 1329
          (Packed53.rangeSplit 1328
            (Packed53.rangeOne case4Row_1327_ok)
            (Packed53.rangeOne case4Row_1328_ok))
          (Packed53.rangeSplit 1330
            (Packed53.rangeOne case4Row_1329_ok)
            (Packed53.rangeSplit 1331
              (Packed53.rangeOne case4Row_1330_ok)
              (Packed53.rangeOne case4Row_1331_ok))))
        (Packed53.rangeSplit 1335
          (Packed53.rangeSplit 1333
            (Packed53.rangeOne case4Row_1332_ok)
            (Packed53.rangeSplit 1334
              (Packed53.rangeOne case4Row_1333_ok)
              (Packed53.rangeOne case4Row_1334_ok)))
          (Packed53.rangeSplit 1336
            (Packed53.rangeOne case4Row_1335_ok)
            (Packed53.rangeSplit 1337
              (Packed53.rangeOne case4Row_1336_ok)
              (Packed53.rangeOne case4Row_1337_ok))))))
    (Packed53.rangeSplit 1348
      (Packed53.rangeSplit 1343
        (Packed53.rangeSplit 1340
          (Packed53.rangeSplit 1339
            (Packed53.rangeOne case4Row_1338_ok)
            (Packed53.rangeOne case4Row_1339_ok))
          (Packed53.rangeSplit 1341
            (Packed53.rangeOne case4Row_1340_ok)
            (Packed53.rangeSplit 1342
              (Packed53.rangeOne case4Row_1341_ok)
              (Packed53.rangeOne case4Row_1342_ok))))
        (Packed53.rangeSplit 1345
          (Packed53.rangeSplit 1344
            (Packed53.rangeOne case4Row_1343_ok)
            (Packed53.rangeOne case4Row_1344_ok))
          (Packed53.rangeSplit 1346
            (Packed53.rangeOne case4Row_1345_ok)
            (Packed53.rangeSplit 1347
              (Packed53.rangeOne case4Row_1346_ok)
              (Packed53.rangeOne case4Row_1347_ok)))))
      (Packed53.rangeSplit 1353
        (Packed53.rangeSplit 1350
          (Packed53.rangeSplit 1349
            (Packed53.rangeOne case4Row_1348_ok)
            (Packed53.rangeOne case4Row_1349_ok))
          (Packed53.rangeSplit 1351
            (Packed53.rangeOne case4Row_1350_ok)
            (Packed53.rangeSplit 1352
              (Packed53.rangeOne case4Row_1351_ok)
              (Packed53.rangeOne case4Row_1352_ok))))
        (Packed53.rangeSplit 1356
          (Packed53.rangeSplit 1354
            (Packed53.rangeOne case4Row_1353_ok)
            (Packed53.rangeSplit 1355
              (Packed53.rangeOne case4Row_1354_ok)
              (Packed53.rangeOne case4Row_1355_ok)))
          (Packed53.rangeSplit 1357
            (Packed53.rangeOne case4Row_1356_ok)
            (Packed53.rangeSplit 1358
              (Packed53.rangeOne case4Row_1357_ok)
              (Packed53.rangeOne case4Row_1358_ok)))))))

end Conjectures.Erdos.P931
