module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1323 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1323_bind : case9MRow_1323 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1323_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1323 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1323_ok : checkLimbsB 32 4294967296 1009 1919 1323 0 (spComb 0 case9MRow_1323 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1324 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1324_bind : case9MRow_1324 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1324_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1324 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1324_ok : checkLimbsB 32 4294967296 1009 1919 1324 0 (spComb 0 case9MRow_1324 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1325 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1325_bind : case9MRow_1325 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1325_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1325 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1325_ok : checkLimbsB 32 4294967296 1009 1919 1325 0 (spComb 0 case9MRow_1325 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1326 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1326_bind : case9MRow_1326 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1326_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1326 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1326_ok : checkLimbsB 32 4294967296 1009 1919 1326 0 (spComb 0 case9MRow_1326 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1327 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1327_bind : case9MRow_1327 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1327_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1327 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1327_ok : checkLimbsB 32 4294967296 1009 1919 1327 0 (spComb 0 case9MRow_1327 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1328 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1328_bind : case9MRow_1328 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1328_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1328 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1328_ok : checkLimbsB 32 4294967296 1009 1919 1328 0 (spComb 0 case9MRow_1328 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1329 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1329_bind : case9MRow_1329 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1329_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1329 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1329_ok : checkLimbsB 32 4294967296 1009 1919 1329 0 (spComb 0 case9MRow_1329 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1330 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1330_bind : case9MRow_1330 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1330_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1330 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1330_ok : checkLimbsB 32 4294967296 1009 1919 1330 0 (spComb 0 case9MRow_1330 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1331 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1331_bind : case9MRow_1331 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1331_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1331 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1331_ok : checkLimbsB 32 4294967296 1009 1919 1331 0 (spComb 0 case9MRow_1331 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1332 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1332_bind : case9MRow_1332 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1332_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1332 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1332_ok : checkLimbsB 32 4294967296 1009 1919 1332 0 (spComb 0 case9MRow_1332 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1333 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1333_bind : case9MRow_1333 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1333_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1333 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1333_ok : checkLimbsB 32 4294967296 1009 1919 1333 0 (spComb 0 case9MRow_1333 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1334 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1334_bind : case9MRow_1334 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1334_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1334 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1334_ok : checkLimbsB 32 4294967296 1009 1919 1334 0 (spComb 0 case9MRow_1334 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1335 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1335_bind : case9MRow_1335 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1335_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1335 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1335_ok : checkLimbsB 32 4294967296 1009 1919 1335 0 (spComb 0 case9MRow_1335 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1336 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1336_bind : case9MRow_1336 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1336_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1336 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1336_ok : checkLimbsB 32 4294967296 1009 1919 1336 0 (spComb 0 case9MRow_1336 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1337 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1337_bind : case9MRow_1337 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1337_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1337 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1337_ok : checkLimbsB 32 4294967296 1009 1919 1337 0 (spComb 0 case9MRow_1337 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1338 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1338_bind : case9MRow_1338 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1338_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1338 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1338_ok : checkLimbsB 32 4294967296 1009 1919 1338 0 (spComb 0 case9MRow_1338 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1339 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1339_bind : case9MRow_1339 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1339_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1339 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1339_ok : checkLimbsB 32 4294967296 1009 1919 1339 0 (spComb 0 case9MRow_1339 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1340 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1340_bind : case9MRow_1340 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1340_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1340 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1340_ok : checkLimbsB 32 4294967296 1009 1919 1340 0 (spComb 0 case9MRow_1340 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1341 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1341_bind : case9MRow_1341 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1341_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1341 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1341_ok : checkLimbsB 32 4294967296 1009 1919 1341 0 (spComb 0 case9MRow_1341 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1342 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1342_bind : case9MRow_1342 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1342_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1342 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1342_ok : checkLimbsB 32 4294967296 1009 1919 1342 0 (spComb 0 case9MRow_1342 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1343 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1343_bind : case9MRow_1343 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1343_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1343 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1343_ok : checkLimbsB 32 4294967296 1009 1919 1343 0 (spComb 0 case9MRow_1343 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1344 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1344_bind : case9MRow_1344 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1344_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1344 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1344_ok : checkLimbsB 32 4294967296 1009 1919 1344 0 (spComb 0 case9MRow_1344 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1345 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1345_bind : case9MRow_1345 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1345_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1345 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1345_ok : checkLimbsB 32 4294967296 1009 1919 1345 0 (spComb 0 case9MRow_1345 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1346 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1346_bind : case9MRow_1346 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1346_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1346 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1346_ok : checkLimbsB 32 4294967296 1009 1919 1346 0 (spComb 0 case9MRow_1346 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1347 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1347_bind : case9MRow_1347 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1347_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1347 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1347_ok : checkLimbsB 32 4294967296 1009 1919 1347 0 (spComb 0 case9MRow_1347 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1348 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1348_bind : case9MRow_1348 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1348_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1348 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1348_ok : checkLimbsB 32 4294967296 1009 1919 1348 0 (spComb 0 case9MRow_1348 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1349 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1349_bind : case9MRow_1349 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1349_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1349 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1349_ok : checkLimbsB 32 4294967296 1009 1919 1349 0 (spComb 0 case9MRow_1349 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1350 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1350_bind : case9MRow_1350 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1350_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1350 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1350_ok : checkLimbsB 32 4294967296 1009 1919 1350 0 (spComb 0 case9MRow_1350 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1351 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1351_bind : case9MRow_1351 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1351_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1351 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1351_ok : checkLimbsB 32 4294967296 1009 1919 1351 0 (spComb 0 case9MRow_1351 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1352 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1352_bind : case9MRow_1352 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1352_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1352 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1352_ok : checkLimbsB 32 4294967296 1009 1919 1352 0 (spComb 0 case9MRow_1352 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1353 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1353_bind : case9MRow_1353 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1353_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1353 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1353_ok : checkLimbsB 32 4294967296 1009 1919 1353 0 (spComb 0 case9MRow_1353 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1354 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1354_bind : case9MRow_1354 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1354_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1354 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1354_ok : checkLimbsB 32 4294967296 1009 1919 1354 0 (spComb 0 case9MRow_1354 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1355 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1355_bind : case9MRow_1355 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1355_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1355 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1355_ok : checkLimbsB 32 4294967296 1009 1919 1355 0 (spComb 0 case9MRow_1355 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1356 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1356_bind : case9MRow_1356 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1356_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1356 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1356_ok : checkLimbsB 32 4294967296 1009 1919 1356 0 (spComb 0 case9MRow_1356 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1357 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1357_bind : case9MRow_1357 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1357_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1357 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1357_ok : checkLimbsB 32 4294967296 1009 1919 1357 0 (spComb 0 case9MRow_1357 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1358 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1358_bind : case9MRow_1358 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1358_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1358 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1358_ok : checkLimbsB 32 4294967296 1009 1919 1358 0 (spComb 0 case9MRow_1358 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1359 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1359_bind : case9MRow_1359 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1359_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1359 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1359_ok : checkLimbsB 32 4294967296 1009 1919 1359 0 (spComb 0 case9MRow_1359 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1360 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1360_bind : case9MRow_1360 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1360_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1360 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1360_ok : checkLimbsB 32 4294967296 1009 1919 1360 0 (spComb 0 case9MRow_1360 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1361 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1361_bind : case9MRow_1361 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1361_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1361 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1361_ok : checkLimbsB 32 4294967296 1009 1919 1361 0 (spComb 0 case9MRow_1361 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1362 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1362_bind : case9MRow_1362 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1362_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1362 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1362_ok : checkLimbsB 32 4294967296 1009 1919 1362 0 (spComb 0 case9MRow_1362 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1363 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1363_bind : case9MRow_1363 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1363_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1363 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1363_ok : checkLimbsB 32 4294967296 1009 1919 1363 0 (spComb 0 case9MRow_1363 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1364 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1364_bind : case9MRow_1364 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1364_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1364 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1364_ok : checkLimbsB 32 4294967296 1009 1919 1364 0 (spComb 0 case9MRow_1364 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1365 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1365_bind : case9MRow_1365 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1365_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1365 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1365_ok : checkLimbsB 32 4294967296 1009 1919 1365 0 (spComb 0 case9MRow_1365 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1366 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1366_bind : case9MRow_1366 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1366_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1366 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1366_ok : checkLimbsB 32 4294967296 1009 1919 1366 0 (spComb 0 case9MRow_1366 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1367 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1367_bind : case9MRow_1367 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1367_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1367 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1367_ok : checkLimbsB 32 4294967296 1009 1919 1367 0 (spComb 0 case9MRow_1367 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
