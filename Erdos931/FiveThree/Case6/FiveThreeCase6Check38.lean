module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_1329 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1329_bind : case6MRow_1329 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1329_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1329 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1329_ok : checkLimbsB 32 4294967296 1009 1601 1329 0 (spComb 0 case6MRow_1329 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1330 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1330_bind : case6MRow_1330 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1330_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1330 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1330_ok : checkLimbsB 32 4294967296 1009 1601 1330 0 (spComb 0 case6MRow_1330 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1331 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1331_bind : case6MRow_1331 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1331_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1331 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1331_ok : checkLimbsB 32 4294967296 1009 1601 1331 0 (spComb 0 case6MRow_1331 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1332 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1332_bind : case6MRow_1332 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1332_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1332 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1332_ok : checkLimbsB 32 4294967296 1009 1601 1332 0 (spComb 0 case6MRow_1332 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1333 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1333_bind : case6MRow_1333 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1333_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1333 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1333_ok : checkLimbsB 32 4294967296 1009 1601 1333 0 (spComb 0 case6MRow_1333 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1334 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1334_bind : case6MRow_1334 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1334_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1334 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1334_ok : checkLimbsB 32 4294967296 1009 1601 1334 0 (spComb 0 case6MRow_1334 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1335 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1335_bind : case6MRow_1335 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1335_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1335 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1335_ok : checkLimbsB 32 4294967296 1009 1601 1335 0 (spComb 0 case6MRow_1335 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1336 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1336_bind : case6MRow_1336 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1336_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1336 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1336_ok : checkLimbsB 32 4294967296 1009 1601 1336 0 (spComb 0 case6MRow_1336 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1337 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1337_bind : case6MRow_1337 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1337_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1337 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1337_ok : checkLimbsB 32 4294967296 1009 1601 1337 0 (spComb 0 case6MRow_1337 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1338 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1338_bind : case6MRow_1338 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1338_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1338 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1338_ok : checkLimbsB 32 4294967296 1009 1601 1338 0 (spComb 0 case6MRow_1338 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1339 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1339_bind : case6MRow_1339 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1339_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1339 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1339_ok : checkLimbsB 32 4294967296 1009 1601 1339 0 (spComb 0 case6MRow_1339 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1340 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1340_bind : case6MRow_1340 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1340_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1340 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1340_ok : checkLimbsB 32 4294967296 1009 1601 1340 0 (spComb 0 case6MRow_1340 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1341 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1341_bind : case6MRow_1341 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1341_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1341 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1341_ok : checkLimbsB 32 4294967296 1009 1601 1341 0 (spComb 0 case6MRow_1341 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1342 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1342_bind : case6MRow_1342 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1342_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1342 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1342_ok : checkLimbsB 32 4294967296 1009 1601 1342 0 (spComb 0 case6MRow_1342 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1343 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1343_bind : case6MRow_1343 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1343_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1343 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1343_ok : checkLimbsB 32 4294967296 1009 1601 1343 0 (spComb 0 case6MRow_1343 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1344 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1344_bind : case6MRow_1344 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1344_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1344 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1344_ok : checkLimbsB 32 4294967296 1009 1601 1344 0 (spComb 0 case6MRow_1344 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1345 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1345_bind : case6MRow_1345 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1345_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1345 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1345_ok : checkLimbsB 32 4294967296 1009 1601 1345 0 (spComb 0 case6MRow_1345 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1346 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1346_bind : case6MRow_1346 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1346_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1346 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1346_ok : checkLimbsB 32 4294967296 1009 1601 1346 0 (spComb 0 case6MRow_1346 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1347 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1347_bind : case6MRow_1347 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1347_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1347 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1347_ok : checkLimbsB 32 4294967296 1009 1601 1347 0 (spComb 0 case6MRow_1347 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1348 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1348_bind : case6MRow_1348 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1348_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1348 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1348_ok : checkLimbsB 32 4294967296 1009 1601 1348 0 (spComb 0 case6MRow_1348 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1349 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1349_bind : case6MRow_1349 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1349_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1349 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1349_ok : checkLimbsB 32 4294967296 1009 1601 1349 0 (spComb 0 case6MRow_1349 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1350 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1350_bind : case6MRow_1350 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1350_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1350 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1350_ok : checkLimbsB 32 4294967296 1009 1601 1350 0 (spComb 0 case6MRow_1350 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1351 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1351_bind : case6MRow_1351 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1351_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1351 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1351_ok : checkLimbsB 32 4294967296 1009 1601 1351 0 (spComb 0 case6MRow_1351 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1352 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1352_bind : case6MRow_1352 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1352_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1352 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1352_ok : checkLimbsB 32 4294967296 1009 1601 1352 0 (spComb 0 case6MRow_1352 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1353 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1353_bind : case6MRow_1353 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1353_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1353 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1353_ok : checkLimbsB 32 4294967296 1009 1601 1353 0 (spComb 0 case6MRow_1353 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1354 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1354_bind : case6MRow_1354 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1354_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1354 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1354_ok : checkLimbsB 32 4294967296 1009 1601 1354 0 (spComb 0 case6MRow_1354 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1355 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1355_bind : case6MRow_1355 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1355_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1355 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1355_ok : checkLimbsB 32 4294967296 1009 1601 1355 0 (spComb 0 case6MRow_1355 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1356 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1356_bind : case6MRow_1356 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1356_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1356 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1356_ok : checkLimbsB 32 4294967296 1009 1601 1356 0 (spComb 0 case6MRow_1356 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1357 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1357_bind : case6MRow_1357 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1357_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1357 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1357_ok : checkLimbsB 32 4294967296 1009 1601 1357 0 (spComb 0 case6MRow_1357 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1358 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1358_bind : case6MRow_1358 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1358_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1358 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1358_ok : checkLimbsB 32 4294967296 1009 1601 1358 0 (spComb 0 case6MRow_1358 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1359 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1359_bind : case6MRow_1359 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1359_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1359 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1359_ok : checkLimbsB 32 4294967296 1009 1601 1359 0 (spComb 0 case6MRow_1359 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1360 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1360_bind : case6MRow_1360 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1360_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1360 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1360_ok : checkLimbsB 32 4294967296 1009 1601 1360 0 (spComb 0 case6MRow_1360 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1361 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1361_bind : case6MRow_1361 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1361_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1361 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1361_ok : checkLimbsB 32 4294967296 1009 1601 1361 0 (spComb 0 case6MRow_1361 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1362 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1362_bind : case6MRow_1362 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1362_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1362 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1362_ok : checkLimbsB 32 4294967296 1009 1601 1362 0 (spComb 0 case6MRow_1362 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1363 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1363_bind : case6MRow_1363 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1363_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1363 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1363_ok : checkLimbsB 32 4294967296 1009 1601 1363 0 (spComb 0 case6MRow_1363 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1364 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1364_bind : case6MRow_1364 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1364_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1364 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1364_ok : checkLimbsB 32 4294967296 1009 1601 1364 0 (spComb 0 case6MRow_1364 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1365 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1365_bind : case6MRow_1365 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1365_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1365 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1365_ok : checkLimbsB 32 4294967296 1009 1601 1365 0 (spComb 0 case6MRow_1365 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1366 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1366_bind : case6MRow_1366 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1366_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1366 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1366_ok : checkLimbsB 32 4294967296 1009 1601 1366 0 (spComb 0 case6MRow_1366 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1367 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1367_bind : case6MRow_1367 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1367_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1367 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1367_ok : checkLimbsB 32 4294967296 1009 1601 1367 0 (spComb 0 case6MRow_1367 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_38 : List (List ℕ) := [
  case6MRow_1329, case6MRow_1330, case6MRow_1331, case6MRow_1332, case6MRow_1333, case6MRow_1334, case6MRow_1335, case6MRow_1336,
  case6MRow_1337, case6MRow_1338, case6MRow_1339, case6MRow_1340, case6MRow_1341, case6MRow_1342, case6MRow_1343, case6MRow_1344,
  case6MRow_1345, case6MRow_1346, case6MRow_1347, case6MRow_1348, case6MRow_1349, case6MRow_1350, case6MRow_1351, case6MRow_1352,
  case6MRow_1353, case6MRow_1354, case6MRow_1355, case6MRow_1356, case6MRow_1357, case6MRow_1358, case6MRow_1359, case6MRow_1360,
  case6MRow_1361, case6MRow_1362, case6MRow_1363, case6MRow_1364, case6MRow_1365, case6MRow_1366, case6MRow_1367
]
theorem case6MRows_38_len : case6MRows_38.length = 39 := by simp only [case6MRows_38, List.length_cons, List.length_nil]

theorem case6NBound_c38 (i : ℕ) (h1 : 1329 ≤ i) (h2 : i < 1368) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1348
    (Packed53.rangeSplit 1338
      (Packed53.rangeSplit 1333
        (Packed53.rangeSplit 1331
          (Packed53.rangeSplit 1330
            (Packed53.rangeOne case6NBound_1329_ok)
            (Packed53.rangeOne case6NBound_1330_ok))
          (Packed53.rangeSplit 1332
            (Packed53.rangeOne case6NBound_1331_ok)
            (Packed53.rangeOne case6NBound_1332_ok)))
        (Packed53.rangeSplit 1335
          (Packed53.rangeSplit 1334
            (Packed53.rangeOne case6NBound_1333_ok)
            (Packed53.rangeOne case6NBound_1334_ok))
          (Packed53.rangeSplit 1336
            (Packed53.rangeOne case6NBound_1335_ok)
            (Packed53.rangeSplit 1337
              (Packed53.rangeOne case6NBound_1336_ok)
              (Packed53.rangeOne case6NBound_1337_ok)))))
      (Packed53.rangeSplit 1343
        (Packed53.rangeSplit 1340
          (Packed53.rangeSplit 1339
            (Packed53.rangeOne case6NBound_1338_ok)
            (Packed53.rangeOne case6NBound_1339_ok))
          (Packed53.rangeSplit 1341
            (Packed53.rangeOne case6NBound_1340_ok)
            (Packed53.rangeSplit 1342
              (Packed53.rangeOne case6NBound_1341_ok)
              (Packed53.rangeOne case6NBound_1342_ok))))
        (Packed53.rangeSplit 1345
          (Packed53.rangeSplit 1344
            (Packed53.rangeOne case6NBound_1343_ok)
            (Packed53.rangeOne case6NBound_1344_ok))
          (Packed53.rangeSplit 1346
            (Packed53.rangeOne case6NBound_1345_ok)
            (Packed53.rangeSplit 1347
              (Packed53.rangeOne case6NBound_1346_ok)
              (Packed53.rangeOne case6NBound_1347_ok))))))
    (Packed53.rangeSplit 1358
      (Packed53.rangeSplit 1353
        (Packed53.rangeSplit 1350
          (Packed53.rangeSplit 1349
            (Packed53.rangeOne case6NBound_1348_ok)
            (Packed53.rangeOne case6NBound_1349_ok))
          (Packed53.rangeSplit 1351
            (Packed53.rangeOne case6NBound_1350_ok)
            (Packed53.rangeSplit 1352
              (Packed53.rangeOne case6NBound_1351_ok)
              (Packed53.rangeOne case6NBound_1352_ok))))
        (Packed53.rangeSplit 1355
          (Packed53.rangeSplit 1354
            (Packed53.rangeOne case6NBound_1353_ok)
            (Packed53.rangeOne case6NBound_1354_ok))
          (Packed53.rangeSplit 1356
            (Packed53.rangeOne case6NBound_1355_ok)
            (Packed53.rangeSplit 1357
              (Packed53.rangeOne case6NBound_1356_ok)
              (Packed53.rangeOne case6NBound_1357_ok)))))
      (Packed53.rangeSplit 1363
        (Packed53.rangeSplit 1360
          (Packed53.rangeSplit 1359
            (Packed53.rangeOne case6NBound_1358_ok)
            (Packed53.rangeOne case6NBound_1359_ok))
          (Packed53.rangeSplit 1361
            (Packed53.rangeOne case6NBound_1360_ok)
            (Packed53.rangeSplit 1362
              (Packed53.rangeOne case6NBound_1361_ok)
              (Packed53.rangeOne case6NBound_1362_ok))))
        (Packed53.rangeSplit 1365
          (Packed53.rangeSplit 1364
            (Packed53.rangeOne case6NBound_1363_ok)
            (Packed53.rangeOne case6NBound_1364_ok))
          (Packed53.rangeSplit 1366
            (Packed53.rangeOne case6NBound_1365_ok)
            (Packed53.rangeSplit 1367
              (Packed53.rangeOne case6NBound_1366_ok)
              (Packed53.rangeOne case6NBound_1367_ok)))))))

theorem case6MRow_bind_c38 (i : ℕ) (h1 : 1329 ≤ i) (h2 : i < 1368) :
    case6MRows_38.getD (i - 1329) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1348
    (Packed53.rangeSplit 1338
      (Packed53.rangeSplit 1333
        (Packed53.rangeSplit 1331
          (Packed53.rangeSplit 1330
            (Packed53.rangeOne case6MRow_1329_bind)
            (Packed53.rangeOne case6MRow_1330_bind))
          (Packed53.rangeSplit 1332
            (Packed53.rangeOne case6MRow_1331_bind)
            (Packed53.rangeOne case6MRow_1332_bind)))
        (Packed53.rangeSplit 1335
          (Packed53.rangeSplit 1334
            (Packed53.rangeOne case6MRow_1333_bind)
            (Packed53.rangeOne case6MRow_1334_bind))
          (Packed53.rangeSplit 1336
            (Packed53.rangeOne case6MRow_1335_bind)
            (Packed53.rangeSplit 1337
              (Packed53.rangeOne case6MRow_1336_bind)
              (Packed53.rangeOne case6MRow_1337_bind)))))
      (Packed53.rangeSplit 1343
        (Packed53.rangeSplit 1340
          (Packed53.rangeSplit 1339
            (Packed53.rangeOne case6MRow_1338_bind)
            (Packed53.rangeOne case6MRow_1339_bind))
          (Packed53.rangeSplit 1341
            (Packed53.rangeOne case6MRow_1340_bind)
            (Packed53.rangeSplit 1342
              (Packed53.rangeOne case6MRow_1341_bind)
              (Packed53.rangeOne case6MRow_1342_bind))))
        (Packed53.rangeSplit 1345
          (Packed53.rangeSplit 1344
            (Packed53.rangeOne case6MRow_1343_bind)
            (Packed53.rangeOne case6MRow_1344_bind))
          (Packed53.rangeSplit 1346
            (Packed53.rangeOne case6MRow_1345_bind)
            (Packed53.rangeSplit 1347
              (Packed53.rangeOne case6MRow_1346_bind)
              (Packed53.rangeOne case6MRow_1347_bind))))))
    (Packed53.rangeSplit 1358
      (Packed53.rangeSplit 1353
        (Packed53.rangeSplit 1350
          (Packed53.rangeSplit 1349
            (Packed53.rangeOne case6MRow_1348_bind)
            (Packed53.rangeOne case6MRow_1349_bind))
          (Packed53.rangeSplit 1351
            (Packed53.rangeOne case6MRow_1350_bind)
            (Packed53.rangeSplit 1352
              (Packed53.rangeOne case6MRow_1351_bind)
              (Packed53.rangeOne case6MRow_1352_bind))))
        (Packed53.rangeSplit 1355
          (Packed53.rangeSplit 1354
            (Packed53.rangeOne case6MRow_1353_bind)
            (Packed53.rangeOne case6MRow_1354_bind))
          (Packed53.rangeSplit 1356
            (Packed53.rangeOne case6MRow_1355_bind)
            (Packed53.rangeSplit 1357
              (Packed53.rangeOne case6MRow_1356_bind)
              (Packed53.rangeOne case6MRow_1357_bind)))))
      (Packed53.rangeSplit 1363
        (Packed53.rangeSplit 1360
          (Packed53.rangeSplit 1359
            (Packed53.rangeOne case6MRow_1358_bind)
            (Packed53.rangeOne case6MRow_1359_bind))
          (Packed53.rangeSplit 1361
            (Packed53.rangeOne case6MRow_1360_bind)
            (Packed53.rangeSplit 1362
              (Packed53.rangeOne case6MRow_1361_bind)
              (Packed53.rangeOne case6MRow_1362_bind))))
        (Packed53.rangeSplit 1365
          (Packed53.rangeSplit 1364
            (Packed53.rangeOne case6MRow_1363_bind)
            (Packed53.rangeOne case6MRow_1364_bind))
          (Packed53.rangeSplit 1366
            (Packed53.rangeOne case6MRow_1365_bind)
            (Packed53.rangeSplit 1367
              (Packed53.rangeOne case6MRow_1366_bind)
              (Packed53.rangeOne case6MRow_1367_bind)))))))

theorem case6Row_ok_c38 (i : ℕ) (h1 : 1329 ≤ i) (h2 : i < 1368) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_38.getD (i - 1329) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1348
    (Packed53.rangeSplit 1338
      (Packed53.rangeSplit 1333
        (Packed53.rangeSplit 1331
          (Packed53.rangeSplit 1330
            (Packed53.rangeOne case6Row_1329_ok)
            (Packed53.rangeOne case6Row_1330_ok))
          (Packed53.rangeSplit 1332
            (Packed53.rangeOne case6Row_1331_ok)
            (Packed53.rangeOne case6Row_1332_ok)))
        (Packed53.rangeSplit 1335
          (Packed53.rangeSplit 1334
            (Packed53.rangeOne case6Row_1333_ok)
            (Packed53.rangeOne case6Row_1334_ok))
          (Packed53.rangeSplit 1336
            (Packed53.rangeOne case6Row_1335_ok)
            (Packed53.rangeSplit 1337
              (Packed53.rangeOne case6Row_1336_ok)
              (Packed53.rangeOne case6Row_1337_ok)))))
      (Packed53.rangeSplit 1343
        (Packed53.rangeSplit 1340
          (Packed53.rangeSplit 1339
            (Packed53.rangeOne case6Row_1338_ok)
            (Packed53.rangeOne case6Row_1339_ok))
          (Packed53.rangeSplit 1341
            (Packed53.rangeOne case6Row_1340_ok)
            (Packed53.rangeSplit 1342
              (Packed53.rangeOne case6Row_1341_ok)
              (Packed53.rangeOne case6Row_1342_ok))))
        (Packed53.rangeSplit 1345
          (Packed53.rangeSplit 1344
            (Packed53.rangeOne case6Row_1343_ok)
            (Packed53.rangeOne case6Row_1344_ok))
          (Packed53.rangeSplit 1346
            (Packed53.rangeOne case6Row_1345_ok)
            (Packed53.rangeSplit 1347
              (Packed53.rangeOne case6Row_1346_ok)
              (Packed53.rangeOne case6Row_1347_ok))))))
    (Packed53.rangeSplit 1358
      (Packed53.rangeSplit 1353
        (Packed53.rangeSplit 1350
          (Packed53.rangeSplit 1349
            (Packed53.rangeOne case6Row_1348_ok)
            (Packed53.rangeOne case6Row_1349_ok))
          (Packed53.rangeSplit 1351
            (Packed53.rangeOne case6Row_1350_ok)
            (Packed53.rangeSplit 1352
              (Packed53.rangeOne case6Row_1351_ok)
              (Packed53.rangeOne case6Row_1352_ok))))
        (Packed53.rangeSplit 1355
          (Packed53.rangeSplit 1354
            (Packed53.rangeOne case6Row_1353_ok)
            (Packed53.rangeOne case6Row_1354_ok))
          (Packed53.rangeSplit 1356
            (Packed53.rangeOne case6Row_1355_ok)
            (Packed53.rangeSplit 1357
              (Packed53.rangeOne case6Row_1356_ok)
              (Packed53.rangeOne case6Row_1357_ok)))))
      (Packed53.rangeSplit 1363
        (Packed53.rangeSplit 1360
          (Packed53.rangeSplit 1359
            (Packed53.rangeOne case6Row_1358_ok)
            (Packed53.rangeOne case6Row_1359_ok))
          (Packed53.rangeSplit 1361
            (Packed53.rangeOne case6Row_1360_ok)
            (Packed53.rangeSplit 1362
              (Packed53.rangeOne case6Row_1361_ok)
              (Packed53.rangeOne case6Row_1362_ok))))
        (Packed53.rangeSplit 1365
          (Packed53.rangeSplit 1364
            (Packed53.rangeOne case6Row_1363_ok)
            (Packed53.rangeOne case6Row_1364_ok))
          (Packed53.rangeSplit 1366
            (Packed53.rangeOne case6Row_1365_ok)
            (Packed53.rangeSplit 1367
              (Packed53.rangeOne case6Row_1366_ok)
              (Packed53.rangeOne case6Row_1367_ok)))))))

end Conjectures.Erdos.P931
