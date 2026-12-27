module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_1359 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1359_bind : case5MRow_1359 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1359_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1359 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1359_ok : checkLimbsB 32 4294967296 1009 1397 1359 0 (spComb 0 case5MRow_1359 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1360 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1360_bind : case5MRow_1360 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1360_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1360 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1360_ok : checkLimbsB 32 4294967296 1009 1397 1360 0 (spComb 0 case5MRow_1360 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1361 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1361_bind : case5MRow_1361 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1361_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1361 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1361_ok : checkLimbsB 32 4294967296 1009 1397 1361 0 (spComb 0 case5MRow_1361 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1362 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1362_bind : case5MRow_1362 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1362_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1362 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1362_ok : checkLimbsB 32 4294967296 1009 1397 1362 0 (spComb 0 case5MRow_1362 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1363 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1363_bind : case5MRow_1363 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1363_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1363 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1363_ok : checkLimbsB 32 4294967296 1009 1397 1363 0 (spComb 0 case5MRow_1363 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1364 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1364_bind : case5MRow_1364 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1364_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1364 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1364_ok : checkLimbsB 32 4294967296 1009 1397 1364 0 (spComb 0 case5MRow_1364 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1365 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1365_bind : case5MRow_1365 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1365_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1365 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1365_ok : checkLimbsB 32 4294967296 1009 1397 1365 0 (spComb 0 case5MRow_1365 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1366 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1366_bind : case5MRow_1366 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1366_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1366 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1366_ok : checkLimbsB 32 4294967296 1009 1397 1366 0 (spComb 0 case5MRow_1366 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1367 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1367_bind : case5MRow_1367 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1367_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1367 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1367_ok : checkLimbsB 32 4294967296 1009 1397 1367 0 (spComb 0 case5MRow_1367 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1368 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1368_bind : case5MRow_1368 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1368_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1368 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1368_ok : checkLimbsB 32 4294967296 1009 1397 1368 0 (spComb 0 case5MRow_1368 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1369 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1369_bind : case5MRow_1369 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1369_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1369 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1369_ok : checkLimbsB 32 4294967296 1009 1397 1369 0 (spComb 0 case5MRow_1369 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1370 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1370_bind : case5MRow_1370 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1370_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1370 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1370_ok : checkLimbsB 32 4294967296 1009 1397 1370 0 (spComb 0 case5MRow_1370 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1371 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1371_bind : case5MRow_1371 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1371_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1371 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1371_ok : checkLimbsB 32 4294967296 1009 1397 1371 0 (spComb 0 case5MRow_1371 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1372 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1372_bind : case5MRow_1372 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1372_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1372 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1372_ok : checkLimbsB 32 4294967296 1009 1397 1372 0 (spComb 0 case5MRow_1372 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1373 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1373_bind : case5MRow_1373 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1373_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1373 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1373_ok : checkLimbsB 32 4294967296 1009 1397 1373 0 (spComb 0 case5MRow_1373 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1374 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1374_bind : case5MRow_1374 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1374_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1374 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1374_ok : checkLimbsB 32 4294967296 1009 1397 1374 0 (spComb 0 case5MRow_1374 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1375 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1375_bind : case5MRow_1375 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1375_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1375 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1375_ok : checkLimbsB 32 4294967296 1009 1397 1375 0 (spComb 0 case5MRow_1375 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1376 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1376_bind : case5MRow_1376 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1376_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1376 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1376_ok : checkLimbsB 32 4294967296 1009 1397 1376 0 (spComb 0 case5MRow_1376 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1377 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1377_bind : case5MRow_1377 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1377_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1377 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1377_ok : checkLimbsB 32 4294967296 1009 1397 1377 0 (spComb 0 case5MRow_1377 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1378 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1378_bind : case5MRow_1378 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1378_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1378 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1378_ok : checkLimbsB 32 4294967296 1009 1397 1378 0 (spComb 0 case5MRow_1378 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1379 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1379_bind : case5MRow_1379 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1379_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1379 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1379_ok : checkLimbsB 32 4294967296 1009 1397 1379 0 (spComb 0 case5MRow_1379 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1380 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1380_bind : case5MRow_1380 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1380_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1380 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1380_ok : checkLimbsB 32 4294967296 1009 1397 1380 0 (spComb 0 case5MRow_1380 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1381 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1381_bind : case5MRow_1381 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1381_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1381 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1381_ok : checkLimbsB 32 4294967296 1009 1397 1381 0 (spComb 0 case5MRow_1381 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1382 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1382_bind : case5MRow_1382 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1382_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1382 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1382_ok : checkLimbsB 32 4294967296 1009 1397 1382 0 (spComb 0 case5MRow_1382 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1383 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1383_bind : case5MRow_1383 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1383_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1383 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1383_ok : checkLimbsB 32 4294967296 1009 1397 1383 0 (spComb 0 case5MRow_1383 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1384 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1384_bind : case5MRow_1384 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1384_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1384 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1384_ok : checkLimbsB 32 4294967296 1009 1397 1384 0 (spComb 0 case5MRow_1384 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1385 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1385_bind : case5MRow_1385 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1385_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1385 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1385_ok : checkLimbsB 32 4294967296 1009 1397 1385 0 (spComb 0 case5MRow_1385 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1386 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1386_bind : case5MRow_1386 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1386_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1386 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1386_ok : checkLimbsB 32 4294967296 1009 1397 1386 0 (spComb 0 case5MRow_1386 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1387 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1387_bind : case5MRow_1387 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1387_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1387 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1387_ok : checkLimbsB 32 4294967296 1009 1397 1387 0 (spComb 0 case5MRow_1387 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1388 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1388_bind : case5MRow_1388 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1388_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1388 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1388_ok : checkLimbsB 32 4294967296 1009 1397 1388 0 (spComb 0 case5MRow_1388 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1389 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1389_bind : case5MRow_1389 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1389_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1389 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1389_ok : checkLimbsB 32 4294967296 1009 1397 1389 0 (spComb 0 case5MRow_1389 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1390 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1390_bind : case5MRow_1390 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1390_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1390 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1390_ok : checkLimbsB 32 4294967296 1009 1397 1390 0 (spComb 0 case5MRow_1390 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1391 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1391_bind : case5MRow_1391 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1391_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1391 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1391_ok : checkLimbsB 32 4294967296 1009 1397 1391 0 (spComb 0 case5MRow_1391 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1392 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1392_bind : case5MRow_1392 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1392_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1392 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1392_ok : checkLimbsB 32 4294967296 1009 1397 1392 0 (spComb 0 case5MRow_1392 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1393 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1393_bind : case5MRow_1393 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1393_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1393 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1393_ok : checkLimbsB 32 4294967296 1009 1397 1393 0 (spComb 0 case5MRow_1393 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1394 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1394_bind : case5MRow_1394 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1394_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1394 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1394_ok : checkLimbsB 32 4294967296 1009 1397 1394 0 (spComb 0 case5MRow_1394 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1395 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1395_bind : case5MRow_1395 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1395_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1395 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1395_ok : checkLimbsB 32 4294967296 1009 1397 1395 0 (spComb 0 case5MRow_1395 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_1396 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_1396_bind : case5MRow_1396 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 1396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_1396_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 1396 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_1396_ok : checkLimbsB 32 4294967296 1009 1397 1396 0 (spComb 0 case5MRow_1396 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_30 : List (List ℕ) := [
  case5MRow_1359, case5MRow_1360, case5MRow_1361, case5MRow_1362, case5MRow_1363, case5MRow_1364, case5MRow_1365, case5MRow_1366,
  case5MRow_1367, case5MRow_1368, case5MRow_1369, case5MRow_1370, case5MRow_1371, case5MRow_1372, case5MRow_1373, case5MRow_1374,
  case5MRow_1375, case5MRow_1376, case5MRow_1377, case5MRow_1378, case5MRow_1379, case5MRow_1380, case5MRow_1381, case5MRow_1382,
  case5MRow_1383, case5MRow_1384, case5MRow_1385, case5MRow_1386, case5MRow_1387, case5MRow_1388, case5MRow_1389, case5MRow_1390,
  case5MRow_1391, case5MRow_1392, case5MRow_1393, case5MRow_1394, case5MRow_1395, case5MRow_1396
]
theorem case5MRows_30_len : case5MRows_30.length = 38 := by simp only [case5MRows_30, List.length_cons, List.length_nil]

theorem case5NBound_c30 (i : ℕ) (h1 : 1359 ≤ i) (h2 : i < 1397) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1378
    (Packed53.rangeSplit 1368
      (Packed53.rangeSplit 1363
        (Packed53.rangeSplit 1361
          (Packed53.rangeSplit 1360
            (Packed53.rangeOne case5NBound_1359_ok)
            (Packed53.rangeOne case5NBound_1360_ok))
          (Packed53.rangeSplit 1362
            (Packed53.rangeOne case5NBound_1361_ok)
            (Packed53.rangeOne case5NBound_1362_ok)))
        (Packed53.rangeSplit 1365
          (Packed53.rangeSplit 1364
            (Packed53.rangeOne case5NBound_1363_ok)
            (Packed53.rangeOne case5NBound_1364_ok))
          (Packed53.rangeSplit 1366
            (Packed53.rangeOne case5NBound_1365_ok)
            (Packed53.rangeSplit 1367
              (Packed53.rangeOne case5NBound_1366_ok)
              (Packed53.rangeOne case5NBound_1367_ok)))))
      (Packed53.rangeSplit 1373
        (Packed53.rangeSplit 1370
          (Packed53.rangeSplit 1369
            (Packed53.rangeOne case5NBound_1368_ok)
            (Packed53.rangeOne case5NBound_1369_ok))
          (Packed53.rangeSplit 1371
            (Packed53.rangeOne case5NBound_1370_ok)
            (Packed53.rangeSplit 1372
              (Packed53.rangeOne case5NBound_1371_ok)
              (Packed53.rangeOne case5NBound_1372_ok))))
        (Packed53.rangeSplit 1375
          (Packed53.rangeSplit 1374
            (Packed53.rangeOne case5NBound_1373_ok)
            (Packed53.rangeOne case5NBound_1374_ok))
          (Packed53.rangeSplit 1376
            (Packed53.rangeOne case5NBound_1375_ok)
            (Packed53.rangeSplit 1377
              (Packed53.rangeOne case5NBound_1376_ok)
              (Packed53.rangeOne case5NBound_1377_ok))))))
    (Packed53.rangeSplit 1387
      (Packed53.rangeSplit 1382
        (Packed53.rangeSplit 1380
          (Packed53.rangeSplit 1379
            (Packed53.rangeOne case5NBound_1378_ok)
            (Packed53.rangeOne case5NBound_1379_ok))
          (Packed53.rangeSplit 1381
            (Packed53.rangeOne case5NBound_1380_ok)
            (Packed53.rangeOne case5NBound_1381_ok)))
        (Packed53.rangeSplit 1384
          (Packed53.rangeSplit 1383
            (Packed53.rangeOne case5NBound_1382_ok)
            (Packed53.rangeOne case5NBound_1383_ok))
          (Packed53.rangeSplit 1385
            (Packed53.rangeOne case5NBound_1384_ok)
            (Packed53.rangeSplit 1386
              (Packed53.rangeOne case5NBound_1385_ok)
              (Packed53.rangeOne case5NBound_1386_ok)))))
      (Packed53.rangeSplit 1392
        (Packed53.rangeSplit 1389
          (Packed53.rangeSplit 1388
            (Packed53.rangeOne case5NBound_1387_ok)
            (Packed53.rangeOne case5NBound_1388_ok))
          (Packed53.rangeSplit 1390
            (Packed53.rangeOne case5NBound_1389_ok)
            (Packed53.rangeSplit 1391
              (Packed53.rangeOne case5NBound_1390_ok)
              (Packed53.rangeOne case5NBound_1391_ok))))
        (Packed53.rangeSplit 1394
          (Packed53.rangeSplit 1393
            (Packed53.rangeOne case5NBound_1392_ok)
            (Packed53.rangeOne case5NBound_1393_ok))
          (Packed53.rangeSplit 1395
            (Packed53.rangeOne case5NBound_1394_ok)
            (Packed53.rangeSplit 1396
              (Packed53.rangeOne case5NBound_1395_ok)
              (Packed53.rangeOne case5NBound_1396_ok)))))))

theorem case5MRow_bind_c30 (i : ℕ) (h1 : 1359 ≤ i) (h2 : i < 1397) :
    case5MRows_30.getD (i - 1359) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1378
    (Packed53.rangeSplit 1368
      (Packed53.rangeSplit 1363
        (Packed53.rangeSplit 1361
          (Packed53.rangeSplit 1360
            (Packed53.rangeOne case5MRow_1359_bind)
            (Packed53.rangeOne case5MRow_1360_bind))
          (Packed53.rangeSplit 1362
            (Packed53.rangeOne case5MRow_1361_bind)
            (Packed53.rangeOne case5MRow_1362_bind)))
        (Packed53.rangeSplit 1365
          (Packed53.rangeSplit 1364
            (Packed53.rangeOne case5MRow_1363_bind)
            (Packed53.rangeOne case5MRow_1364_bind))
          (Packed53.rangeSplit 1366
            (Packed53.rangeOne case5MRow_1365_bind)
            (Packed53.rangeSplit 1367
              (Packed53.rangeOne case5MRow_1366_bind)
              (Packed53.rangeOne case5MRow_1367_bind)))))
      (Packed53.rangeSplit 1373
        (Packed53.rangeSplit 1370
          (Packed53.rangeSplit 1369
            (Packed53.rangeOne case5MRow_1368_bind)
            (Packed53.rangeOne case5MRow_1369_bind))
          (Packed53.rangeSplit 1371
            (Packed53.rangeOne case5MRow_1370_bind)
            (Packed53.rangeSplit 1372
              (Packed53.rangeOne case5MRow_1371_bind)
              (Packed53.rangeOne case5MRow_1372_bind))))
        (Packed53.rangeSplit 1375
          (Packed53.rangeSplit 1374
            (Packed53.rangeOne case5MRow_1373_bind)
            (Packed53.rangeOne case5MRow_1374_bind))
          (Packed53.rangeSplit 1376
            (Packed53.rangeOne case5MRow_1375_bind)
            (Packed53.rangeSplit 1377
              (Packed53.rangeOne case5MRow_1376_bind)
              (Packed53.rangeOne case5MRow_1377_bind))))))
    (Packed53.rangeSplit 1387
      (Packed53.rangeSplit 1382
        (Packed53.rangeSplit 1380
          (Packed53.rangeSplit 1379
            (Packed53.rangeOne case5MRow_1378_bind)
            (Packed53.rangeOne case5MRow_1379_bind))
          (Packed53.rangeSplit 1381
            (Packed53.rangeOne case5MRow_1380_bind)
            (Packed53.rangeOne case5MRow_1381_bind)))
        (Packed53.rangeSplit 1384
          (Packed53.rangeSplit 1383
            (Packed53.rangeOne case5MRow_1382_bind)
            (Packed53.rangeOne case5MRow_1383_bind))
          (Packed53.rangeSplit 1385
            (Packed53.rangeOne case5MRow_1384_bind)
            (Packed53.rangeSplit 1386
              (Packed53.rangeOne case5MRow_1385_bind)
              (Packed53.rangeOne case5MRow_1386_bind)))))
      (Packed53.rangeSplit 1392
        (Packed53.rangeSplit 1389
          (Packed53.rangeSplit 1388
            (Packed53.rangeOne case5MRow_1387_bind)
            (Packed53.rangeOne case5MRow_1388_bind))
          (Packed53.rangeSplit 1390
            (Packed53.rangeOne case5MRow_1389_bind)
            (Packed53.rangeSplit 1391
              (Packed53.rangeOne case5MRow_1390_bind)
              (Packed53.rangeOne case5MRow_1391_bind))))
        (Packed53.rangeSplit 1394
          (Packed53.rangeSplit 1393
            (Packed53.rangeOne case5MRow_1392_bind)
            (Packed53.rangeOne case5MRow_1393_bind))
          (Packed53.rangeSplit 1395
            (Packed53.rangeOne case5MRow_1394_bind)
            (Packed53.rangeSplit 1396
              (Packed53.rangeOne case5MRow_1395_bind)
              (Packed53.rangeOne case5MRow_1396_bind)))))))

theorem case5Row_ok_c30 (i : ℕ) (h1 : 1359 ≤ i) (h2 : i < 1397) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_30.getD (i - 1359) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1378
    (Packed53.rangeSplit 1368
      (Packed53.rangeSplit 1363
        (Packed53.rangeSplit 1361
          (Packed53.rangeSplit 1360
            (Packed53.rangeOne case5Row_1359_ok)
            (Packed53.rangeOne case5Row_1360_ok))
          (Packed53.rangeSplit 1362
            (Packed53.rangeOne case5Row_1361_ok)
            (Packed53.rangeOne case5Row_1362_ok)))
        (Packed53.rangeSplit 1365
          (Packed53.rangeSplit 1364
            (Packed53.rangeOne case5Row_1363_ok)
            (Packed53.rangeOne case5Row_1364_ok))
          (Packed53.rangeSplit 1366
            (Packed53.rangeOne case5Row_1365_ok)
            (Packed53.rangeSplit 1367
              (Packed53.rangeOne case5Row_1366_ok)
              (Packed53.rangeOne case5Row_1367_ok)))))
      (Packed53.rangeSplit 1373
        (Packed53.rangeSplit 1370
          (Packed53.rangeSplit 1369
            (Packed53.rangeOne case5Row_1368_ok)
            (Packed53.rangeOne case5Row_1369_ok))
          (Packed53.rangeSplit 1371
            (Packed53.rangeOne case5Row_1370_ok)
            (Packed53.rangeSplit 1372
              (Packed53.rangeOne case5Row_1371_ok)
              (Packed53.rangeOne case5Row_1372_ok))))
        (Packed53.rangeSplit 1375
          (Packed53.rangeSplit 1374
            (Packed53.rangeOne case5Row_1373_ok)
            (Packed53.rangeOne case5Row_1374_ok))
          (Packed53.rangeSplit 1376
            (Packed53.rangeOne case5Row_1375_ok)
            (Packed53.rangeSplit 1377
              (Packed53.rangeOne case5Row_1376_ok)
              (Packed53.rangeOne case5Row_1377_ok))))))
    (Packed53.rangeSplit 1387
      (Packed53.rangeSplit 1382
        (Packed53.rangeSplit 1380
          (Packed53.rangeSplit 1379
            (Packed53.rangeOne case5Row_1378_ok)
            (Packed53.rangeOne case5Row_1379_ok))
          (Packed53.rangeSplit 1381
            (Packed53.rangeOne case5Row_1380_ok)
            (Packed53.rangeOne case5Row_1381_ok)))
        (Packed53.rangeSplit 1384
          (Packed53.rangeSplit 1383
            (Packed53.rangeOne case5Row_1382_ok)
            (Packed53.rangeOne case5Row_1383_ok))
          (Packed53.rangeSplit 1385
            (Packed53.rangeOne case5Row_1384_ok)
            (Packed53.rangeSplit 1386
              (Packed53.rangeOne case5Row_1385_ok)
              (Packed53.rangeOne case5Row_1386_ok)))))
      (Packed53.rangeSplit 1392
        (Packed53.rangeSplit 1389
          (Packed53.rangeSplit 1388
            (Packed53.rangeOne case5Row_1387_ok)
            (Packed53.rangeOne case5Row_1388_ok))
          (Packed53.rangeSplit 1390
            (Packed53.rangeOne case5Row_1389_ok)
            (Packed53.rangeSplit 1391
              (Packed53.rangeOne case5Row_1390_ok)
              (Packed53.rangeOne case5Row_1391_ok))))
        (Packed53.rangeSplit 1394
          (Packed53.rangeSplit 1393
            (Packed53.rangeOne case5Row_1392_ok)
            (Packed53.rangeOne case5Row_1393_ok))
          (Packed53.rangeSplit 1395
            (Packed53.rangeOne case5Row_1394_ok)
            (Packed53.rangeSplit 1396
              (Packed53.rangeOne case5Row_1395_ok)
              (Packed53.rangeOne case5Row_1396_ok)))))))

end Conjectures.Erdos.P931
