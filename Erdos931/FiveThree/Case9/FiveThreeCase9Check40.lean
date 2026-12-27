module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1368 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1368_bind : case9MRow_1368 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1368_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1368 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1368_ok : checkLimbsB 32 4294967296 1009 1919 1368 0 (spComb 0 case9MRow_1368 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1369 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1369_bind : case9MRow_1369 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1369_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1369 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1369_ok : checkLimbsB 32 4294967296 1009 1919 1369 0 (spComb 0 case9MRow_1369 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1370 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1370_bind : case9MRow_1370 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1370_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1370 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1370_ok : checkLimbsB 32 4294967296 1009 1919 1370 0 (spComb 0 case9MRow_1370 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1371 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1371_bind : case9MRow_1371 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1371_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1371 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1371_ok : checkLimbsB 32 4294967296 1009 1919 1371 0 (spComb 0 case9MRow_1371 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1372 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1372_bind : case9MRow_1372 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1372_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1372 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1372_ok : checkLimbsB 32 4294967296 1009 1919 1372 0 (spComb 0 case9MRow_1372 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1373 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1373_bind : case9MRow_1373 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1373_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1373 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1373_ok : checkLimbsB 32 4294967296 1009 1919 1373 0 (spComb 0 case9MRow_1373 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1374 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1374_bind : case9MRow_1374 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1374_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1374 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1374_ok : checkLimbsB 32 4294967296 1009 1919 1374 0 (spComb 0 case9MRow_1374 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1375 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1375_bind : case9MRow_1375 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1375_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1375 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1375_ok : checkLimbsB 32 4294967296 1009 1919 1375 0 (spComb 0 case9MRow_1375 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1376 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1376_bind : case9MRow_1376 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1376_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1376 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1376_ok : checkLimbsB 32 4294967296 1009 1919 1376 0 (spComb 0 case9MRow_1376 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1377 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1377_bind : case9MRow_1377 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1377_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1377 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1377_ok : checkLimbsB 32 4294967296 1009 1919 1377 0 (spComb 0 case9MRow_1377 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1378 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1378_bind : case9MRow_1378 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1378_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1378 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1378_ok : checkLimbsB 32 4294967296 1009 1919 1378 0 (spComb 0 case9MRow_1378 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1379 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1379_bind : case9MRow_1379 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1379_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1379 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1379_ok : checkLimbsB 32 4294967296 1009 1919 1379 0 (spComb 0 case9MRow_1379 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1380 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1380_bind : case9MRow_1380 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1380_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1380 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1380_ok : checkLimbsB 32 4294967296 1009 1919 1380 0 (spComb 0 case9MRow_1380 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1381 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1381_bind : case9MRow_1381 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1381_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1381 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1381_ok : checkLimbsB 32 4294967296 1009 1919 1381 0 (spComb 0 case9MRow_1381 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1382 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1382_bind : case9MRow_1382 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1382_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1382 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1382_ok : checkLimbsB 32 4294967296 1009 1919 1382 0 (spComb 0 case9MRow_1382 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1383 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1383_bind : case9MRow_1383 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1383_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1383 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1383_ok : checkLimbsB 32 4294967296 1009 1919 1383 0 (spComb 0 case9MRow_1383 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1384 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1384_bind : case9MRow_1384 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1384_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1384 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1384_ok : checkLimbsB 32 4294967296 1009 1919 1384 0 (spComb 0 case9MRow_1384 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1385 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1385_bind : case9MRow_1385 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1385_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1385 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1385_ok : checkLimbsB 32 4294967296 1009 1919 1385 0 (spComb 0 case9MRow_1385 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1386 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1386_bind : case9MRow_1386 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1386_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1386 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1386_ok : checkLimbsB 32 4294967296 1009 1919 1386 0 (spComb 0 case9MRow_1386 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1387 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1387_bind : case9MRow_1387 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1387_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1387 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1387_ok : checkLimbsB 32 4294967296 1009 1919 1387 0 (spComb 0 case9MRow_1387 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1388 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1388_bind : case9MRow_1388 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1388_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1388 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1388_ok : checkLimbsB 32 4294967296 1009 1919 1388 0 (spComb 0 case9MRow_1388 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1389 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1389_bind : case9MRow_1389 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1389_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1389 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1389_ok : checkLimbsB 32 4294967296 1009 1919 1389 0 (spComb 0 case9MRow_1389 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1390 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1390_bind : case9MRow_1390 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1390_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1390 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1390_ok : checkLimbsB 32 4294967296 1009 1919 1390 0 (spComb 0 case9MRow_1390 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1391 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1391_bind : case9MRow_1391 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1391_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1391 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1391_ok : checkLimbsB 32 4294967296 1009 1919 1391 0 (spComb 0 case9MRow_1391 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1392 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1392_bind : case9MRow_1392 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1392_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1392 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1392_ok : checkLimbsB 32 4294967296 1009 1919 1392 0 (spComb 0 case9MRow_1392 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1393 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1393_bind : case9MRow_1393 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1393_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1393 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1393_ok : checkLimbsB 32 4294967296 1009 1919 1393 0 (spComb 0 case9MRow_1393 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1394 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1394_bind : case9MRow_1394 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1394_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1394 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1394_ok : checkLimbsB 32 4294967296 1009 1919 1394 0 (spComb 0 case9MRow_1394 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1395 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1395_bind : case9MRow_1395 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1395_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1395 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1395_ok : checkLimbsB 32 4294967296 1009 1919 1395 0 (spComb 0 case9MRow_1395 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1396 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1396_bind : case9MRow_1396 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1396_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1396 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1396_ok : checkLimbsB 32 4294967296 1009 1919 1396 0 (spComb 0 case9MRow_1396 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
