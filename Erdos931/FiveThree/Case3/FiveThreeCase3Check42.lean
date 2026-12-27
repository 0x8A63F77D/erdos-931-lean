module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_1379 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1379_bind : case3MRow_1379 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1379_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1379 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1379_ok : checkLimbsB 32 4294967296 1009 1649 1379 0 (spComb 0 case3MRow_1379 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1380 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1380_bind : case3MRow_1380 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1380_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1380 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1380_ok : checkLimbsB 32 4294967296 1009 1649 1380 0 (spComb 0 case3MRow_1380 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1381 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1381_bind : case3MRow_1381 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1381_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1381 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1381_ok : checkLimbsB 32 4294967296 1009 1649 1381 0 (spComb 0 case3MRow_1381 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1382 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1382_bind : case3MRow_1382 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1382_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1382 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1382_ok : checkLimbsB 32 4294967296 1009 1649 1382 0 (spComb 0 case3MRow_1382 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1383 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1383_bind : case3MRow_1383 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1383_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1383 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1383_ok : checkLimbsB 32 4294967296 1009 1649 1383 0 (spComb 0 case3MRow_1383 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1384 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1384_bind : case3MRow_1384 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1384_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1384 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1384_ok : checkLimbsB 32 4294967296 1009 1649 1384 0 (spComb 0 case3MRow_1384 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1385 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1385_bind : case3MRow_1385 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1385_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1385 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1385_ok : checkLimbsB 32 4294967296 1009 1649 1385 0 (spComb 0 case3MRow_1385 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1386 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1386_bind : case3MRow_1386 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1386_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1386 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1386_ok : checkLimbsB 32 4294967296 1009 1649 1386 0 (spComb 0 case3MRow_1386 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1387 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1387_bind : case3MRow_1387 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1387_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1387 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1387_ok : checkLimbsB 32 4294967296 1009 1649 1387 0 (spComb 0 case3MRow_1387 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1388 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1388_bind : case3MRow_1388 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1388_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1388 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1388_ok : checkLimbsB 32 4294967296 1009 1649 1388 0 (spComb 0 case3MRow_1388 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1389 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1389_bind : case3MRow_1389 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1389_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1389 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1389_ok : checkLimbsB 32 4294967296 1009 1649 1389 0 (spComb 0 case3MRow_1389 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1390 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1390_bind : case3MRow_1390 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1390_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1390 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1390_ok : checkLimbsB 32 4294967296 1009 1649 1390 0 (spComb 0 case3MRow_1390 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1391 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1391_bind : case3MRow_1391 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1391_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1391 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1391_ok : checkLimbsB 32 4294967296 1009 1649 1391 0 (spComb 0 case3MRow_1391 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1392 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1392_bind : case3MRow_1392 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1392_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1392 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1392_ok : checkLimbsB 32 4294967296 1009 1649 1392 0 (spComb 0 case3MRow_1392 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1393 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1393_bind : case3MRow_1393 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1393_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1393 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1393_ok : checkLimbsB 32 4294967296 1009 1649 1393 0 (spComb 0 case3MRow_1393 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1394 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1394_bind : case3MRow_1394 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1394_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1394 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1394_ok : checkLimbsB 32 4294967296 1009 1649 1394 0 (spComb 0 case3MRow_1394 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1395 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1395_bind : case3MRow_1395 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1395_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1395 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1395_ok : checkLimbsB 32 4294967296 1009 1649 1395 0 (spComb 0 case3MRow_1395 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1396 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1396_bind : case3MRow_1396 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1396_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1396 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1396_ok : checkLimbsB 32 4294967296 1009 1649 1396 0 (spComb 0 case3MRow_1396 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1397 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1397_bind : case3MRow_1397 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1397_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1397 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1397_ok : checkLimbsB 32 4294967296 1009 1649 1397 0 (spComb 0 case3MRow_1397 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1398 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1398_bind : case3MRow_1398 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1398_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1398 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1398_ok : checkLimbsB 32 4294967296 1009 1649 1398 0 (spComb 0 case3MRow_1398 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1399 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1399_bind : case3MRow_1399 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1399_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1399 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1399_ok : checkLimbsB 32 4294967296 1009 1649 1399 0 (spComb 0 case3MRow_1399 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1400 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1400_bind : case3MRow_1400 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1400_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1400 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1400_ok : checkLimbsB 32 4294967296 1009 1649 1400 0 (spComb 0 case3MRow_1400 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1401 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1401_bind : case3MRow_1401 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1401_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1401 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1401_ok : checkLimbsB 32 4294967296 1009 1649 1401 0 (spComb 0 case3MRow_1401 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1402 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1402_bind : case3MRow_1402 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1402_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1402 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1402_ok : checkLimbsB 32 4294967296 1009 1649 1402 0 (spComb 0 case3MRow_1402 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1403 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1403_bind : case3MRow_1403 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1403_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1403 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1403_ok : checkLimbsB 32 4294967296 1009 1649 1403 0 (spComb 0 case3MRow_1403 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1404 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1404_bind : case3MRow_1404 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1404_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1404 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1404_ok : checkLimbsB 32 4294967296 1009 1649 1404 0 (spComb 0 case3MRow_1404 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1405 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1405_bind : case3MRow_1405 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1405_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1405 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1405_ok : checkLimbsB 32 4294967296 1009 1649 1405 0 (spComb 0 case3MRow_1405 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1406 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1406_bind : case3MRow_1406 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1406_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1406 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1406_ok : checkLimbsB 32 4294967296 1009 1649 1406 0 (spComb 0 case3MRow_1406 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1407 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1407_bind : case3MRow_1407 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1407_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1407 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1407_ok : checkLimbsB 32 4294967296 1009 1649 1407 0 (spComb 0 case3MRow_1407 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1408 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1408_bind : case3MRow_1408 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1408_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1408 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1408_ok : checkLimbsB 32 4294967296 1009 1649 1408 0 (spComb 0 case3MRow_1408 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1409 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1409_bind : case3MRow_1409 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1409_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1409 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1409_ok : checkLimbsB 32 4294967296 1009 1649 1409 0 (spComb 0 case3MRow_1409 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1410 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1410_bind : case3MRow_1410 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1410_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1410 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1410_ok : checkLimbsB 32 4294967296 1009 1649 1410 0 (spComb 0 case3MRow_1410 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1411 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1411_bind : case3MRow_1411 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1411_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1411 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1411_ok : checkLimbsB 32 4294967296 1009 1649 1411 0 (spComb 0 case3MRow_1411 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1412 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1412_bind : case3MRow_1412 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1412_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1412 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1412_ok : checkLimbsB 32 4294967296 1009 1649 1412 0 (spComb 0 case3MRow_1412 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1413 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1413_bind : case3MRow_1413 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1413_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1413 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1413_ok : checkLimbsB 32 4294967296 1009 1649 1413 0 (spComb 0 case3MRow_1413 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1414 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1414_bind : case3MRow_1414 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1414_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1414 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1414_ok : checkLimbsB 32 4294967296 1009 1649 1414 0 (spComb 0 case3MRow_1414 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1415 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1415_bind : case3MRow_1415 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1415_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1415 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1415_ok : checkLimbsB 32 4294967296 1009 1649 1415 0 (spComb 0 case3MRow_1415 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_42 : List (List ℕ) := [
  case3MRow_1379, case3MRow_1380, case3MRow_1381, case3MRow_1382, case3MRow_1383, case3MRow_1384, case3MRow_1385, case3MRow_1386,
  case3MRow_1387, case3MRow_1388, case3MRow_1389, case3MRow_1390, case3MRow_1391, case3MRow_1392, case3MRow_1393, case3MRow_1394,
  case3MRow_1395, case3MRow_1396, case3MRow_1397, case3MRow_1398, case3MRow_1399, case3MRow_1400, case3MRow_1401, case3MRow_1402,
  case3MRow_1403, case3MRow_1404, case3MRow_1405, case3MRow_1406, case3MRow_1407, case3MRow_1408, case3MRow_1409, case3MRow_1410,
  case3MRow_1411, case3MRow_1412, case3MRow_1413, case3MRow_1414, case3MRow_1415
]
theorem case3MRows_42_len : case3MRows_42.length = 37 := by simp only [case3MRows_42, List.length_cons, List.length_nil]

theorem case3NBound_c42 (i : ℕ) (h1 : 1379 ≤ i) (h2 : i < 1416) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1397
    (Packed53.rangeSplit 1388
      (Packed53.rangeSplit 1383
        (Packed53.rangeSplit 1381
          (Packed53.rangeSplit 1380
            (Packed53.rangeOne case3NBound_1379_ok)
            (Packed53.rangeOne case3NBound_1380_ok))
          (Packed53.rangeSplit 1382
            (Packed53.rangeOne case3NBound_1381_ok)
            (Packed53.rangeOne case3NBound_1382_ok)))
        (Packed53.rangeSplit 1385
          (Packed53.rangeSplit 1384
            (Packed53.rangeOne case3NBound_1383_ok)
            (Packed53.rangeOne case3NBound_1384_ok))
          (Packed53.rangeSplit 1386
            (Packed53.rangeOne case3NBound_1385_ok)
            (Packed53.rangeSplit 1387
              (Packed53.rangeOne case3NBound_1386_ok)
              (Packed53.rangeOne case3NBound_1387_ok)))))
      (Packed53.rangeSplit 1392
        (Packed53.rangeSplit 1390
          (Packed53.rangeSplit 1389
            (Packed53.rangeOne case3NBound_1388_ok)
            (Packed53.rangeOne case3NBound_1389_ok))
          (Packed53.rangeSplit 1391
            (Packed53.rangeOne case3NBound_1390_ok)
            (Packed53.rangeOne case3NBound_1391_ok)))
        (Packed53.rangeSplit 1394
          (Packed53.rangeSplit 1393
            (Packed53.rangeOne case3NBound_1392_ok)
            (Packed53.rangeOne case3NBound_1393_ok))
          (Packed53.rangeSplit 1395
            (Packed53.rangeOne case3NBound_1394_ok)
            (Packed53.rangeSplit 1396
              (Packed53.rangeOne case3NBound_1395_ok)
              (Packed53.rangeOne case3NBound_1396_ok))))))
    (Packed53.rangeSplit 1406
      (Packed53.rangeSplit 1401
        (Packed53.rangeSplit 1399
          (Packed53.rangeSplit 1398
            (Packed53.rangeOne case3NBound_1397_ok)
            (Packed53.rangeOne case3NBound_1398_ok))
          (Packed53.rangeSplit 1400
            (Packed53.rangeOne case3NBound_1399_ok)
            (Packed53.rangeOne case3NBound_1400_ok)))
        (Packed53.rangeSplit 1403
          (Packed53.rangeSplit 1402
            (Packed53.rangeOne case3NBound_1401_ok)
            (Packed53.rangeOne case3NBound_1402_ok))
          (Packed53.rangeSplit 1404
            (Packed53.rangeOne case3NBound_1403_ok)
            (Packed53.rangeSplit 1405
              (Packed53.rangeOne case3NBound_1404_ok)
              (Packed53.rangeOne case3NBound_1405_ok)))))
      (Packed53.rangeSplit 1411
        (Packed53.rangeSplit 1408
          (Packed53.rangeSplit 1407
            (Packed53.rangeOne case3NBound_1406_ok)
            (Packed53.rangeOne case3NBound_1407_ok))
          (Packed53.rangeSplit 1409
            (Packed53.rangeOne case3NBound_1408_ok)
            (Packed53.rangeSplit 1410
              (Packed53.rangeOne case3NBound_1409_ok)
              (Packed53.rangeOne case3NBound_1410_ok))))
        (Packed53.rangeSplit 1413
          (Packed53.rangeSplit 1412
            (Packed53.rangeOne case3NBound_1411_ok)
            (Packed53.rangeOne case3NBound_1412_ok))
          (Packed53.rangeSplit 1414
            (Packed53.rangeOne case3NBound_1413_ok)
            (Packed53.rangeSplit 1415
              (Packed53.rangeOne case3NBound_1414_ok)
              (Packed53.rangeOne case3NBound_1415_ok)))))))

theorem case3MRow_bind_c42 (i : ℕ) (h1 : 1379 ≤ i) (h2 : i < 1416) :
    case3MRows_42.getD (i - 1379) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1397
    (Packed53.rangeSplit 1388
      (Packed53.rangeSplit 1383
        (Packed53.rangeSplit 1381
          (Packed53.rangeSplit 1380
            (Packed53.rangeOne case3MRow_1379_bind)
            (Packed53.rangeOne case3MRow_1380_bind))
          (Packed53.rangeSplit 1382
            (Packed53.rangeOne case3MRow_1381_bind)
            (Packed53.rangeOne case3MRow_1382_bind)))
        (Packed53.rangeSplit 1385
          (Packed53.rangeSplit 1384
            (Packed53.rangeOne case3MRow_1383_bind)
            (Packed53.rangeOne case3MRow_1384_bind))
          (Packed53.rangeSplit 1386
            (Packed53.rangeOne case3MRow_1385_bind)
            (Packed53.rangeSplit 1387
              (Packed53.rangeOne case3MRow_1386_bind)
              (Packed53.rangeOne case3MRow_1387_bind)))))
      (Packed53.rangeSplit 1392
        (Packed53.rangeSplit 1390
          (Packed53.rangeSplit 1389
            (Packed53.rangeOne case3MRow_1388_bind)
            (Packed53.rangeOne case3MRow_1389_bind))
          (Packed53.rangeSplit 1391
            (Packed53.rangeOne case3MRow_1390_bind)
            (Packed53.rangeOne case3MRow_1391_bind)))
        (Packed53.rangeSplit 1394
          (Packed53.rangeSplit 1393
            (Packed53.rangeOne case3MRow_1392_bind)
            (Packed53.rangeOne case3MRow_1393_bind))
          (Packed53.rangeSplit 1395
            (Packed53.rangeOne case3MRow_1394_bind)
            (Packed53.rangeSplit 1396
              (Packed53.rangeOne case3MRow_1395_bind)
              (Packed53.rangeOne case3MRow_1396_bind))))))
    (Packed53.rangeSplit 1406
      (Packed53.rangeSplit 1401
        (Packed53.rangeSplit 1399
          (Packed53.rangeSplit 1398
            (Packed53.rangeOne case3MRow_1397_bind)
            (Packed53.rangeOne case3MRow_1398_bind))
          (Packed53.rangeSplit 1400
            (Packed53.rangeOne case3MRow_1399_bind)
            (Packed53.rangeOne case3MRow_1400_bind)))
        (Packed53.rangeSplit 1403
          (Packed53.rangeSplit 1402
            (Packed53.rangeOne case3MRow_1401_bind)
            (Packed53.rangeOne case3MRow_1402_bind))
          (Packed53.rangeSplit 1404
            (Packed53.rangeOne case3MRow_1403_bind)
            (Packed53.rangeSplit 1405
              (Packed53.rangeOne case3MRow_1404_bind)
              (Packed53.rangeOne case3MRow_1405_bind)))))
      (Packed53.rangeSplit 1411
        (Packed53.rangeSplit 1408
          (Packed53.rangeSplit 1407
            (Packed53.rangeOne case3MRow_1406_bind)
            (Packed53.rangeOne case3MRow_1407_bind))
          (Packed53.rangeSplit 1409
            (Packed53.rangeOne case3MRow_1408_bind)
            (Packed53.rangeSplit 1410
              (Packed53.rangeOne case3MRow_1409_bind)
              (Packed53.rangeOne case3MRow_1410_bind))))
        (Packed53.rangeSplit 1413
          (Packed53.rangeSplit 1412
            (Packed53.rangeOne case3MRow_1411_bind)
            (Packed53.rangeOne case3MRow_1412_bind))
          (Packed53.rangeSplit 1414
            (Packed53.rangeOne case3MRow_1413_bind)
            (Packed53.rangeSplit 1415
              (Packed53.rangeOne case3MRow_1414_bind)
              (Packed53.rangeOne case3MRow_1415_bind)))))))

theorem case3Row_ok_c42 (i : ℕ) (h1 : 1379 ≤ i) (h2 : i < 1416) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_42.getD (i - 1379) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1397
    (Packed53.rangeSplit 1388
      (Packed53.rangeSplit 1383
        (Packed53.rangeSplit 1381
          (Packed53.rangeSplit 1380
            (Packed53.rangeOne case3Row_1379_ok)
            (Packed53.rangeOne case3Row_1380_ok))
          (Packed53.rangeSplit 1382
            (Packed53.rangeOne case3Row_1381_ok)
            (Packed53.rangeOne case3Row_1382_ok)))
        (Packed53.rangeSplit 1385
          (Packed53.rangeSplit 1384
            (Packed53.rangeOne case3Row_1383_ok)
            (Packed53.rangeOne case3Row_1384_ok))
          (Packed53.rangeSplit 1386
            (Packed53.rangeOne case3Row_1385_ok)
            (Packed53.rangeSplit 1387
              (Packed53.rangeOne case3Row_1386_ok)
              (Packed53.rangeOne case3Row_1387_ok)))))
      (Packed53.rangeSplit 1392
        (Packed53.rangeSplit 1390
          (Packed53.rangeSplit 1389
            (Packed53.rangeOne case3Row_1388_ok)
            (Packed53.rangeOne case3Row_1389_ok))
          (Packed53.rangeSplit 1391
            (Packed53.rangeOne case3Row_1390_ok)
            (Packed53.rangeOne case3Row_1391_ok)))
        (Packed53.rangeSplit 1394
          (Packed53.rangeSplit 1393
            (Packed53.rangeOne case3Row_1392_ok)
            (Packed53.rangeOne case3Row_1393_ok))
          (Packed53.rangeSplit 1395
            (Packed53.rangeOne case3Row_1394_ok)
            (Packed53.rangeSplit 1396
              (Packed53.rangeOne case3Row_1395_ok)
              (Packed53.rangeOne case3Row_1396_ok))))))
    (Packed53.rangeSplit 1406
      (Packed53.rangeSplit 1401
        (Packed53.rangeSplit 1399
          (Packed53.rangeSplit 1398
            (Packed53.rangeOne case3Row_1397_ok)
            (Packed53.rangeOne case3Row_1398_ok))
          (Packed53.rangeSplit 1400
            (Packed53.rangeOne case3Row_1399_ok)
            (Packed53.rangeOne case3Row_1400_ok)))
        (Packed53.rangeSplit 1403
          (Packed53.rangeSplit 1402
            (Packed53.rangeOne case3Row_1401_ok)
            (Packed53.rangeOne case3Row_1402_ok))
          (Packed53.rangeSplit 1404
            (Packed53.rangeOne case3Row_1403_ok)
            (Packed53.rangeSplit 1405
              (Packed53.rangeOne case3Row_1404_ok)
              (Packed53.rangeOne case3Row_1405_ok)))))
      (Packed53.rangeSplit 1411
        (Packed53.rangeSplit 1408
          (Packed53.rangeSplit 1407
            (Packed53.rangeOne case3Row_1406_ok)
            (Packed53.rangeOne case3Row_1407_ok))
          (Packed53.rangeSplit 1409
            (Packed53.rangeOne case3Row_1408_ok)
            (Packed53.rangeSplit 1410
              (Packed53.rangeOne case3Row_1409_ok)
              (Packed53.rangeOne case3Row_1410_ok))))
        (Packed53.rangeSplit 1413
          (Packed53.rangeSplit 1412
            (Packed53.rangeOne case3Row_1411_ok)
            (Packed53.rangeOne case3Row_1412_ok))
          (Packed53.rangeSplit 1414
            (Packed53.rangeOne case3Row_1413_ok)
            (Packed53.rangeSplit 1415
              (Packed53.rangeOne case3Row_1414_ok)
              (Packed53.rangeOne case3Row_1415_ok)))))))

end Conjectures.Erdos.P931
