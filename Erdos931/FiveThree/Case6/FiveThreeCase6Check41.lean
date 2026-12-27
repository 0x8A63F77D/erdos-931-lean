module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_1414 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1414_bind : case6MRow_1414 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1414_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1414 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1414_ok : checkLimbsB 32 4294967296 1009 1601 1414 0 (spComb 0 case6MRow_1414 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1415 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1415_bind : case6MRow_1415 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1415_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1415 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1415_ok : checkLimbsB 32 4294967296 1009 1601 1415 0 (spComb 0 case6MRow_1415 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1416 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1416_bind : case6MRow_1416 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1416_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1416 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1416_ok : checkLimbsB 32 4294967296 1009 1601 1416 0 (spComb 0 case6MRow_1416 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1417 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1417_bind : case6MRow_1417 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1417_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1417 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1417_ok : checkLimbsB 32 4294967296 1009 1601 1417 0 (spComb 0 case6MRow_1417 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1418 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1418_bind : case6MRow_1418 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1418_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1418 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1418_ok : checkLimbsB 32 4294967296 1009 1601 1418 0 (spComb 0 case6MRow_1418 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1419 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1419 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1419_bind : case6MRow_1419 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1419 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1419_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1419 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1419_ok : checkLimbsB 32 4294967296 1009 1601 1419 0 (spComb 0 case6MRow_1419 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1420 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1420 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1420_bind : case6MRow_1420 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1420 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1420_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1420 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1420_ok : checkLimbsB 32 4294967296 1009 1601 1420 0 (spComb 0 case6MRow_1420 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1421 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1421 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1421_bind : case6MRow_1421 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1421 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1421_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1421 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1421_ok : checkLimbsB 32 4294967296 1009 1601 1421 0 (spComb 0 case6MRow_1421 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1422 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1422 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1422_bind : case6MRow_1422 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1422 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1422_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1422 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1422_ok : checkLimbsB 32 4294967296 1009 1601 1422 0 (spComb 0 case6MRow_1422 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1423 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1423 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1423_bind : case6MRow_1423 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1423 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1423_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1423 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1423_ok : checkLimbsB 32 4294967296 1009 1601 1423 0 (spComb 0 case6MRow_1423 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1424 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1424 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1424_bind : case6MRow_1424 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1424 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1424_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1424 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1424_ok : checkLimbsB 32 4294967296 1009 1601 1424 0 (spComb 0 case6MRow_1424 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1425 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1425 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1425_bind : case6MRow_1425 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1425 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1425_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1425 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1425_ok : checkLimbsB 32 4294967296 1009 1601 1425 0 (spComb 0 case6MRow_1425 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1426 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1426 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1426_bind : case6MRow_1426 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1426 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1426_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1426 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1426_ok : checkLimbsB 32 4294967296 1009 1601 1426 0 (spComb 0 case6MRow_1426 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1427 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1427 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1427_bind : case6MRow_1427 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1427 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1427_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1427 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1427_ok : checkLimbsB 32 4294967296 1009 1601 1427 0 (spComb 0 case6MRow_1427 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1428 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1428 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1428_bind : case6MRow_1428 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1428 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1428_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1428 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1428_ok : checkLimbsB 32 4294967296 1009 1601 1428 0 (spComb 0 case6MRow_1428 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1429 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1429 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1429_bind : case6MRow_1429 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1429 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1429_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1429 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1429_ok : checkLimbsB 32 4294967296 1009 1601 1429 0 (spComb 0 case6MRow_1429 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1430 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1430 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1430_bind : case6MRow_1430 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1430 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1430_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1430 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1430_ok : checkLimbsB 32 4294967296 1009 1601 1430 0 (spComb 0 case6MRow_1430 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1431 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1431 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1431_bind : case6MRow_1431 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1431 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1431_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1431 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1431_ok : checkLimbsB 32 4294967296 1009 1601 1431 0 (spComb 0 case6MRow_1431 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1432 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1432 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1432_bind : case6MRow_1432 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1432 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1432_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1432 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1432_ok : checkLimbsB 32 4294967296 1009 1601 1432 0 (spComb 0 case6MRow_1432 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1433 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1433 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1433_bind : case6MRow_1433 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1433 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1433_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1433 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1433_ok : checkLimbsB 32 4294967296 1009 1601 1433 0 (spComb 0 case6MRow_1433 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1434 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1434 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1434_bind : case6MRow_1434 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1434 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1434_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1434 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1434_ok : checkLimbsB 32 4294967296 1009 1601 1434 0 (spComb 0 case6MRow_1434 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1435 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1435 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1435_bind : case6MRow_1435 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1435 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1435_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1435 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1435_ok : checkLimbsB 32 4294967296 1009 1601 1435 0 (spComb 0 case6MRow_1435 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1436 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1436 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1436_bind : case6MRow_1436 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1436 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1436_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1436 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1436_ok : checkLimbsB 32 4294967296 1009 1601 1436 0 (spComb 0 case6MRow_1436 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1437 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1437 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1437_bind : case6MRow_1437 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1437 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1437_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1437 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1437_ok : checkLimbsB 32 4294967296 1009 1601 1437 0 (spComb 0 case6MRow_1437 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1438 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1438 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1438_bind : case6MRow_1438 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1438 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1438_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1438 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1438_ok : checkLimbsB 32 4294967296 1009 1601 1438 0 (spComb 0 case6MRow_1438 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1439 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1439 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1439_bind : case6MRow_1439 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1439 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1439_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1439 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1439_ok : checkLimbsB 32 4294967296 1009 1601 1439 0 (spComb 0 case6MRow_1439 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1440 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1440 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1440_bind : case6MRow_1440 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1440 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1440_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1440 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1440_ok : checkLimbsB 32 4294967296 1009 1601 1440 0 (spComb 0 case6MRow_1440 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1441 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1441 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1441_bind : case6MRow_1441 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1441 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1441_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1441 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1441_ok : checkLimbsB 32 4294967296 1009 1601 1441 0 (spComb 0 case6MRow_1441 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1442 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1442 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1442_bind : case6MRow_1442 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1442 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1442_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1442 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1442_ok : checkLimbsB 32 4294967296 1009 1601 1442 0 (spComb 0 case6MRow_1442 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1443 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1443 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1443_bind : case6MRow_1443 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1443 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1443_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1443 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1443_ok : checkLimbsB 32 4294967296 1009 1601 1443 0 (spComb 0 case6MRow_1443 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1444 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1444 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1444_bind : case6MRow_1444 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1444 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1444_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1444 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1444_ok : checkLimbsB 32 4294967296 1009 1601 1444 0 (spComb 0 case6MRow_1444 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1445 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1445 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1445_bind : case6MRow_1445 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1445 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1445_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1445 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1445_ok : checkLimbsB 32 4294967296 1009 1601 1445 0 (spComb 0 case6MRow_1445 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1446 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1446 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1446_bind : case6MRow_1446 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1446 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1446_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1446 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1446_ok : checkLimbsB 32 4294967296 1009 1601 1446 0 (spComb 0 case6MRow_1446 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1447 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1447 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1447_bind : case6MRow_1447 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1447 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1447_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1447 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1447_ok : checkLimbsB 32 4294967296 1009 1601 1447 0 (spComb 0 case6MRow_1447 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1448 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1448 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1448_bind : case6MRow_1448 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1448 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1448_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1448 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1448_ok : checkLimbsB 32 4294967296 1009 1601 1448 0 (spComb 0 case6MRow_1448 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1449 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1449 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1449_bind : case6MRow_1449 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1449 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1449_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1449 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1449_ok : checkLimbsB 32 4294967296 1009 1601 1449 0 (spComb 0 case6MRow_1449 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1450 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1450 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1450_bind : case6MRow_1450 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1450 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1450_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1450 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1450_ok : checkLimbsB 32 4294967296 1009 1601 1450 0 (spComb 0 case6MRow_1450 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1451 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1451 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1451_bind : case6MRow_1451 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1451 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1451_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1451 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1451_ok : checkLimbsB 32 4294967296 1009 1601 1451 0 (spComb 0 case6MRow_1451 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_41 : List (List ℕ) := [
  case6MRow_1414, case6MRow_1415, case6MRow_1416, case6MRow_1417, case6MRow_1418, case6MRow_1419, case6MRow_1420, case6MRow_1421,
  case6MRow_1422, case6MRow_1423, case6MRow_1424, case6MRow_1425, case6MRow_1426, case6MRow_1427, case6MRow_1428, case6MRow_1429,
  case6MRow_1430, case6MRow_1431, case6MRow_1432, case6MRow_1433, case6MRow_1434, case6MRow_1435, case6MRow_1436, case6MRow_1437,
  case6MRow_1438, case6MRow_1439, case6MRow_1440, case6MRow_1441, case6MRow_1442, case6MRow_1443, case6MRow_1444, case6MRow_1445,
  case6MRow_1446, case6MRow_1447, case6MRow_1448, case6MRow_1449, case6MRow_1450, case6MRow_1451
]
theorem case6MRows_41_len : case6MRows_41.length = 38 := by simp only [case6MRows_41, List.length_cons, List.length_nil]

theorem case6NBound_c41 (i : ℕ) (h1 : 1414 ≤ i) (h2 : i < 1452) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1433
    (Packed53.rangeSplit 1423
      (Packed53.rangeSplit 1418
        (Packed53.rangeSplit 1416
          (Packed53.rangeSplit 1415
            (Packed53.rangeOne case6NBound_1414_ok)
            (Packed53.rangeOne case6NBound_1415_ok))
          (Packed53.rangeSplit 1417
            (Packed53.rangeOne case6NBound_1416_ok)
            (Packed53.rangeOne case6NBound_1417_ok)))
        (Packed53.rangeSplit 1420
          (Packed53.rangeSplit 1419
            (Packed53.rangeOne case6NBound_1418_ok)
            (Packed53.rangeOne case6NBound_1419_ok))
          (Packed53.rangeSplit 1421
            (Packed53.rangeOne case6NBound_1420_ok)
            (Packed53.rangeSplit 1422
              (Packed53.rangeOne case6NBound_1421_ok)
              (Packed53.rangeOne case6NBound_1422_ok)))))
      (Packed53.rangeSplit 1428
        (Packed53.rangeSplit 1425
          (Packed53.rangeSplit 1424
            (Packed53.rangeOne case6NBound_1423_ok)
            (Packed53.rangeOne case6NBound_1424_ok))
          (Packed53.rangeSplit 1426
            (Packed53.rangeOne case6NBound_1425_ok)
            (Packed53.rangeSplit 1427
              (Packed53.rangeOne case6NBound_1426_ok)
              (Packed53.rangeOne case6NBound_1427_ok))))
        (Packed53.rangeSplit 1430
          (Packed53.rangeSplit 1429
            (Packed53.rangeOne case6NBound_1428_ok)
            (Packed53.rangeOne case6NBound_1429_ok))
          (Packed53.rangeSplit 1431
            (Packed53.rangeOne case6NBound_1430_ok)
            (Packed53.rangeSplit 1432
              (Packed53.rangeOne case6NBound_1431_ok)
              (Packed53.rangeOne case6NBound_1432_ok))))))
    (Packed53.rangeSplit 1442
      (Packed53.rangeSplit 1437
        (Packed53.rangeSplit 1435
          (Packed53.rangeSplit 1434
            (Packed53.rangeOne case6NBound_1433_ok)
            (Packed53.rangeOne case6NBound_1434_ok))
          (Packed53.rangeSplit 1436
            (Packed53.rangeOne case6NBound_1435_ok)
            (Packed53.rangeOne case6NBound_1436_ok)))
        (Packed53.rangeSplit 1439
          (Packed53.rangeSplit 1438
            (Packed53.rangeOne case6NBound_1437_ok)
            (Packed53.rangeOne case6NBound_1438_ok))
          (Packed53.rangeSplit 1440
            (Packed53.rangeOne case6NBound_1439_ok)
            (Packed53.rangeSplit 1441
              (Packed53.rangeOne case6NBound_1440_ok)
              (Packed53.rangeOne case6NBound_1441_ok)))))
      (Packed53.rangeSplit 1447
        (Packed53.rangeSplit 1444
          (Packed53.rangeSplit 1443
            (Packed53.rangeOne case6NBound_1442_ok)
            (Packed53.rangeOne case6NBound_1443_ok))
          (Packed53.rangeSplit 1445
            (Packed53.rangeOne case6NBound_1444_ok)
            (Packed53.rangeSplit 1446
              (Packed53.rangeOne case6NBound_1445_ok)
              (Packed53.rangeOne case6NBound_1446_ok))))
        (Packed53.rangeSplit 1449
          (Packed53.rangeSplit 1448
            (Packed53.rangeOne case6NBound_1447_ok)
            (Packed53.rangeOne case6NBound_1448_ok))
          (Packed53.rangeSplit 1450
            (Packed53.rangeOne case6NBound_1449_ok)
            (Packed53.rangeSplit 1451
              (Packed53.rangeOne case6NBound_1450_ok)
              (Packed53.rangeOne case6NBound_1451_ok)))))))

theorem case6MRow_bind_c41 (i : ℕ) (h1 : 1414 ≤ i) (h2 : i < 1452) :
    case6MRows_41.getD (i - 1414) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1433
    (Packed53.rangeSplit 1423
      (Packed53.rangeSplit 1418
        (Packed53.rangeSplit 1416
          (Packed53.rangeSplit 1415
            (Packed53.rangeOne case6MRow_1414_bind)
            (Packed53.rangeOne case6MRow_1415_bind))
          (Packed53.rangeSplit 1417
            (Packed53.rangeOne case6MRow_1416_bind)
            (Packed53.rangeOne case6MRow_1417_bind)))
        (Packed53.rangeSplit 1420
          (Packed53.rangeSplit 1419
            (Packed53.rangeOne case6MRow_1418_bind)
            (Packed53.rangeOne case6MRow_1419_bind))
          (Packed53.rangeSplit 1421
            (Packed53.rangeOne case6MRow_1420_bind)
            (Packed53.rangeSplit 1422
              (Packed53.rangeOne case6MRow_1421_bind)
              (Packed53.rangeOne case6MRow_1422_bind)))))
      (Packed53.rangeSplit 1428
        (Packed53.rangeSplit 1425
          (Packed53.rangeSplit 1424
            (Packed53.rangeOne case6MRow_1423_bind)
            (Packed53.rangeOne case6MRow_1424_bind))
          (Packed53.rangeSplit 1426
            (Packed53.rangeOne case6MRow_1425_bind)
            (Packed53.rangeSplit 1427
              (Packed53.rangeOne case6MRow_1426_bind)
              (Packed53.rangeOne case6MRow_1427_bind))))
        (Packed53.rangeSplit 1430
          (Packed53.rangeSplit 1429
            (Packed53.rangeOne case6MRow_1428_bind)
            (Packed53.rangeOne case6MRow_1429_bind))
          (Packed53.rangeSplit 1431
            (Packed53.rangeOne case6MRow_1430_bind)
            (Packed53.rangeSplit 1432
              (Packed53.rangeOne case6MRow_1431_bind)
              (Packed53.rangeOne case6MRow_1432_bind))))))
    (Packed53.rangeSplit 1442
      (Packed53.rangeSplit 1437
        (Packed53.rangeSplit 1435
          (Packed53.rangeSplit 1434
            (Packed53.rangeOne case6MRow_1433_bind)
            (Packed53.rangeOne case6MRow_1434_bind))
          (Packed53.rangeSplit 1436
            (Packed53.rangeOne case6MRow_1435_bind)
            (Packed53.rangeOne case6MRow_1436_bind)))
        (Packed53.rangeSplit 1439
          (Packed53.rangeSplit 1438
            (Packed53.rangeOne case6MRow_1437_bind)
            (Packed53.rangeOne case6MRow_1438_bind))
          (Packed53.rangeSplit 1440
            (Packed53.rangeOne case6MRow_1439_bind)
            (Packed53.rangeSplit 1441
              (Packed53.rangeOne case6MRow_1440_bind)
              (Packed53.rangeOne case6MRow_1441_bind)))))
      (Packed53.rangeSplit 1447
        (Packed53.rangeSplit 1444
          (Packed53.rangeSplit 1443
            (Packed53.rangeOne case6MRow_1442_bind)
            (Packed53.rangeOne case6MRow_1443_bind))
          (Packed53.rangeSplit 1445
            (Packed53.rangeOne case6MRow_1444_bind)
            (Packed53.rangeSplit 1446
              (Packed53.rangeOne case6MRow_1445_bind)
              (Packed53.rangeOne case6MRow_1446_bind))))
        (Packed53.rangeSplit 1449
          (Packed53.rangeSplit 1448
            (Packed53.rangeOne case6MRow_1447_bind)
            (Packed53.rangeOne case6MRow_1448_bind))
          (Packed53.rangeSplit 1450
            (Packed53.rangeOne case6MRow_1449_bind)
            (Packed53.rangeSplit 1451
              (Packed53.rangeOne case6MRow_1450_bind)
              (Packed53.rangeOne case6MRow_1451_bind)))))))

theorem case6Row_ok_c41 (i : ℕ) (h1 : 1414 ≤ i) (h2 : i < 1452) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_41.getD (i - 1414) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1433
    (Packed53.rangeSplit 1423
      (Packed53.rangeSplit 1418
        (Packed53.rangeSplit 1416
          (Packed53.rangeSplit 1415
            (Packed53.rangeOne case6Row_1414_ok)
            (Packed53.rangeOne case6Row_1415_ok))
          (Packed53.rangeSplit 1417
            (Packed53.rangeOne case6Row_1416_ok)
            (Packed53.rangeOne case6Row_1417_ok)))
        (Packed53.rangeSplit 1420
          (Packed53.rangeSplit 1419
            (Packed53.rangeOne case6Row_1418_ok)
            (Packed53.rangeOne case6Row_1419_ok))
          (Packed53.rangeSplit 1421
            (Packed53.rangeOne case6Row_1420_ok)
            (Packed53.rangeSplit 1422
              (Packed53.rangeOne case6Row_1421_ok)
              (Packed53.rangeOne case6Row_1422_ok)))))
      (Packed53.rangeSplit 1428
        (Packed53.rangeSplit 1425
          (Packed53.rangeSplit 1424
            (Packed53.rangeOne case6Row_1423_ok)
            (Packed53.rangeOne case6Row_1424_ok))
          (Packed53.rangeSplit 1426
            (Packed53.rangeOne case6Row_1425_ok)
            (Packed53.rangeSplit 1427
              (Packed53.rangeOne case6Row_1426_ok)
              (Packed53.rangeOne case6Row_1427_ok))))
        (Packed53.rangeSplit 1430
          (Packed53.rangeSplit 1429
            (Packed53.rangeOne case6Row_1428_ok)
            (Packed53.rangeOne case6Row_1429_ok))
          (Packed53.rangeSplit 1431
            (Packed53.rangeOne case6Row_1430_ok)
            (Packed53.rangeSplit 1432
              (Packed53.rangeOne case6Row_1431_ok)
              (Packed53.rangeOne case6Row_1432_ok))))))
    (Packed53.rangeSplit 1442
      (Packed53.rangeSplit 1437
        (Packed53.rangeSplit 1435
          (Packed53.rangeSplit 1434
            (Packed53.rangeOne case6Row_1433_ok)
            (Packed53.rangeOne case6Row_1434_ok))
          (Packed53.rangeSplit 1436
            (Packed53.rangeOne case6Row_1435_ok)
            (Packed53.rangeOne case6Row_1436_ok)))
        (Packed53.rangeSplit 1439
          (Packed53.rangeSplit 1438
            (Packed53.rangeOne case6Row_1437_ok)
            (Packed53.rangeOne case6Row_1438_ok))
          (Packed53.rangeSplit 1440
            (Packed53.rangeOne case6Row_1439_ok)
            (Packed53.rangeSplit 1441
              (Packed53.rangeOne case6Row_1440_ok)
              (Packed53.rangeOne case6Row_1441_ok)))))
      (Packed53.rangeSplit 1447
        (Packed53.rangeSplit 1444
          (Packed53.rangeSplit 1443
            (Packed53.rangeOne case6Row_1442_ok)
            (Packed53.rangeOne case6Row_1443_ok))
          (Packed53.rangeSplit 1445
            (Packed53.rangeOne case6Row_1444_ok)
            (Packed53.rangeSplit 1446
              (Packed53.rangeOne case6Row_1445_ok)
              (Packed53.rangeOne case6Row_1446_ok))))
        (Packed53.rangeSplit 1449
          (Packed53.rangeSplit 1448
            (Packed53.rangeOne case6Row_1447_ok)
            (Packed53.rangeOne case6Row_1448_ok))
          (Packed53.rangeSplit 1450
            (Packed53.rangeOne case6Row_1449_ok)
            (Packed53.rangeSplit 1451
              (Packed53.rangeOne case6Row_1450_ok)
              (Packed53.rangeOne case6Row_1451_ok)))))))

end Conjectures.Erdos.P931
