module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_1410 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1410_bind : case7MRow_1410 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1410_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1410 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1410_ok : checkLimbsB 32 4294967296 1009 1601 1410 0 (spComb 0 case7MRow_1410 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1411 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1411_bind : case7MRow_1411 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1411_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1411 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1411_ok : checkLimbsB 32 4294967296 1009 1601 1411 0 (spComb 0 case7MRow_1411 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1412 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1412_bind : case7MRow_1412 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1412_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1412 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1412_ok : checkLimbsB 32 4294967296 1009 1601 1412 0 (spComb 0 case7MRow_1412 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1413 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1413_bind : case7MRow_1413 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1413_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1413 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1413_ok : checkLimbsB 32 4294967296 1009 1601 1413 0 (spComb 0 case7MRow_1413 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1414 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1414_bind : case7MRow_1414 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1414_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1414 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1414_ok : checkLimbsB 32 4294967296 1009 1601 1414 0 (spComb 0 case7MRow_1414 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1415 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1415_bind : case7MRow_1415 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1415_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1415 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1415_ok : checkLimbsB 32 4294967296 1009 1601 1415 0 (spComb 0 case7MRow_1415 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1416 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1416_bind : case7MRow_1416 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1416_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1416 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1416_ok : checkLimbsB 32 4294967296 1009 1601 1416 0 (spComb 0 case7MRow_1416 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1417 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1417_bind : case7MRow_1417 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1417_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1417 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1417_ok : checkLimbsB 32 4294967296 1009 1601 1417 0 (spComb 0 case7MRow_1417 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1418 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1418_bind : case7MRow_1418 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1418_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1418 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1418_ok : checkLimbsB 32 4294967296 1009 1601 1418 0 (spComb 0 case7MRow_1418 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1419 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1419 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1419_bind : case7MRow_1419 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1419 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1419_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1419 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1419_ok : checkLimbsB 32 4294967296 1009 1601 1419 0 (spComb 0 case7MRow_1419 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1420 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1420 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1420_bind : case7MRow_1420 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1420 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1420_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1420 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1420_ok : checkLimbsB 32 4294967296 1009 1601 1420 0 (spComb 0 case7MRow_1420 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1421 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1421 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1421_bind : case7MRow_1421 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1421 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1421_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1421 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1421_ok : checkLimbsB 32 4294967296 1009 1601 1421 0 (spComb 0 case7MRow_1421 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1422 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1422 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1422_bind : case7MRow_1422 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1422 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1422_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1422 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1422_ok : checkLimbsB 32 4294967296 1009 1601 1422 0 (spComb 0 case7MRow_1422 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1423 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1423 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1423_bind : case7MRow_1423 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1423 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1423_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1423 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1423_ok : checkLimbsB 32 4294967296 1009 1601 1423 0 (spComb 0 case7MRow_1423 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1424 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1424 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1424_bind : case7MRow_1424 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1424 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1424_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1424 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1424_ok : checkLimbsB 32 4294967296 1009 1601 1424 0 (spComb 0 case7MRow_1424 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1425 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1425 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1425_bind : case7MRow_1425 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1425 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1425_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1425 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1425_ok : checkLimbsB 32 4294967296 1009 1601 1425 0 (spComb 0 case7MRow_1425 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1426 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1426 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1426_bind : case7MRow_1426 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1426 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1426_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1426 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1426_ok : checkLimbsB 32 4294967296 1009 1601 1426 0 (spComb 0 case7MRow_1426 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1427 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1427 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1427_bind : case7MRow_1427 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1427 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1427_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1427 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1427_ok : checkLimbsB 32 4294967296 1009 1601 1427 0 (spComb 0 case7MRow_1427 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1428 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1428 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1428_bind : case7MRow_1428 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1428 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1428_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1428 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1428_ok : checkLimbsB 32 4294967296 1009 1601 1428 0 (spComb 0 case7MRow_1428 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1429 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1429 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1429_bind : case7MRow_1429 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1429 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1429_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1429 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1429_ok : checkLimbsB 32 4294967296 1009 1601 1429 0 (spComb 0 case7MRow_1429 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1430 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1430 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1430_bind : case7MRow_1430 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1430 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1430_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1430 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1430_ok : checkLimbsB 32 4294967296 1009 1601 1430 0 (spComb 0 case7MRow_1430 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1431 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1431 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1431_bind : case7MRow_1431 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1431 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1431_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1431 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1431_ok : checkLimbsB 32 4294967296 1009 1601 1431 0 (spComb 0 case7MRow_1431 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1432 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1432 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1432_bind : case7MRow_1432 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1432 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1432_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1432 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1432_ok : checkLimbsB 32 4294967296 1009 1601 1432 0 (spComb 0 case7MRow_1432 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1433 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1433 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1433_bind : case7MRow_1433 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1433 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1433_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1433 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1433_ok : checkLimbsB 32 4294967296 1009 1601 1433 0 (spComb 0 case7MRow_1433 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1434 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1434 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1434_bind : case7MRow_1434 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1434 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1434_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1434 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1434_ok : checkLimbsB 32 4294967296 1009 1601 1434 0 (spComb 0 case7MRow_1434 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1435 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1435 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1435_bind : case7MRow_1435 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1435 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1435_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1435 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1435_ok : checkLimbsB 32 4294967296 1009 1601 1435 0 (spComb 0 case7MRow_1435 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1436 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1436 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1436_bind : case7MRow_1436 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1436 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1436_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1436 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1436_ok : checkLimbsB 32 4294967296 1009 1601 1436 0 (spComb 0 case7MRow_1436 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1437 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1437 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1437_bind : case7MRow_1437 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1437 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1437_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1437 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1437_ok : checkLimbsB 32 4294967296 1009 1601 1437 0 (spComb 0 case7MRow_1437 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1438 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1438 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1438_bind : case7MRow_1438 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1438 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1438_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1438 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1438_ok : checkLimbsB 32 4294967296 1009 1601 1438 0 (spComb 0 case7MRow_1438 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1439 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1439 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1439_bind : case7MRow_1439 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1439 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1439_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1439 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1439_ok : checkLimbsB 32 4294967296 1009 1601 1439 0 (spComb 0 case7MRow_1439 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1440 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1440 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1440_bind : case7MRow_1440 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1440 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1440_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1440 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1440_ok : checkLimbsB 32 4294967296 1009 1601 1440 0 (spComb 0 case7MRow_1440 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1441 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1441 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1441_bind : case7MRow_1441 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1441 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1441_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1441 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1441_ok : checkLimbsB 32 4294967296 1009 1601 1441 0 (spComb 0 case7MRow_1441 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1442 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1442 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1442_bind : case7MRow_1442 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1442 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1442_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1442 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1442_ok : checkLimbsB 32 4294967296 1009 1601 1442 0 (spComb 0 case7MRow_1442 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1443 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1443 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1443_bind : case7MRow_1443 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1443 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1443_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1443 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1443_ok : checkLimbsB 32 4294967296 1009 1601 1443 0 (spComb 0 case7MRow_1443 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1444 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1444 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1444_bind : case7MRow_1444 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1444 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1444_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1444 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1444_ok : checkLimbsB 32 4294967296 1009 1601 1444 0 (spComb 0 case7MRow_1444 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1445 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1445 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1445_bind : case7MRow_1445 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1445 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1445_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1445 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1445_ok : checkLimbsB 32 4294967296 1009 1601 1445 0 (spComb 0 case7MRow_1445 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1446 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1446 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1446_bind : case7MRow_1446 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1446 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1446_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1446 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1446_ok : checkLimbsB 32 4294967296 1009 1601 1446 0 (spComb 0 case7MRow_1446 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_41 : List (List ℕ) := [
  case7MRow_1410, case7MRow_1411, case7MRow_1412, case7MRow_1413, case7MRow_1414, case7MRow_1415, case7MRow_1416, case7MRow_1417,
  case7MRow_1418, case7MRow_1419, case7MRow_1420, case7MRow_1421, case7MRow_1422, case7MRow_1423, case7MRow_1424, case7MRow_1425,
  case7MRow_1426, case7MRow_1427, case7MRow_1428, case7MRow_1429, case7MRow_1430, case7MRow_1431, case7MRow_1432, case7MRow_1433,
  case7MRow_1434, case7MRow_1435, case7MRow_1436, case7MRow_1437, case7MRow_1438, case7MRow_1439, case7MRow_1440, case7MRow_1441,
  case7MRow_1442, case7MRow_1443, case7MRow_1444, case7MRow_1445, case7MRow_1446
]
theorem case7MRows_41_len : case7MRows_41.length = 37 := by simp only [case7MRows_41, List.length_cons, List.length_nil]

theorem case7NBound_c41 (i : ℕ) (h1 : 1410 ≤ i) (h2 : i < 1447) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1428
    (Packed53.rangeSplit 1419
      (Packed53.rangeSplit 1414
        (Packed53.rangeSplit 1412
          (Packed53.rangeSplit 1411
            (Packed53.rangeOne case7NBound_1410_ok)
            (Packed53.rangeOne case7NBound_1411_ok))
          (Packed53.rangeSplit 1413
            (Packed53.rangeOne case7NBound_1412_ok)
            (Packed53.rangeOne case7NBound_1413_ok)))
        (Packed53.rangeSplit 1416
          (Packed53.rangeSplit 1415
            (Packed53.rangeOne case7NBound_1414_ok)
            (Packed53.rangeOne case7NBound_1415_ok))
          (Packed53.rangeSplit 1417
            (Packed53.rangeOne case7NBound_1416_ok)
            (Packed53.rangeSplit 1418
              (Packed53.rangeOne case7NBound_1417_ok)
              (Packed53.rangeOne case7NBound_1418_ok)))))
      (Packed53.rangeSplit 1423
        (Packed53.rangeSplit 1421
          (Packed53.rangeSplit 1420
            (Packed53.rangeOne case7NBound_1419_ok)
            (Packed53.rangeOne case7NBound_1420_ok))
          (Packed53.rangeSplit 1422
            (Packed53.rangeOne case7NBound_1421_ok)
            (Packed53.rangeOne case7NBound_1422_ok)))
        (Packed53.rangeSplit 1425
          (Packed53.rangeSplit 1424
            (Packed53.rangeOne case7NBound_1423_ok)
            (Packed53.rangeOne case7NBound_1424_ok))
          (Packed53.rangeSplit 1426
            (Packed53.rangeOne case7NBound_1425_ok)
            (Packed53.rangeSplit 1427
              (Packed53.rangeOne case7NBound_1426_ok)
              (Packed53.rangeOne case7NBound_1427_ok))))))
    (Packed53.rangeSplit 1437
      (Packed53.rangeSplit 1432
        (Packed53.rangeSplit 1430
          (Packed53.rangeSplit 1429
            (Packed53.rangeOne case7NBound_1428_ok)
            (Packed53.rangeOne case7NBound_1429_ok))
          (Packed53.rangeSplit 1431
            (Packed53.rangeOne case7NBound_1430_ok)
            (Packed53.rangeOne case7NBound_1431_ok)))
        (Packed53.rangeSplit 1434
          (Packed53.rangeSplit 1433
            (Packed53.rangeOne case7NBound_1432_ok)
            (Packed53.rangeOne case7NBound_1433_ok))
          (Packed53.rangeSplit 1435
            (Packed53.rangeOne case7NBound_1434_ok)
            (Packed53.rangeSplit 1436
              (Packed53.rangeOne case7NBound_1435_ok)
              (Packed53.rangeOne case7NBound_1436_ok)))))
      (Packed53.rangeSplit 1442
        (Packed53.rangeSplit 1439
          (Packed53.rangeSplit 1438
            (Packed53.rangeOne case7NBound_1437_ok)
            (Packed53.rangeOne case7NBound_1438_ok))
          (Packed53.rangeSplit 1440
            (Packed53.rangeOne case7NBound_1439_ok)
            (Packed53.rangeSplit 1441
              (Packed53.rangeOne case7NBound_1440_ok)
              (Packed53.rangeOne case7NBound_1441_ok))))
        (Packed53.rangeSplit 1444
          (Packed53.rangeSplit 1443
            (Packed53.rangeOne case7NBound_1442_ok)
            (Packed53.rangeOne case7NBound_1443_ok))
          (Packed53.rangeSplit 1445
            (Packed53.rangeOne case7NBound_1444_ok)
            (Packed53.rangeSplit 1446
              (Packed53.rangeOne case7NBound_1445_ok)
              (Packed53.rangeOne case7NBound_1446_ok)))))))

theorem case7MRow_bind_c41 (i : ℕ) (h1 : 1410 ≤ i) (h2 : i < 1447) :
    case7MRows_41.getD (i - 1410) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1428
    (Packed53.rangeSplit 1419
      (Packed53.rangeSplit 1414
        (Packed53.rangeSplit 1412
          (Packed53.rangeSplit 1411
            (Packed53.rangeOne case7MRow_1410_bind)
            (Packed53.rangeOne case7MRow_1411_bind))
          (Packed53.rangeSplit 1413
            (Packed53.rangeOne case7MRow_1412_bind)
            (Packed53.rangeOne case7MRow_1413_bind)))
        (Packed53.rangeSplit 1416
          (Packed53.rangeSplit 1415
            (Packed53.rangeOne case7MRow_1414_bind)
            (Packed53.rangeOne case7MRow_1415_bind))
          (Packed53.rangeSplit 1417
            (Packed53.rangeOne case7MRow_1416_bind)
            (Packed53.rangeSplit 1418
              (Packed53.rangeOne case7MRow_1417_bind)
              (Packed53.rangeOne case7MRow_1418_bind)))))
      (Packed53.rangeSplit 1423
        (Packed53.rangeSplit 1421
          (Packed53.rangeSplit 1420
            (Packed53.rangeOne case7MRow_1419_bind)
            (Packed53.rangeOne case7MRow_1420_bind))
          (Packed53.rangeSplit 1422
            (Packed53.rangeOne case7MRow_1421_bind)
            (Packed53.rangeOne case7MRow_1422_bind)))
        (Packed53.rangeSplit 1425
          (Packed53.rangeSplit 1424
            (Packed53.rangeOne case7MRow_1423_bind)
            (Packed53.rangeOne case7MRow_1424_bind))
          (Packed53.rangeSplit 1426
            (Packed53.rangeOne case7MRow_1425_bind)
            (Packed53.rangeSplit 1427
              (Packed53.rangeOne case7MRow_1426_bind)
              (Packed53.rangeOne case7MRow_1427_bind))))))
    (Packed53.rangeSplit 1437
      (Packed53.rangeSplit 1432
        (Packed53.rangeSplit 1430
          (Packed53.rangeSplit 1429
            (Packed53.rangeOne case7MRow_1428_bind)
            (Packed53.rangeOne case7MRow_1429_bind))
          (Packed53.rangeSplit 1431
            (Packed53.rangeOne case7MRow_1430_bind)
            (Packed53.rangeOne case7MRow_1431_bind)))
        (Packed53.rangeSplit 1434
          (Packed53.rangeSplit 1433
            (Packed53.rangeOne case7MRow_1432_bind)
            (Packed53.rangeOne case7MRow_1433_bind))
          (Packed53.rangeSplit 1435
            (Packed53.rangeOne case7MRow_1434_bind)
            (Packed53.rangeSplit 1436
              (Packed53.rangeOne case7MRow_1435_bind)
              (Packed53.rangeOne case7MRow_1436_bind)))))
      (Packed53.rangeSplit 1442
        (Packed53.rangeSplit 1439
          (Packed53.rangeSplit 1438
            (Packed53.rangeOne case7MRow_1437_bind)
            (Packed53.rangeOne case7MRow_1438_bind))
          (Packed53.rangeSplit 1440
            (Packed53.rangeOne case7MRow_1439_bind)
            (Packed53.rangeSplit 1441
              (Packed53.rangeOne case7MRow_1440_bind)
              (Packed53.rangeOne case7MRow_1441_bind))))
        (Packed53.rangeSplit 1444
          (Packed53.rangeSplit 1443
            (Packed53.rangeOne case7MRow_1442_bind)
            (Packed53.rangeOne case7MRow_1443_bind))
          (Packed53.rangeSplit 1445
            (Packed53.rangeOne case7MRow_1444_bind)
            (Packed53.rangeSplit 1446
              (Packed53.rangeOne case7MRow_1445_bind)
              (Packed53.rangeOne case7MRow_1446_bind)))))))

theorem case7Row_ok_c41 (i : ℕ) (h1 : 1410 ≤ i) (h2 : i < 1447) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_41.getD (i - 1410) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1428
    (Packed53.rangeSplit 1419
      (Packed53.rangeSplit 1414
        (Packed53.rangeSplit 1412
          (Packed53.rangeSplit 1411
            (Packed53.rangeOne case7Row_1410_ok)
            (Packed53.rangeOne case7Row_1411_ok))
          (Packed53.rangeSplit 1413
            (Packed53.rangeOne case7Row_1412_ok)
            (Packed53.rangeOne case7Row_1413_ok)))
        (Packed53.rangeSplit 1416
          (Packed53.rangeSplit 1415
            (Packed53.rangeOne case7Row_1414_ok)
            (Packed53.rangeOne case7Row_1415_ok))
          (Packed53.rangeSplit 1417
            (Packed53.rangeOne case7Row_1416_ok)
            (Packed53.rangeSplit 1418
              (Packed53.rangeOne case7Row_1417_ok)
              (Packed53.rangeOne case7Row_1418_ok)))))
      (Packed53.rangeSplit 1423
        (Packed53.rangeSplit 1421
          (Packed53.rangeSplit 1420
            (Packed53.rangeOne case7Row_1419_ok)
            (Packed53.rangeOne case7Row_1420_ok))
          (Packed53.rangeSplit 1422
            (Packed53.rangeOne case7Row_1421_ok)
            (Packed53.rangeOne case7Row_1422_ok)))
        (Packed53.rangeSplit 1425
          (Packed53.rangeSplit 1424
            (Packed53.rangeOne case7Row_1423_ok)
            (Packed53.rangeOne case7Row_1424_ok))
          (Packed53.rangeSplit 1426
            (Packed53.rangeOne case7Row_1425_ok)
            (Packed53.rangeSplit 1427
              (Packed53.rangeOne case7Row_1426_ok)
              (Packed53.rangeOne case7Row_1427_ok))))))
    (Packed53.rangeSplit 1437
      (Packed53.rangeSplit 1432
        (Packed53.rangeSplit 1430
          (Packed53.rangeSplit 1429
            (Packed53.rangeOne case7Row_1428_ok)
            (Packed53.rangeOne case7Row_1429_ok))
          (Packed53.rangeSplit 1431
            (Packed53.rangeOne case7Row_1430_ok)
            (Packed53.rangeOne case7Row_1431_ok)))
        (Packed53.rangeSplit 1434
          (Packed53.rangeSplit 1433
            (Packed53.rangeOne case7Row_1432_ok)
            (Packed53.rangeOne case7Row_1433_ok))
          (Packed53.rangeSplit 1435
            (Packed53.rangeOne case7Row_1434_ok)
            (Packed53.rangeSplit 1436
              (Packed53.rangeOne case7Row_1435_ok)
              (Packed53.rangeOne case7Row_1436_ok)))))
      (Packed53.rangeSplit 1442
        (Packed53.rangeSplit 1439
          (Packed53.rangeSplit 1438
            (Packed53.rangeOne case7Row_1437_ok)
            (Packed53.rangeOne case7Row_1438_ok))
          (Packed53.rangeSplit 1440
            (Packed53.rangeOne case7Row_1439_ok)
            (Packed53.rangeSplit 1441
              (Packed53.rangeOne case7Row_1440_ok)
              (Packed53.rangeOne case7Row_1441_ok))))
        (Packed53.rangeSplit 1444
          (Packed53.rangeSplit 1443
            (Packed53.rangeOne case7Row_1442_ok)
            (Packed53.rangeOne case7Row_1443_ok))
          (Packed53.rangeSplit 1445
            (Packed53.rangeOne case7Row_1444_ok)
            (Packed53.rangeSplit 1446
              (Packed53.rangeOne case7Row_1445_ok)
              (Packed53.rangeOne case7Row_1446_ok)))))))

end Conjectures.Erdos.P931
