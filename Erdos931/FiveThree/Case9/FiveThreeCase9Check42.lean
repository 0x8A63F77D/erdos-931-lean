module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1417 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1417_bind : case9MRow_1417 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1417_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1417 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1417_ok : checkLimbsB 32 4294967296 1009 1919 1417 0 (spComb 0 case9MRow_1417 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1418 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1418_bind : case9MRow_1418 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1418_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1418 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1418_ok : checkLimbsB 32 4294967296 1009 1919 1418 0 (spComb 0 case9MRow_1418 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1419 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1419 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1419_bind : case9MRow_1419 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1419 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1419_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1419 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1419_ok : checkLimbsB 32 4294967296 1009 1919 1419 0 (spComb 0 case9MRow_1419 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1420 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1420 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1420_bind : case9MRow_1420 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1420 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1420_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1420 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1420_ok : checkLimbsB 32 4294967296 1009 1919 1420 0 (spComb 0 case9MRow_1420 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1421 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1421 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1421_bind : case9MRow_1421 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1421 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1421_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1421 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1421_ok : checkLimbsB 32 4294967296 1009 1919 1421 0 (spComb 0 case9MRow_1421 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1422 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1422 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1422_bind : case9MRow_1422 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1422 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1422_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1422 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1422_ok : checkLimbsB 32 4294967296 1009 1919 1422 0 (spComb 0 case9MRow_1422 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1423 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1423 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1423_bind : case9MRow_1423 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1423 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1423_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1423 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1423_ok : checkLimbsB 32 4294967296 1009 1919 1423 0 (spComb 0 case9MRow_1423 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1424 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1424 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1424_bind : case9MRow_1424 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1424 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1424_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1424 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1424_ok : checkLimbsB 32 4294967296 1009 1919 1424 0 (spComb 0 case9MRow_1424 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1425 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1425 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1425_bind : case9MRow_1425 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1425 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1425_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1425 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1425_ok : checkLimbsB 32 4294967296 1009 1919 1425 0 (spComb 0 case9MRow_1425 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1426 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1426 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1426_bind : case9MRow_1426 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1426 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1426_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1426 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1426_ok : checkLimbsB 32 4294967296 1009 1919 1426 0 (spComb 0 case9MRow_1426 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1427 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1427 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1427_bind : case9MRow_1427 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1427 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1427_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1427 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1427_ok : checkLimbsB 32 4294967296 1009 1919 1427 0 (spComb 0 case9MRow_1427 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1428 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1428 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1428_bind : case9MRow_1428 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1428 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1428_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1428 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1428_ok : checkLimbsB 32 4294967296 1009 1919 1428 0 (spComb 0 case9MRow_1428 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1429 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1429 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1429_bind : case9MRow_1429 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1429 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1429_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1429 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1429_ok : checkLimbsB 32 4294967296 1009 1919 1429 0 (spComb 0 case9MRow_1429 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1430 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1430 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1430_bind : case9MRow_1430 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1430 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1430_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1430 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1430_ok : checkLimbsB 32 4294967296 1009 1919 1430 0 (spComb 0 case9MRow_1430 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1431 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1431 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1431_bind : case9MRow_1431 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1431 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1431_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1431 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1431_ok : checkLimbsB 32 4294967296 1009 1919 1431 0 (spComb 0 case9MRow_1431 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1432 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1432 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1432_bind : case9MRow_1432 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1432 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1432_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1432 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1432_ok : checkLimbsB 32 4294967296 1009 1919 1432 0 (spComb 0 case9MRow_1432 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1433 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1433 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1433_bind : case9MRow_1433 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1433 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1433_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1433 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1433_ok : checkLimbsB 32 4294967296 1009 1919 1433 0 (spComb 0 case9MRow_1433 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1434 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1434 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1434_bind : case9MRow_1434 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1434 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1434_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1434 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1434_ok : checkLimbsB 32 4294967296 1009 1919 1434 0 (spComb 0 case9MRow_1434 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1435 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1435 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1435_bind : case9MRow_1435 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1435 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1435_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1435 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1435_ok : checkLimbsB 32 4294967296 1009 1919 1435 0 (spComb 0 case9MRow_1435 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
