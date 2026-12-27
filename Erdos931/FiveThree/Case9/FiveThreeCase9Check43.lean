module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1436 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1436 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1436_bind : case9MRow_1436 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1436 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1436_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1436 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1436_ok : checkLimbsB 32 4294967296 1009 1919 1436 0 (spComb 0 case9MRow_1436 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1437 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1437 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1437_bind : case9MRow_1437 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1437 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1437_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1437 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1437_ok : checkLimbsB 32 4294967296 1009 1919 1437 0 (spComb 0 case9MRow_1437 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1438 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1438 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1438_bind : case9MRow_1438 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1438 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1438_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1438 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1438_ok : checkLimbsB 32 4294967296 1009 1919 1438 0 (spComb 0 case9MRow_1438 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1439 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1439 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1439_bind : case9MRow_1439 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1439 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1439_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1439 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1439_ok : checkLimbsB 32 4294967296 1009 1919 1439 0 (spComb 0 case9MRow_1439 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1440 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1440 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1440_bind : case9MRow_1440 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1440 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1440_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1440 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1440_ok : checkLimbsB 32 4294967296 1009 1919 1440 0 (spComb 0 case9MRow_1440 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1441 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1441 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1441_bind : case9MRow_1441 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1441 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1441_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1441 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1441_ok : checkLimbsB 32 4294967296 1009 1919 1441 0 (spComb 0 case9MRow_1441 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1442 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1442 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1442_bind : case9MRow_1442 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1442 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1442_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1442 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1442_ok : checkLimbsB 32 4294967296 1009 1919 1442 0 (spComb 0 case9MRow_1442 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1443 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1443 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1443_bind : case9MRow_1443 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1443 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1443_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1443 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1443_ok : checkLimbsB 32 4294967296 1009 1919 1443 0 (spComb 0 case9MRow_1443 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1444 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1444 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1444_bind : case9MRow_1444 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1444 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1444_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1444 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1444_ok : checkLimbsB 32 4294967296 1009 1919 1444 0 (spComb 0 case9MRow_1444 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1445 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1445 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1445_bind : case9MRow_1445 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1445 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1445_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1445 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1445_ok : checkLimbsB 32 4294967296 1009 1919 1445 0 (spComb 0 case9MRow_1445 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1446 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1446 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1446_bind : case9MRow_1446 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1446 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1446_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1446 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1446_ok : checkLimbsB 32 4294967296 1009 1919 1446 0 (spComb 0 case9MRow_1446 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1447 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1447 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1447_bind : case9MRow_1447 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1447 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1447_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1447 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1447_ok : checkLimbsB 32 4294967296 1009 1919 1447 0 (spComb 0 case9MRow_1447 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1448 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1448 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1448_bind : case9MRow_1448 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1448 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1448_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1448 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1448_ok : checkLimbsB 32 4294967296 1009 1919 1448 0 (spComb 0 case9MRow_1448 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1449 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1449 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1449_bind : case9MRow_1449 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1449 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1449_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1449 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1449_ok : checkLimbsB 32 4294967296 1009 1919 1449 0 (spComb 0 case9MRow_1449 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1450 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1450 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1450_bind : case9MRow_1450 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1450 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1450_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1450 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1450_ok : checkLimbsB 32 4294967296 1009 1919 1450 0 (spComb 0 case9MRow_1450 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1451 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1451 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1451_bind : case9MRow_1451 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1451 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1451_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1451 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1451_ok : checkLimbsB 32 4294967296 1009 1919 1451 0 (spComb 0 case9MRow_1451 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1452 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1452 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1452_bind : case9MRow_1452 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1452 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1452_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1452 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1452_ok : checkLimbsB 32 4294967296 1009 1919 1452 0 (spComb 0 case9MRow_1452 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1453 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1453 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1453_bind : case9MRow_1453 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1453 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1453_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1453 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1453_ok : checkLimbsB 32 4294967296 1009 1919 1453 0 (spComb 0 case9MRow_1453 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1454 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1454 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1454_bind : case9MRow_1454 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1454 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1454_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1454 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1454_ok : checkLimbsB 32 4294967296 1009 1919 1454 0 (spComb 0 case9MRow_1454 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1455 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1455 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1455_bind : case9MRow_1455 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1455 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1455_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1455 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1455_ok : checkLimbsB 32 4294967296 1009 1919 1455 0 (spComb 0 case9MRow_1455 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1456 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1456 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1456_bind : case9MRow_1456 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1456 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1456_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1456 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1456_ok : checkLimbsB 32 4294967296 1009 1919 1456 0 (spComb 0 case9MRow_1456 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1457 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1457 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1457_bind : case9MRow_1457 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1457 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1457_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1457 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1457_ok : checkLimbsB 32 4294967296 1009 1919 1457 0 (spComb 0 case9MRow_1457 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1458 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1458 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1458_bind : case9MRow_1458 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1458 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1458_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1458 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1458_ok : checkLimbsB 32 4294967296 1009 1919 1458 0 (spComb 0 case9MRow_1458 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1459 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1459 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1459_bind : case9MRow_1459 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1459 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1459_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1459 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1459_ok : checkLimbsB 32 4294967296 1009 1919 1459 0 (spComb 0 case9MRow_1459 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1460 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1460 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1460_bind : case9MRow_1460 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1460 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1460_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1460 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1460_ok : checkLimbsB 32 4294967296 1009 1919 1460 0 (spComb 0 case9MRow_1460 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1461 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1461 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1461_bind : case9MRow_1461 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1461 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1461_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1461 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1461_ok : checkLimbsB 32 4294967296 1009 1919 1461 0 (spComb 0 case9MRow_1461 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1462 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1462 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1462_bind : case9MRow_1462 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1462 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1462_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1462 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1462_ok : checkLimbsB 32 4294967296 1009 1919 1462 0 (spComb 0 case9MRow_1462 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1463 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1463 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1463_bind : case9MRow_1463 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1463 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1463_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1463 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1463_ok : checkLimbsB 32 4294967296 1009 1919 1463 0 (spComb 0 case9MRow_1463 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1464 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1464_bind : case9MRow_1464 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1464_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1464 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1464_ok : checkLimbsB 32 4294967296 1009 1919 1464 0 (spComb 0 case9MRow_1464 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1465 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1465_bind : case9MRow_1465 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1465_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1465 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1465_ok : checkLimbsB 32 4294967296 1009 1919 1465 0 (spComb 0 case9MRow_1465 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1466 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1466_bind : case9MRow_1466 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1466_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1466 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1466_ok : checkLimbsB 32 4294967296 1009 1919 1466 0 (spComb 0 case9MRow_1466 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1467 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1467_bind : case9MRow_1467 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1467_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1467 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1467_ok : checkLimbsB 32 4294967296 1009 1919 1467 0 (spComb 0 case9MRow_1467 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1468 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1468_bind : case9MRow_1468 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1468_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1468 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1468_ok : checkLimbsB 32 4294967296 1009 1919 1468 0 (spComb 0 case9MRow_1468 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1469 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1469_bind : case9MRow_1469 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1469_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1469 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1469_ok : checkLimbsB 32 4294967296 1009 1919 1469 0 (spComb 0 case9MRow_1469 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1470 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1470_bind : case9MRow_1470 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1470_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1470 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1470_ok : checkLimbsB 32 4294967296 1009 1919 1470 0 (spComb 0 case9MRow_1470 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1471 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1471_bind : case9MRow_1471 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1471_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1471 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1471_ok : checkLimbsB 32 4294967296 1009 1919 1471 0 (spComb 0 case9MRow_1471 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1472 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1472_bind : case9MRow_1472 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1472_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1472 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1472_ok : checkLimbsB 32 4294967296 1009 1919 1472 0 (spComb 0 case9MRow_1472 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1473 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1473_bind : case9MRow_1473 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1473_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1473 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1473_ok : checkLimbsB 32 4294967296 1009 1919 1473 0 (spComb 0 case9MRow_1473 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1474 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1474_bind : case9MRow_1474 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1474_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1474 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1474_ok : checkLimbsB 32 4294967296 1009 1919 1474 0 (spComb 0 case9MRow_1474 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1475 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1475_bind : case9MRow_1475 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1475_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1475 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1475_ok : checkLimbsB 32 4294967296 1009 1919 1475 0 (spComb 0 case9MRow_1475 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1476 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1476_bind : case9MRow_1476 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1476_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1476 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1476_ok : checkLimbsB 32 4294967296 1009 1919 1476 0 (spComb 0 case9MRow_1476 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1477 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1477_bind : case9MRow_1477 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1477_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1477 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1477_ok : checkLimbsB 32 4294967296 1009 1919 1477 0 (spComb 0 case9MRow_1477 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1478 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1478_bind : case9MRow_1478 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1478_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1478 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1478_ok : checkLimbsB 32 4294967296 1009 1919 1478 0 (spComb 0 case9MRow_1478 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1479 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1479_bind : case9MRow_1479 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1479_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1479 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1479_ok : checkLimbsB 32 4294967296 1009 1919 1479 0 (spComb 0 case9MRow_1479 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1480 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1480_bind : case9MRow_1480 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1480_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1480 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1480_ok : checkLimbsB 32 4294967296 1009 1919 1480 0 (spComb 0 case9MRow_1480 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
