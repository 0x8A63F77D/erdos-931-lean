module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_1442 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1442 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1442_bind : case4MRow_1442 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1442 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1442_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1442 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1442_ok : checkLimbsB 32 4294967296 1009 1664 1442 0 (spComb 0 case4MRow_1442 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1443 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1443 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1443_bind : case4MRow_1443 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1443 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1443_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1443 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1443_ok : checkLimbsB 32 4294967296 1009 1664 1443 0 (spComb 0 case4MRow_1443 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1444 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1444 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1444_bind : case4MRow_1444 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1444 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1444_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1444 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1444_ok : checkLimbsB 32 4294967296 1009 1664 1444 0 (spComb 0 case4MRow_1444 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1445 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1445 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1445_bind : case4MRow_1445 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1445 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1445_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1445 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1445_ok : checkLimbsB 32 4294967296 1009 1664 1445 0 (spComb 0 case4MRow_1445 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1446 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1446 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1446_bind : case4MRow_1446 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1446 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1446_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1446 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1446_ok : checkLimbsB 32 4294967296 1009 1664 1446 0 (spComb 0 case4MRow_1446 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1447 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1447 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1447_bind : case4MRow_1447 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1447 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1447_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1447 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1447_ok : checkLimbsB 32 4294967296 1009 1664 1447 0 (spComb 0 case4MRow_1447 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1448 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1448 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1448_bind : case4MRow_1448 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1448 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1448_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1448 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1448_ok : checkLimbsB 32 4294967296 1009 1664 1448 0 (spComb 0 case4MRow_1448 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1449 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1449 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1449_bind : case4MRow_1449 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1449 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1449_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1449 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1449_ok : checkLimbsB 32 4294967296 1009 1664 1449 0 (spComb 0 case4MRow_1449 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1450 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1450 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1450_bind : case4MRow_1450 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1450 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1450_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1450 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1450_ok : checkLimbsB 32 4294967296 1009 1664 1450 0 (spComb 0 case4MRow_1450 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1451 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1451 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1451_bind : case4MRow_1451 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1451 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1451_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1451 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1451_ok : checkLimbsB 32 4294967296 1009 1664 1451 0 (spComb 0 case4MRow_1451 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1452 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1452 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1452_bind : case4MRow_1452 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1452 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1452_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1452 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1452_ok : checkLimbsB 32 4294967296 1009 1664 1452 0 (spComb 0 case4MRow_1452 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1453 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1453 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1453_bind : case4MRow_1453 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1453 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1453_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1453 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1453_ok : checkLimbsB 32 4294967296 1009 1664 1453 0 (spComb 0 case4MRow_1453 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1454 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1454 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1454_bind : case4MRow_1454 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1454 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1454_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1454 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1454_ok : checkLimbsB 32 4294967296 1009 1664 1454 0 (spComb 0 case4MRow_1454 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1455 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1455 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1455_bind : case4MRow_1455 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1455 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1455_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1455 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1455_ok : checkLimbsB 32 4294967296 1009 1664 1455 0 (spComb 0 case4MRow_1455 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1456 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1456 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1456_bind : case4MRow_1456 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1456 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1456_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1456 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1456_ok : checkLimbsB 32 4294967296 1009 1664 1456 0 (spComb 0 case4MRow_1456 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1457 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1457 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1457_bind : case4MRow_1457 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1457 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1457_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1457 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1457_ok : checkLimbsB 32 4294967296 1009 1664 1457 0 (spComb 0 case4MRow_1457 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1458 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1458 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1458_bind : case4MRow_1458 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1458 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1458_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1458 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1458_ok : checkLimbsB 32 4294967296 1009 1664 1458 0 (spComb 0 case4MRow_1458 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1459 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1459 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1459_bind : case4MRow_1459 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1459 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1459_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1459 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1459_ok : checkLimbsB 32 4294967296 1009 1664 1459 0 (spComb 0 case4MRow_1459 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1460 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1460 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1460_bind : case4MRow_1460 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1460 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1460_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1460 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1460_ok : checkLimbsB 32 4294967296 1009 1664 1460 0 (spComb 0 case4MRow_1460 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1461 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1461 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1461_bind : case4MRow_1461 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1461 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1461_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1461 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1461_ok : checkLimbsB 32 4294967296 1009 1664 1461 0 (spComb 0 case4MRow_1461 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1462 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1462 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1462_bind : case4MRow_1462 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1462 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1462_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1462 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1462_ok : checkLimbsB 32 4294967296 1009 1664 1462 0 (spComb 0 case4MRow_1462 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1463 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1463 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1463_bind : case4MRow_1463 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1463 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1463_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1463 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1463_ok : checkLimbsB 32 4294967296 1009 1664 1463 0 (spComb 0 case4MRow_1463 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1464 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1464_bind : case4MRow_1464 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1464_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1464 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1464_ok : checkLimbsB 32 4294967296 1009 1664 1464 0 (spComb 0 case4MRow_1464 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1465 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1465_bind : case4MRow_1465 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1465_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1465 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1465_ok : checkLimbsB 32 4294967296 1009 1664 1465 0 (spComb 0 case4MRow_1465 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1466 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1466_bind : case4MRow_1466 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1466_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1466 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1466_ok : checkLimbsB 32 4294967296 1009 1664 1466 0 (spComb 0 case4MRow_1466 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1467 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1467_bind : case4MRow_1467 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1467_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1467 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1467_ok : checkLimbsB 32 4294967296 1009 1664 1467 0 (spComb 0 case4MRow_1467 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_41 : List (List ℕ) := [
  case4MRow_1442, case4MRow_1443, case4MRow_1444, case4MRow_1445, case4MRow_1446, case4MRow_1447, case4MRow_1448, case4MRow_1449,
  case4MRow_1450, case4MRow_1451, case4MRow_1452, case4MRow_1453, case4MRow_1454, case4MRow_1455, case4MRow_1456, case4MRow_1457,
  case4MRow_1458, case4MRow_1459, case4MRow_1460, case4MRow_1461, case4MRow_1462, case4MRow_1463, case4MRow_1464, case4MRow_1465,
  case4MRow_1466, case4MRow_1467
]
theorem case4MRows_41_len : case4MRows_41.length = 26 := by simp only [case4MRows_41, List.length_cons, List.length_nil]

theorem case4NBound_c41 (i : ℕ) (h1 : 1442 ≤ i) (h2 : i < 1468) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1455
    (Packed53.rangeSplit 1448
      (Packed53.rangeSplit 1445
        (Packed53.rangeSplit 1443
          (Packed53.rangeOne case4NBound_1442_ok)
          (Packed53.rangeSplit 1444
            (Packed53.rangeOne case4NBound_1443_ok)
            (Packed53.rangeOne case4NBound_1444_ok)))
        (Packed53.rangeSplit 1446
          (Packed53.rangeOne case4NBound_1445_ok)
          (Packed53.rangeSplit 1447
            (Packed53.rangeOne case4NBound_1446_ok)
            (Packed53.rangeOne case4NBound_1447_ok))))
      (Packed53.rangeSplit 1451
        (Packed53.rangeSplit 1449
          (Packed53.rangeOne case4NBound_1448_ok)
          (Packed53.rangeSplit 1450
            (Packed53.rangeOne case4NBound_1449_ok)
            (Packed53.rangeOne case4NBound_1450_ok)))
        (Packed53.rangeSplit 1453
          (Packed53.rangeSplit 1452
            (Packed53.rangeOne case4NBound_1451_ok)
            (Packed53.rangeOne case4NBound_1452_ok))
          (Packed53.rangeSplit 1454
            (Packed53.rangeOne case4NBound_1453_ok)
            (Packed53.rangeOne case4NBound_1454_ok)))))
    (Packed53.rangeSplit 1461
      (Packed53.rangeSplit 1458
        (Packed53.rangeSplit 1456
          (Packed53.rangeOne case4NBound_1455_ok)
          (Packed53.rangeSplit 1457
            (Packed53.rangeOne case4NBound_1456_ok)
            (Packed53.rangeOne case4NBound_1457_ok)))
        (Packed53.rangeSplit 1459
          (Packed53.rangeOne case4NBound_1458_ok)
          (Packed53.rangeSplit 1460
            (Packed53.rangeOne case4NBound_1459_ok)
            (Packed53.rangeOne case4NBound_1460_ok))))
      (Packed53.rangeSplit 1464
        (Packed53.rangeSplit 1462
          (Packed53.rangeOne case4NBound_1461_ok)
          (Packed53.rangeSplit 1463
            (Packed53.rangeOne case4NBound_1462_ok)
            (Packed53.rangeOne case4NBound_1463_ok)))
        (Packed53.rangeSplit 1466
          (Packed53.rangeSplit 1465
            (Packed53.rangeOne case4NBound_1464_ok)
            (Packed53.rangeOne case4NBound_1465_ok))
          (Packed53.rangeSplit 1467
            (Packed53.rangeOne case4NBound_1466_ok)
            (Packed53.rangeOne case4NBound_1467_ok))))))

theorem case4MRow_bind_c41 (i : ℕ) (h1 : 1442 ≤ i) (h2 : i < 1468) :
    case4MRows_41.getD (i - 1442) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1455
    (Packed53.rangeSplit 1448
      (Packed53.rangeSplit 1445
        (Packed53.rangeSplit 1443
          (Packed53.rangeOne case4MRow_1442_bind)
          (Packed53.rangeSplit 1444
            (Packed53.rangeOne case4MRow_1443_bind)
            (Packed53.rangeOne case4MRow_1444_bind)))
        (Packed53.rangeSplit 1446
          (Packed53.rangeOne case4MRow_1445_bind)
          (Packed53.rangeSplit 1447
            (Packed53.rangeOne case4MRow_1446_bind)
            (Packed53.rangeOne case4MRow_1447_bind))))
      (Packed53.rangeSplit 1451
        (Packed53.rangeSplit 1449
          (Packed53.rangeOne case4MRow_1448_bind)
          (Packed53.rangeSplit 1450
            (Packed53.rangeOne case4MRow_1449_bind)
            (Packed53.rangeOne case4MRow_1450_bind)))
        (Packed53.rangeSplit 1453
          (Packed53.rangeSplit 1452
            (Packed53.rangeOne case4MRow_1451_bind)
            (Packed53.rangeOne case4MRow_1452_bind))
          (Packed53.rangeSplit 1454
            (Packed53.rangeOne case4MRow_1453_bind)
            (Packed53.rangeOne case4MRow_1454_bind)))))
    (Packed53.rangeSplit 1461
      (Packed53.rangeSplit 1458
        (Packed53.rangeSplit 1456
          (Packed53.rangeOne case4MRow_1455_bind)
          (Packed53.rangeSplit 1457
            (Packed53.rangeOne case4MRow_1456_bind)
            (Packed53.rangeOne case4MRow_1457_bind)))
        (Packed53.rangeSplit 1459
          (Packed53.rangeOne case4MRow_1458_bind)
          (Packed53.rangeSplit 1460
            (Packed53.rangeOne case4MRow_1459_bind)
            (Packed53.rangeOne case4MRow_1460_bind))))
      (Packed53.rangeSplit 1464
        (Packed53.rangeSplit 1462
          (Packed53.rangeOne case4MRow_1461_bind)
          (Packed53.rangeSplit 1463
            (Packed53.rangeOne case4MRow_1462_bind)
            (Packed53.rangeOne case4MRow_1463_bind)))
        (Packed53.rangeSplit 1466
          (Packed53.rangeSplit 1465
            (Packed53.rangeOne case4MRow_1464_bind)
            (Packed53.rangeOne case4MRow_1465_bind))
          (Packed53.rangeSplit 1467
            (Packed53.rangeOne case4MRow_1466_bind)
            (Packed53.rangeOne case4MRow_1467_bind))))))

theorem case4Row_ok_c41 (i : ℕ) (h1 : 1442 ≤ i) (h2 : i < 1468) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_41.getD (i - 1442) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1455
    (Packed53.rangeSplit 1448
      (Packed53.rangeSplit 1445
        (Packed53.rangeSplit 1443
          (Packed53.rangeOne case4Row_1442_ok)
          (Packed53.rangeSplit 1444
            (Packed53.rangeOne case4Row_1443_ok)
            (Packed53.rangeOne case4Row_1444_ok)))
        (Packed53.rangeSplit 1446
          (Packed53.rangeOne case4Row_1445_ok)
          (Packed53.rangeSplit 1447
            (Packed53.rangeOne case4Row_1446_ok)
            (Packed53.rangeOne case4Row_1447_ok))))
      (Packed53.rangeSplit 1451
        (Packed53.rangeSplit 1449
          (Packed53.rangeOne case4Row_1448_ok)
          (Packed53.rangeSplit 1450
            (Packed53.rangeOne case4Row_1449_ok)
            (Packed53.rangeOne case4Row_1450_ok)))
        (Packed53.rangeSplit 1453
          (Packed53.rangeSplit 1452
            (Packed53.rangeOne case4Row_1451_ok)
            (Packed53.rangeOne case4Row_1452_ok))
          (Packed53.rangeSplit 1454
            (Packed53.rangeOne case4Row_1453_ok)
            (Packed53.rangeOne case4Row_1454_ok)))))
    (Packed53.rangeSplit 1461
      (Packed53.rangeSplit 1458
        (Packed53.rangeSplit 1456
          (Packed53.rangeOne case4Row_1455_ok)
          (Packed53.rangeSplit 1457
            (Packed53.rangeOne case4Row_1456_ok)
            (Packed53.rangeOne case4Row_1457_ok)))
        (Packed53.rangeSplit 1459
          (Packed53.rangeOne case4Row_1458_ok)
          (Packed53.rangeSplit 1460
            (Packed53.rangeOne case4Row_1459_ok)
            (Packed53.rangeOne case4Row_1460_ok))))
      (Packed53.rangeSplit 1464
        (Packed53.rangeSplit 1462
          (Packed53.rangeOne case4Row_1461_ok)
          (Packed53.rangeSplit 1463
            (Packed53.rangeOne case4Row_1462_ok)
            (Packed53.rangeOne case4Row_1463_ok)))
        (Packed53.rangeSplit 1466
          (Packed53.rangeSplit 1465
            (Packed53.rangeOne case4Row_1464_ok)
            (Packed53.rangeOne case4Row_1465_ok))
          (Packed53.rangeSplit 1467
            (Packed53.rangeOne case4Row_1466_ok)
            (Packed53.rangeOne case4Row_1467_ok))))))

end Conjectures.Erdos.P931
