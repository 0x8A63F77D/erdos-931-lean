module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_1452 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1452 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1452_bind : case6MRow_1452 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1452 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1452_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1452 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1452_ok : checkLimbsB 32 4294967296 1009 1601 1452 0 (spComb 0 case6MRow_1452 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1453 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1453 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1453_bind : case6MRow_1453 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1453 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1453_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1453 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1453_ok : checkLimbsB 32 4294967296 1009 1601 1453 0 (spComb 0 case6MRow_1453 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1454 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1454 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1454_bind : case6MRow_1454 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1454 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1454_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1454 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1454_ok : checkLimbsB 32 4294967296 1009 1601 1454 0 (spComb 0 case6MRow_1454 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1455 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1455 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1455_bind : case6MRow_1455 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1455 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1455_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1455 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1455_ok : checkLimbsB 32 4294967296 1009 1601 1455 0 (spComb 0 case6MRow_1455 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1456 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1456 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1456_bind : case6MRow_1456 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1456 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1456_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1456 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1456_ok : checkLimbsB 32 4294967296 1009 1601 1456 0 (spComb 0 case6MRow_1456 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1457 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1457 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1457_bind : case6MRow_1457 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1457 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1457_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1457 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1457_ok : checkLimbsB 32 4294967296 1009 1601 1457 0 (spComb 0 case6MRow_1457 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1458 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1458 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1458_bind : case6MRow_1458 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1458 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1458_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1458 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1458_ok : checkLimbsB 32 4294967296 1009 1601 1458 0 (spComb 0 case6MRow_1458 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1459 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1459 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1459_bind : case6MRow_1459 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1459 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1459_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1459 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1459_ok : checkLimbsB 32 4294967296 1009 1601 1459 0 (spComb 0 case6MRow_1459 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1460 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1460 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1460_bind : case6MRow_1460 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1460 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1460_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1460 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1460_ok : checkLimbsB 32 4294967296 1009 1601 1460 0 (spComb 0 case6MRow_1460 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1461 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1461 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1461_bind : case6MRow_1461 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1461 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1461_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1461 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1461_ok : checkLimbsB 32 4294967296 1009 1601 1461 0 (spComb 0 case6MRow_1461 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1462 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1462 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1462_bind : case6MRow_1462 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1462 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1462_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1462 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1462_ok : checkLimbsB 32 4294967296 1009 1601 1462 0 (spComb 0 case6MRow_1462 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1463 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1463 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1463_bind : case6MRow_1463 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1463 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1463_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1463 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1463_ok : checkLimbsB 32 4294967296 1009 1601 1463 0 (spComb 0 case6MRow_1463 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1464 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1464_bind : case6MRow_1464 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1464_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1464 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1464_ok : checkLimbsB 32 4294967296 1009 1601 1464 0 (spComb 0 case6MRow_1464 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1465 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1465_bind : case6MRow_1465 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1465_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1465 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1465_ok : checkLimbsB 32 4294967296 1009 1601 1465 0 (spComb 0 case6MRow_1465 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1466 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1466_bind : case6MRow_1466 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1466_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1466 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1466_ok : checkLimbsB 32 4294967296 1009 1601 1466 0 (spComb 0 case6MRow_1466 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1467 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1467_bind : case6MRow_1467 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1467_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1467 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1467_ok : checkLimbsB 32 4294967296 1009 1601 1467 0 (spComb 0 case6MRow_1467 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1468 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1468_bind : case6MRow_1468 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1468_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1468 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1468_ok : checkLimbsB 32 4294967296 1009 1601 1468 0 (spComb 0 case6MRow_1468 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1469 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1469_bind : case6MRow_1469 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1469_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1469 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1469_ok : checkLimbsB 32 4294967296 1009 1601 1469 0 (spComb 0 case6MRow_1469 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1470 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1470_bind : case6MRow_1470 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1470_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1470 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1470_ok : checkLimbsB 32 4294967296 1009 1601 1470 0 (spComb 0 case6MRow_1470 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1471 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1471_bind : case6MRow_1471 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1471_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1471 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1471_ok : checkLimbsB 32 4294967296 1009 1601 1471 0 (spComb 0 case6MRow_1471 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1472 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1472_bind : case6MRow_1472 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1472_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1472 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1472_ok : checkLimbsB 32 4294967296 1009 1601 1472 0 (spComb 0 case6MRow_1472 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1473 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1473_bind : case6MRow_1473 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1473_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1473 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1473_ok : checkLimbsB 32 4294967296 1009 1601 1473 0 (spComb 0 case6MRow_1473 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1474 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1474_bind : case6MRow_1474 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1474_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1474 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1474_ok : checkLimbsB 32 4294967296 1009 1601 1474 0 (spComb 0 case6MRow_1474 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1475 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1475_bind : case6MRow_1475 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1475_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1475 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1475_ok : checkLimbsB 32 4294967296 1009 1601 1475 0 (spComb 0 case6MRow_1475 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1476 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1476_bind : case6MRow_1476 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1476_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1476 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1476_ok : checkLimbsB 32 4294967296 1009 1601 1476 0 (spComb 0 case6MRow_1476 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1477 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1477_bind : case6MRow_1477 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1477_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1477 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1477_ok : checkLimbsB 32 4294967296 1009 1601 1477 0 (spComb 0 case6MRow_1477 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1478 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1478_bind : case6MRow_1478 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1478_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1478 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1478_ok : checkLimbsB 32 4294967296 1009 1601 1478 0 (spComb 0 case6MRow_1478 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1479 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1479_bind : case6MRow_1479 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1479_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1479 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1479_ok : checkLimbsB 32 4294967296 1009 1601 1479 0 (spComb 0 case6MRow_1479 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1480 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1480_bind : case6MRow_1480 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1480_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1480 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1480_ok : checkLimbsB 32 4294967296 1009 1601 1480 0 (spComb 0 case6MRow_1480 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1481 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1481_bind : case6MRow_1481 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1481_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1481 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1481_ok : checkLimbsB 32 4294967296 1009 1601 1481 0 (spComb 0 case6MRow_1481 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_42 : List (List ℕ) := [
  case6MRow_1452, case6MRow_1453, case6MRow_1454, case6MRow_1455, case6MRow_1456, case6MRow_1457, case6MRow_1458, case6MRow_1459,
  case6MRow_1460, case6MRow_1461, case6MRow_1462, case6MRow_1463, case6MRow_1464, case6MRow_1465, case6MRow_1466, case6MRow_1467,
  case6MRow_1468, case6MRow_1469, case6MRow_1470, case6MRow_1471, case6MRow_1472, case6MRow_1473, case6MRow_1474, case6MRow_1475,
  case6MRow_1476, case6MRow_1477, case6MRow_1478, case6MRow_1479, case6MRow_1480, case6MRow_1481
]
theorem case6MRows_42_len : case6MRows_42.length = 30 := by simp only [case6MRows_42, List.length_cons, List.length_nil]

theorem case6NBound_c42 (i : ℕ) (h1 : 1452 ≤ i) (h2 : i < 1482) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1467
    (Packed53.rangeSplit 1459
      (Packed53.rangeSplit 1455
        (Packed53.rangeSplit 1453
          (Packed53.rangeOne case6NBound_1452_ok)
          (Packed53.rangeSplit 1454
            (Packed53.rangeOne case6NBound_1453_ok)
            (Packed53.rangeOne case6NBound_1454_ok)))
        (Packed53.rangeSplit 1457
          (Packed53.rangeSplit 1456
            (Packed53.rangeOne case6NBound_1455_ok)
            (Packed53.rangeOne case6NBound_1456_ok))
          (Packed53.rangeSplit 1458
            (Packed53.rangeOne case6NBound_1457_ok)
            (Packed53.rangeOne case6NBound_1458_ok))))
      (Packed53.rangeSplit 1463
        (Packed53.rangeSplit 1461
          (Packed53.rangeSplit 1460
            (Packed53.rangeOne case6NBound_1459_ok)
            (Packed53.rangeOne case6NBound_1460_ok))
          (Packed53.rangeSplit 1462
            (Packed53.rangeOne case6NBound_1461_ok)
            (Packed53.rangeOne case6NBound_1462_ok)))
        (Packed53.rangeSplit 1465
          (Packed53.rangeSplit 1464
            (Packed53.rangeOne case6NBound_1463_ok)
            (Packed53.rangeOne case6NBound_1464_ok))
          (Packed53.rangeSplit 1466
            (Packed53.rangeOne case6NBound_1465_ok)
            (Packed53.rangeOne case6NBound_1466_ok)))))
    (Packed53.rangeSplit 1474
      (Packed53.rangeSplit 1470
        (Packed53.rangeSplit 1468
          (Packed53.rangeOne case6NBound_1467_ok)
          (Packed53.rangeSplit 1469
            (Packed53.rangeOne case6NBound_1468_ok)
            (Packed53.rangeOne case6NBound_1469_ok)))
        (Packed53.rangeSplit 1472
          (Packed53.rangeSplit 1471
            (Packed53.rangeOne case6NBound_1470_ok)
            (Packed53.rangeOne case6NBound_1471_ok))
          (Packed53.rangeSplit 1473
            (Packed53.rangeOne case6NBound_1472_ok)
            (Packed53.rangeOne case6NBound_1473_ok))))
      (Packed53.rangeSplit 1478
        (Packed53.rangeSplit 1476
          (Packed53.rangeSplit 1475
            (Packed53.rangeOne case6NBound_1474_ok)
            (Packed53.rangeOne case6NBound_1475_ok))
          (Packed53.rangeSplit 1477
            (Packed53.rangeOne case6NBound_1476_ok)
            (Packed53.rangeOne case6NBound_1477_ok)))
        (Packed53.rangeSplit 1480
          (Packed53.rangeSplit 1479
            (Packed53.rangeOne case6NBound_1478_ok)
            (Packed53.rangeOne case6NBound_1479_ok))
          (Packed53.rangeSplit 1481
            (Packed53.rangeOne case6NBound_1480_ok)
            (Packed53.rangeOne case6NBound_1481_ok))))))

theorem case6MRow_bind_c42 (i : ℕ) (h1 : 1452 ≤ i) (h2 : i < 1482) :
    case6MRows_42.getD (i - 1452) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1467
    (Packed53.rangeSplit 1459
      (Packed53.rangeSplit 1455
        (Packed53.rangeSplit 1453
          (Packed53.rangeOne case6MRow_1452_bind)
          (Packed53.rangeSplit 1454
            (Packed53.rangeOne case6MRow_1453_bind)
            (Packed53.rangeOne case6MRow_1454_bind)))
        (Packed53.rangeSplit 1457
          (Packed53.rangeSplit 1456
            (Packed53.rangeOne case6MRow_1455_bind)
            (Packed53.rangeOne case6MRow_1456_bind))
          (Packed53.rangeSplit 1458
            (Packed53.rangeOne case6MRow_1457_bind)
            (Packed53.rangeOne case6MRow_1458_bind))))
      (Packed53.rangeSplit 1463
        (Packed53.rangeSplit 1461
          (Packed53.rangeSplit 1460
            (Packed53.rangeOne case6MRow_1459_bind)
            (Packed53.rangeOne case6MRow_1460_bind))
          (Packed53.rangeSplit 1462
            (Packed53.rangeOne case6MRow_1461_bind)
            (Packed53.rangeOne case6MRow_1462_bind)))
        (Packed53.rangeSplit 1465
          (Packed53.rangeSplit 1464
            (Packed53.rangeOne case6MRow_1463_bind)
            (Packed53.rangeOne case6MRow_1464_bind))
          (Packed53.rangeSplit 1466
            (Packed53.rangeOne case6MRow_1465_bind)
            (Packed53.rangeOne case6MRow_1466_bind)))))
    (Packed53.rangeSplit 1474
      (Packed53.rangeSplit 1470
        (Packed53.rangeSplit 1468
          (Packed53.rangeOne case6MRow_1467_bind)
          (Packed53.rangeSplit 1469
            (Packed53.rangeOne case6MRow_1468_bind)
            (Packed53.rangeOne case6MRow_1469_bind)))
        (Packed53.rangeSplit 1472
          (Packed53.rangeSplit 1471
            (Packed53.rangeOne case6MRow_1470_bind)
            (Packed53.rangeOne case6MRow_1471_bind))
          (Packed53.rangeSplit 1473
            (Packed53.rangeOne case6MRow_1472_bind)
            (Packed53.rangeOne case6MRow_1473_bind))))
      (Packed53.rangeSplit 1478
        (Packed53.rangeSplit 1476
          (Packed53.rangeSplit 1475
            (Packed53.rangeOne case6MRow_1474_bind)
            (Packed53.rangeOne case6MRow_1475_bind))
          (Packed53.rangeSplit 1477
            (Packed53.rangeOne case6MRow_1476_bind)
            (Packed53.rangeOne case6MRow_1477_bind)))
        (Packed53.rangeSplit 1480
          (Packed53.rangeSplit 1479
            (Packed53.rangeOne case6MRow_1478_bind)
            (Packed53.rangeOne case6MRow_1479_bind))
          (Packed53.rangeSplit 1481
            (Packed53.rangeOne case6MRow_1480_bind)
            (Packed53.rangeOne case6MRow_1481_bind))))))

theorem case6Row_ok_c42 (i : ℕ) (h1 : 1452 ≤ i) (h2 : i < 1482) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_42.getD (i - 1452) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1467
    (Packed53.rangeSplit 1459
      (Packed53.rangeSplit 1455
        (Packed53.rangeSplit 1453
          (Packed53.rangeOne case6Row_1452_ok)
          (Packed53.rangeSplit 1454
            (Packed53.rangeOne case6Row_1453_ok)
            (Packed53.rangeOne case6Row_1454_ok)))
        (Packed53.rangeSplit 1457
          (Packed53.rangeSplit 1456
            (Packed53.rangeOne case6Row_1455_ok)
            (Packed53.rangeOne case6Row_1456_ok))
          (Packed53.rangeSplit 1458
            (Packed53.rangeOne case6Row_1457_ok)
            (Packed53.rangeOne case6Row_1458_ok))))
      (Packed53.rangeSplit 1463
        (Packed53.rangeSplit 1461
          (Packed53.rangeSplit 1460
            (Packed53.rangeOne case6Row_1459_ok)
            (Packed53.rangeOne case6Row_1460_ok))
          (Packed53.rangeSplit 1462
            (Packed53.rangeOne case6Row_1461_ok)
            (Packed53.rangeOne case6Row_1462_ok)))
        (Packed53.rangeSplit 1465
          (Packed53.rangeSplit 1464
            (Packed53.rangeOne case6Row_1463_ok)
            (Packed53.rangeOne case6Row_1464_ok))
          (Packed53.rangeSplit 1466
            (Packed53.rangeOne case6Row_1465_ok)
            (Packed53.rangeOne case6Row_1466_ok)))))
    (Packed53.rangeSplit 1474
      (Packed53.rangeSplit 1470
        (Packed53.rangeSplit 1468
          (Packed53.rangeOne case6Row_1467_ok)
          (Packed53.rangeSplit 1469
            (Packed53.rangeOne case6Row_1468_ok)
            (Packed53.rangeOne case6Row_1469_ok)))
        (Packed53.rangeSplit 1472
          (Packed53.rangeSplit 1471
            (Packed53.rangeOne case6Row_1470_ok)
            (Packed53.rangeOne case6Row_1471_ok))
          (Packed53.rangeSplit 1473
            (Packed53.rangeOne case6Row_1472_ok)
            (Packed53.rangeOne case6Row_1473_ok))))
      (Packed53.rangeSplit 1478
        (Packed53.rangeSplit 1476
          (Packed53.rangeSplit 1475
            (Packed53.rangeOne case6Row_1474_ok)
            (Packed53.rangeOne case6Row_1475_ok))
          (Packed53.rangeSplit 1477
            (Packed53.rangeOne case6Row_1476_ok)
            (Packed53.rangeOne case6Row_1477_ok)))
        (Packed53.rangeSplit 1480
          (Packed53.rangeSplit 1479
            (Packed53.rangeOne case6Row_1478_ok)
            (Packed53.rangeOne case6Row_1479_ok))
          (Packed53.rangeSplit 1481
            (Packed53.rangeOne case6Row_1480_ok)
            (Packed53.rangeOne case6Row_1481_ok))))))

end Conjectures.Erdos.P931
