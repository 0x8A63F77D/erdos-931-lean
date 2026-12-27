module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_1462 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1462 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1462_bind : case3MRow_1462 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1462 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1462_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1462 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1462_ok : checkLimbsB 32 4294967296 1009 1649 1462 0 (spComb 0 case3MRow_1462 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1463 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1463 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1463_bind : case3MRow_1463 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1463 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1463_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1463 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1463_ok : checkLimbsB 32 4294967296 1009 1649 1463 0 (spComb 0 case3MRow_1463 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1464 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1464_bind : case3MRow_1464 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1464_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1464 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1464_ok : checkLimbsB 32 4294967296 1009 1649 1464 0 (spComb 0 case3MRow_1464 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1465 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1465_bind : case3MRow_1465 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1465_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1465 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1465_ok : checkLimbsB 32 4294967296 1009 1649 1465 0 (spComb 0 case3MRow_1465 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1466 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1466_bind : case3MRow_1466 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1466_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1466 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1466_ok : checkLimbsB 32 4294967296 1009 1649 1466 0 (spComb 0 case3MRow_1466 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1467 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1467_bind : case3MRow_1467 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1467_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1467 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1467_ok : checkLimbsB 32 4294967296 1009 1649 1467 0 (spComb 0 case3MRow_1467 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1468 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1468_bind : case3MRow_1468 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1468_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1468 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1468_ok : checkLimbsB 32 4294967296 1009 1649 1468 0 (spComb 0 case3MRow_1468 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1469 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1469_bind : case3MRow_1469 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1469_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1469 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1469_ok : checkLimbsB 32 4294967296 1009 1649 1469 0 (spComb 0 case3MRow_1469 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1470 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1470_bind : case3MRow_1470 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1470_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1470 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1470_ok : checkLimbsB 32 4294967296 1009 1649 1470 0 (spComb 0 case3MRow_1470 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1471 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1471_bind : case3MRow_1471 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1471_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1471 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1471_ok : checkLimbsB 32 4294967296 1009 1649 1471 0 (spComb 0 case3MRow_1471 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1472 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1472_bind : case3MRow_1472 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1472_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1472 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1472_ok : checkLimbsB 32 4294967296 1009 1649 1472 0 (spComb 0 case3MRow_1472 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1473 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1473_bind : case3MRow_1473 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1473_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1473 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1473_ok : checkLimbsB 32 4294967296 1009 1649 1473 0 (spComb 0 case3MRow_1473 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1474 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1474_bind : case3MRow_1474 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1474_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1474 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1474_ok : checkLimbsB 32 4294967296 1009 1649 1474 0 (spComb 0 case3MRow_1474 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1475 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1475_bind : case3MRow_1475 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1475_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1475 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1475_ok : checkLimbsB 32 4294967296 1009 1649 1475 0 (spComb 0 case3MRow_1475 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1476 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1476_bind : case3MRow_1476 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1476_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1476 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1476_ok : checkLimbsB 32 4294967296 1009 1649 1476 0 (spComb 0 case3MRow_1476 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1477 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1477_bind : case3MRow_1477 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1477_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1477 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1477_ok : checkLimbsB 32 4294967296 1009 1649 1477 0 (spComb 0 case3MRow_1477 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1478 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1478_bind : case3MRow_1478 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1478_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1478 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1478_ok : checkLimbsB 32 4294967296 1009 1649 1478 0 (spComb 0 case3MRow_1478 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1479 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1479_bind : case3MRow_1479 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1479_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1479 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1479_ok : checkLimbsB 32 4294967296 1009 1649 1479 0 (spComb 0 case3MRow_1479 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1480 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1480_bind : case3MRow_1480 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1480_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1480 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1480_ok : checkLimbsB 32 4294967296 1009 1649 1480 0 (spComb 0 case3MRow_1480 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1481 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1481_bind : case3MRow_1481 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1481_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1481 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1481_ok : checkLimbsB 32 4294967296 1009 1649 1481 0 (spComb 0 case3MRow_1481 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1482 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1482_bind : case3MRow_1482 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1482_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1482 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1482_ok : checkLimbsB 32 4294967296 1009 1649 1482 0 (spComb 0 case3MRow_1482 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1483 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1483_bind : case3MRow_1483 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1483_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1483 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1483_ok : checkLimbsB 32 4294967296 1009 1649 1483 0 (spComb 0 case3MRow_1483 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1484 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1484_bind : case3MRow_1484 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1484_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1484 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1484_ok : checkLimbsB 32 4294967296 1009 1649 1484 0 (spComb 0 case3MRow_1484 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1485 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1485_bind : case3MRow_1485 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1485_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1485 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1485_ok : checkLimbsB 32 4294967296 1009 1649 1485 0 (spComb 0 case3MRow_1485 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1486 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1486_bind : case3MRow_1486 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1486_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1486 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1486_ok : checkLimbsB 32 4294967296 1009 1649 1486 0 (spComb 0 case3MRow_1486 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1487 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1487_bind : case3MRow_1487 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1487_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1487 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1487_ok : checkLimbsB 32 4294967296 1009 1649 1487 0 (spComb 0 case3MRow_1487 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1488 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1488_bind : case3MRow_1488 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1488_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1488 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1488_ok : checkLimbsB 32 4294967296 1009 1649 1488 0 (spComb 0 case3MRow_1488 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1489 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1489_bind : case3MRow_1489 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1489_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1489 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1489_ok : checkLimbsB 32 4294967296 1009 1649 1489 0 (spComb 0 case3MRow_1489 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1490 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1490_bind : case3MRow_1490 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1490_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1490 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1490_ok : checkLimbsB 32 4294967296 1009 1649 1490 0 (spComb 0 case3MRow_1490 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1491 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1491_bind : case3MRow_1491 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1491_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1491 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1491_ok : checkLimbsB 32 4294967296 1009 1649 1491 0 (spComb 0 case3MRow_1491 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1492 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1492_bind : case3MRow_1492 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1492_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1492 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1492_ok : checkLimbsB 32 4294967296 1009 1649 1492 0 (spComb 0 case3MRow_1492 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1493 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1493_bind : case3MRow_1493 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1493_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1493 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1493_ok : checkLimbsB 32 4294967296 1009 1649 1493 0 (spComb 0 case3MRow_1493 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1494 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1494_bind : case3MRow_1494 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1494_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1494 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1494_ok : checkLimbsB 32 4294967296 1009 1649 1494 0 (spComb 0 case3MRow_1494 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1495 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1495_bind : case3MRow_1495 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1495_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1495 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1495_ok : checkLimbsB 32 4294967296 1009 1649 1495 0 (spComb 0 case3MRow_1495 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_45 : List (List ℕ) := [
  case3MRow_1462, case3MRow_1463, case3MRow_1464, case3MRow_1465, case3MRow_1466, case3MRow_1467, case3MRow_1468, case3MRow_1469,
  case3MRow_1470, case3MRow_1471, case3MRow_1472, case3MRow_1473, case3MRow_1474, case3MRow_1475, case3MRow_1476, case3MRow_1477,
  case3MRow_1478, case3MRow_1479, case3MRow_1480, case3MRow_1481, case3MRow_1482, case3MRow_1483, case3MRow_1484, case3MRow_1485,
  case3MRow_1486, case3MRow_1487, case3MRow_1488, case3MRow_1489, case3MRow_1490, case3MRow_1491, case3MRow_1492, case3MRow_1493,
  case3MRow_1494, case3MRow_1495
]
theorem case3MRows_45_len : case3MRows_45.length = 34 := by simp only [case3MRows_45, List.length_cons, List.length_nil]

theorem case3NBound_c45 (i : ℕ) (h1 : 1462 ≤ i) (h2 : i < 1496) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1479
    (Packed53.rangeSplit 1470
      (Packed53.rangeSplit 1466
        (Packed53.rangeSplit 1464
          (Packed53.rangeSplit 1463
            (Packed53.rangeOne case3NBound_1462_ok)
            (Packed53.rangeOne case3NBound_1463_ok))
          (Packed53.rangeSplit 1465
            (Packed53.rangeOne case3NBound_1464_ok)
            (Packed53.rangeOne case3NBound_1465_ok)))
        (Packed53.rangeSplit 1468
          (Packed53.rangeSplit 1467
            (Packed53.rangeOne case3NBound_1466_ok)
            (Packed53.rangeOne case3NBound_1467_ok))
          (Packed53.rangeSplit 1469
            (Packed53.rangeOne case3NBound_1468_ok)
            (Packed53.rangeOne case3NBound_1469_ok))))
      (Packed53.rangeSplit 1474
        (Packed53.rangeSplit 1472
          (Packed53.rangeSplit 1471
            (Packed53.rangeOne case3NBound_1470_ok)
            (Packed53.rangeOne case3NBound_1471_ok))
          (Packed53.rangeSplit 1473
            (Packed53.rangeOne case3NBound_1472_ok)
            (Packed53.rangeOne case3NBound_1473_ok)))
        (Packed53.rangeSplit 1476
          (Packed53.rangeSplit 1475
            (Packed53.rangeOne case3NBound_1474_ok)
            (Packed53.rangeOne case3NBound_1475_ok))
          (Packed53.rangeSplit 1477
            (Packed53.rangeOne case3NBound_1476_ok)
            (Packed53.rangeSplit 1478
              (Packed53.rangeOne case3NBound_1477_ok)
              (Packed53.rangeOne case3NBound_1478_ok))))))
    (Packed53.rangeSplit 1487
      (Packed53.rangeSplit 1483
        (Packed53.rangeSplit 1481
          (Packed53.rangeSplit 1480
            (Packed53.rangeOne case3NBound_1479_ok)
            (Packed53.rangeOne case3NBound_1480_ok))
          (Packed53.rangeSplit 1482
            (Packed53.rangeOne case3NBound_1481_ok)
            (Packed53.rangeOne case3NBound_1482_ok)))
        (Packed53.rangeSplit 1485
          (Packed53.rangeSplit 1484
            (Packed53.rangeOne case3NBound_1483_ok)
            (Packed53.rangeOne case3NBound_1484_ok))
          (Packed53.rangeSplit 1486
            (Packed53.rangeOne case3NBound_1485_ok)
            (Packed53.rangeOne case3NBound_1486_ok))))
      (Packed53.rangeSplit 1491
        (Packed53.rangeSplit 1489
          (Packed53.rangeSplit 1488
            (Packed53.rangeOne case3NBound_1487_ok)
            (Packed53.rangeOne case3NBound_1488_ok))
          (Packed53.rangeSplit 1490
            (Packed53.rangeOne case3NBound_1489_ok)
            (Packed53.rangeOne case3NBound_1490_ok)))
        (Packed53.rangeSplit 1493
          (Packed53.rangeSplit 1492
            (Packed53.rangeOne case3NBound_1491_ok)
            (Packed53.rangeOne case3NBound_1492_ok))
          (Packed53.rangeSplit 1494
            (Packed53.rangeOne case3NBound_1493_ok)
            (Packed53.rangeSplit 1495
              (Packed53.rangeOne case3NBound_1494_ok)
              (Packed53.rangeOne case3NBound_1495_ok)))))))

theorem case3MRow_bind_c45 (i : ℕ) (h1 : 1462 ≤ i) (h2 : i < 1496) :
    case3MRows_45.getD (i - 1462) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1479
    (Packed53.rangeSplit 1470
      (Packed53.rangeSplit 1466
        (Packed53.rangeSplit 1464
          (Packed53.rangeSplit 1463
            (Packed53.rangeOne case3MRow_1462_bind)
            (Packed53.rangeOne case3MRow_1463_bind))
          (Packed53.rangeSplit 1465
            (Packed53.rangeOne case3MRow_1464_bind)
            (Packed53.rangeOne case3MRow_1465_bind)))
        (Packed53.rangeSplit 1468
          (Packed53.rangeSplit 1467
            (Packed53.rangeOne case3MRow_1466_bind)
            (Packed53.rangeOne case3MRow_1467_bind))
          (Packed53.rangeSplit 1469
            (Packed53.rangeOne case3MRow_1468_bind)
            (Packed53.rangeOne case3MRow_1469_bind))))
      (Packed53.rangeSplit 1474
        (Packed53.rangeSplit 1472
          (Packed53.rangeSplit 1471
            (Packed53.rangeOne case3MRow_1470_bind)
            (Packed53.rangeOne case3MRow_1471_bind))
          (Packed53.rangeSplit 1473
            (Packed53.rangeOne case3MRow_1472_bind)
            (Packed53.rangeOne case3MRow_1473_bind)))
        (Packed53.rangeSplit 1476
          (Packed53.rangeSplit 1475
            (Packed53.rangeOne case3MRow_1474_bind)
            (Packed53.rangeOne case3MRow_1475_bind))
          (Packed53.rangeSplit 1477
            (Packed53.rangeOne case3MRow_1476_bind)
            (Packed53.rangeSplit 1478
              (Packed53.rangeOne case3MRow_1477_bind)
              (Packed53.rangeOne case3MRow_1478_bind))))))
    (Packed53.rangeSplit 1487
      (Packed53.rangeSplit 1483
        (Packed53.rangeSplit 1481
          (Packed53.rangeSplit 1480
            (Packed53.rangeOne case3MRow_1479_bind)
            (Packed53.rangeOne case3MRow_1480_bind))
          (Packed53.rangeSplit 1482
            (Packed53.rangeOne case3MRow_1481_bind)
            (Packed53.rangeOne case3MRow_1482_bind)))
        (Packed53.rangeSplit 1485
          (Packed53.rangeSplit 1484
            (Packed53.rangeOne case3MRow_1483_bind)
            (Packed53.rangeOne case3MRow_1484_bind))
          (Packed53.rangeSplit 1486
            (Packed53.rangeOne case3MRow_1485_bind)
            (Packed53.rangeOne case3MRow_1486_bind))))
      (Packed53.rangeSplit 1491
        (Packed53.rangeSplit 1489
          (Packed53.rangeSplit 1488
            (Packed53.rangeOne case3MRow_1487_bind)
            (Packed53.rangeOne case3MRow_1488_bind))
          (Packed53.rangeSplit 1490
            (Packed53.rangeOne case3MRow_1489_bind)
            (Packed53.rangeOne case3MRow_1490_bind)))
        (Packed53.rangeSplit 1493
          (Packed53.rangeSplit 1492
            (Packed53.rangeOne case3MRow_1491_bind)
            (Packed53.rangeOne case3MRow_1492_bind))
          (Packed53.rangeSplit 1494
            (Packed53.rangeOne case3MRow_1493_bind)
            (Packed53.rangeSplit 1495
              (Packed53.rangeOne case3MRow_1494_bind)
              (Packed53.rangeOne case3MRow_1495_bind)))))))

theorem case3Row_ok_c45 (i : ℕ) (h1 : 1462 ≤ i) (h2 : i < 1496) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_45.getD (i - 1462) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1479
    (Packed53.rangeSplit 1470
      (Packed53.rangeSplit 1466
        (Packed53.rangeSplit 1464
          (Packed53.rangeSplit 1463
            (Packed53.rangeOne case3Row_1462_ok)
            (Packed53.rangeOne case3Row_1463_ok))
          (Packed53.rangeSplit 1465
            (Packed53.rangeOne case3Row_1464_ok)
            (Packed53.rangeOne case3Row_1465_ok)))
        (Packed53.rangeSplit 1468
          (Packed53.rangeSplit 1467
            (Packed53.rangeOne case3Row_1466_ok)
            (Packed53.rangeOne case3Row_1467_ok))
          (Packed53.rangeSplit 1469
            (Packed53.rangeOne case3Row_1468_ok)
            (Packed53.rangeOne case3Row_1469_ok))))
      (Packed53.rangeSplit 1474
        (Packed53.rangeSplit 1472
          (Packed53.rangeSplit 1471
            (Packed53.rangeOne case3Row_1470_ok)
            (Packed53.rangeOne case3Row_1471_ok))
          (Packed53.rangeSplit 1473
            (Packed53.rangeOne case3Row_1472_ok)
            (Packed53.rangeOne case3Row_1473_ok)))
        (Packed53.rangeSplit 1476
          (Packed53.rangeSplit 1475
            (Packed53.rangeOne case3Row_1474_ok)
            (Packed53.rangeOne case3Row_1475_ok))
          (Packed53.rangeSplit 1477
            (Packed53.rangeOne case3Row_1476_ok)
            (Packed53.rangeSplit 1478
              (Packed53.rangeOne case3Row_1477_ok)
              (Packed53.rangeOne case3Row_1478_ok))))))
    (Packed53.rangeSplit 1487
      (Packed53.rangeSplit 1483
        (Packed53.rangeSplit 1481
          (Packed53.rangeSplit 1480
            (Packed53.rangeOne case3Row_1479_ok)
            (Packed53.rangeOne case3Row_1480_ok))
          (Packed53.rangeSplit 1482
            (Packed53.rangeOne case3Row_1481_ok)
            (Packed53.rangeOne case3Row_1482_ok)))
        (Packed53.rangeSplit 1485
          (Packed53.rangeSplit 1484
            (Packed53.rangeOne case3Row_1483_ok)
            (Packed53.rangeOne case3Row_1484_ok))
          (Packed53.rangeSplit 1486
            (Packed53.rangeOne case3Row_1485_ok)
            (Packed53.rangeOne case3Row_1486_ok))))
      (Packed53.rangeSplit 1491
        (Packed53.rangeSplit 1489
          (Packed53.rangeSplit 1488
            (Packed53.rangeOne case3Row_1487_ok)
            (Packed53.rangeOne case3Row_1488_ok))
          (Packed53.rangeSplit 1490
            (Packed53.rangeOne case3Row_1489_ok)
            (Packed53.rangeOne case3Row_1490_ok)))
        (Packed53.rangeSplit 1493
          (Packed53.rangeSplit 1492
            (Packed53.rangeOne case3Row_1491_ok)
            (Packed53.rangeOne case3Row_1492_ok))
          (Packed53.rangeSplit 1494
            (Packed53.rangeOne case3Row_1493_ok)
            (Packed53.rangeSplit 1495
              (Packed53.rangeOne case3Row_1494_ok)
              (Packed53.rangeOne case3Row_1495_ok)))))))

end Conjectures.Erdos.P931
