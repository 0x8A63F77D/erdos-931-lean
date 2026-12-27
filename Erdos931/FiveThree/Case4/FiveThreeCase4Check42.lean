module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_1468 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1468_bind : case4MRow_1468 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1468_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1468 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1468_ok : checkLimbsB 32 4294967296 1009 1664 1468 0 (spComb 0 case4MRow_1468 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1469 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1469_bind : case4MRow_1469 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1469_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1469 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1469_ok : checkLimbsB 32 4294967296 1009 1664 1469 0 (spComb 0 case4MRow_1469 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1470 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1470_bind : case4MRow_1470 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1470_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1470 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1470_ok : checkLimbsB 32 4294967296 1009 1664 1470 0 (spComb 0 case4MRow_1470 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1471 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1471_bind : case4MRow_1471 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1471_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1471 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1471_ok : checkLimbsB 32 4294967296 1009 1664 1471 0 (spComb 0 case4MRow_1471 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1472 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1472_bind : case4MRow_1472 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1472_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1472 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1472_ok : checkLimbsB 32 4294967296 1009 1664 1472 0 (spComb 0 case4MRow_1472 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1473 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1473_bind : case4MRow_1473 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1473_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1473 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1473_ok : checkLimbsB 32 4294967296 1009 1664 1473 0 (spComb 0 case4MRow_1473 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1474 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1474_bind : case4MRow_1474 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1474_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1474 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1474_ok : checkLimbsB 32 4294967296 1009 1664 1474 0 (spComb 0 case4MRow_1474 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1475 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1475_bind : case4MRow_1475 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1475_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1475 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1475_ok : checkLimbsB 32 4294967296 1009 1664 1475 0 (spComb 0 case4MRow_1475 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1476 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1476_bind : case4MRow_1476 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1476_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1476 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1476_ok : checkLimbsB 32 4294967296 1009 1664 1476 0 (spComb 0 case4MRow_1476 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1477 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1477_bind : case4MRow_1477 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1477_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1477 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1477_ok : checkLimbsB 32 4294967296 1009 1664 1477 0 (spComb 0 case4MRow_1477 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1478 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1478_bind : case4MRow_1478 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1478_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1478 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1478_ok : checkLimbsB 32 4294967296 1009 1664 1478 0 (spComb 0 case4MRow_1478 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1479 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1479_bind : case4MRow_1479 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1479_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1479 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1479_ok : checkLimbsB 32 4294967296 1009 1664 1479 0 (spComb 0 case4MRow_1479 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1480 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1480_bind : case4MRow_1480 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1480_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1480 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1480_ok : checkLimbsB 32 4294967296 1009 1664 1480 0 (spComb 0 case4MRow_1480 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1481 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1481_bind : case4MRow_1481 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1481_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1481 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1481_ok : checkLimbsB 32 4294967296 1009 1664 1481 0 (spComb 0 case4MRow_1481 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1482 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1482_bind : case4MRow_1482 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1482_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1482 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1482_ok : checkLimbsB 32 4294967296 1009 1664 1482 0 (spComb 0 case4MRow_1482 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1483 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1483_bind : case4MRow_1483 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1483_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1483 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1483_ok : checkLimbsB 32 4294967296 1009 1664 1483 0 (spComb 0 case4MRow_1483 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1484 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1484_bind : case4MRow_1484 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1484_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1484 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1484_ok : checkLimbsB 32 4294967296 1009 1664 1484 0 (spComb 0 case4MRow_1484 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1485 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1485_bind : case4MRow_1485 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1485_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1485 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1485_ok : checkLimbsB 32 4294967296 1009 1664 1485 0 (spComb 0 case4MRow_1485 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1486 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1486_bind : case4MRow_1486 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1486_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1486 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1486_ok : checkLimbsB 32 4294967296 1009 1664 1486 0 (spComb 0 case4MRow_1486 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1487 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1487_bind : case4MRow_1487 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1487_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1487 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1487_ok : checkLimbsB 32 4294967296 1009 1664 1487 0 (spComb 0 case4MRow_1487 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1488 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1488_bind : case4MRow_1488 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1488_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1488 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1488_ok : checkLimbsB 32 4294967296 1009 1664 1488 0 (spComb 0 case4MRow_1488 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1489 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1489_bind : case4MRow_1489 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1489_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1489 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1489_ok : checkLimbsB 32 4294967296 1009 1664 1489 0 (spComb 0 case4MRow_1489 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1490 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1490_bind : case4MRow_1490 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1490_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1490 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1490_ok : checkLimbsB 32 4294967296 1009 1664 1490 0 (spComb 0 case4MRow_1490 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1491 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1491_bind : case4MRow_1491 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1491_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1491 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1491_ok : checkLimbsB 32 4294967296 1009 1664 1491 0 (spComb 0 case4MRow_1491 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1492 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1492_bind : case4MRow_1492 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1492_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1492 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1492_ok : checkLimbsB 32 4294967296 1009 1664 1492 0 (spComb 0 case4MRow_1492 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1493 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1493_bind : case4MRow_1493 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1493_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1493 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1493_ok : checkLimbsB 32 4294967296 1009 1664 1493 0 (spComb 0 case4MRow_1493 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1494 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1494_bind : case4MRow_1494 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1494_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1494 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1494_ok : checkLimbsB 32 4294967296 1009 1664 1494 0 (spComb 0 case4MRow_1494 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1495 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1495_bind : case4MRow_1495 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1495_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1495 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1495_ok : checkLimbsB 32 4294967296 1009 1664 1495 0 (spComb 0 case4MRow_1495 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1496 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1496_bind : case4MRow_1496 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1496_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1496 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1496_ok : checkLimbsB 32 4294967296 1009 1664 1496 0 (spComb 0 case4MRow_1496 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1497 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1497_bind : case4MRow_1497 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1497_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1497 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1497_ok : checkLimbsB 32 4294967296 1009 1664 1497 0 (spComb 0 case4MRow_1497 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1498 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1498_bind : case4MRow_1498 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1498_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1498 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1498_ok : checkLimbsB 32 4294967296 1009 1664 1498 0 (spComb 0 case4MRow_1498 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1499 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1499_bind : case4MRow_1499 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1499_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1499 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1499_ok : checkLimbsB 32 4294967296 1009 1664 1499 0 (spComb 0 case4MRow_1499 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1500 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1500_bind : case4MRow_1500 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1500_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1500 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1500_ok : checkLimbsB 32 4294967296 1009 1664 1500 0 (spComb 0 case4MRow_1500 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1501 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1501_bind : case4MRow_1501 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1501_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1501 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1501_ok : checkLimbsB 32 4294967296 1009 1664 1501 0 (spComb 0 case4MRow_1501 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1502 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1502_bind : case4MRow_1502 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1502_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1502 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1502_ok : checkLimbsB 32 4294967296 1009 1664 1502 0 (spComb 0 case4MRow_1502 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_42 : List (List ℕ) := [
  case4MRow_1468, case4MRow_1469, case4MRow_1470, case4MRow_1471, case4MRow_1472, case4MRow_1473, case4MRow_1474, case4MRow_1475,
  case4MRow_1476, case4MRow_1477, case4MRow_1478, case4MRow_1479, case4MRow_1480, case4MRow_1481, case4MRow_1482, case4MRow_1483,
  case4MRow_1484, case4MRow_1485, case4MRow_1486, case4MRow_1487, case4MRow_1488, case4MRow_1489, case4MRow_1490, case4MRow_1491,
  case4MRow_1492, case4MRow_1493, case4MRow_1494, case4MRow_1495, case4MRow_1496, case4MRow_1497, case4MRow_1498, case4MRow_1499,
  case4MRow_1500, case4MRow_1501, case4MRow_1502
]
theorem case4MRows_42_len : case4MRows_42.length = 35 := by simp only [case4MRows_42, List.length_cons, List.length_nil]

theorem case4NBound_c42 (i : ℕ) (h1 : 1468 ≤ i) (h2 : i < 1503) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1485
    (Packed53.rangeSplit 1476
      (Packed53.rangeSplit 1472
        (Packed53.rangeSplit 1470
          (Packed53.rangeSplit 1469
            (Packed53.rangeOne case4NBound_1468_ok)
            (Packed53.rangeOne case4NBound_1469_ok))
          (Packed53.rangeSplit 1471
            (Packed53.rangeOne case4NBound_1470_ok)
            (Packed53.rangeOne case4NBound_1471_ok)))
        (Packed53.rangeSplit 1474
          (Packed53.rangeSplit 1473
            (Packed53.rangeOne case4NBound_1472_ok)
            (Packed53.rangeOne case4NBound_1473_ok))
          (Packed53.rangeSplit 1475
            (Packed53.rangeOne case4NBound_1474_ok)
            (Packed53.rangeOne case4NBound_1475_ok))))
      (Packed53.rangeSplit 1480
        (Packed53.rangeSplit 1478
          (Packed53.rangeSplit 1477
            (Packed53.rangeOne case4NBound_1476_ok)
            (Packed53.rangeOne case4NBound_1477_ok))
          (Packed53.rangeSplit 1479
            (Packed53.rangeOne case4NBound_1478_ok)
            (Packed53.rangeOne case4NBound_1479_ok)))
        (Packed53.rangeSplit 1482
          (Packed53.rangeSplit 1481
            (Packed53.rangeOne case4NBound_1480_ok)
            (Packed53.rangeOne case4NBound_1481_ok))
          (Packed53.rangeSplit 1483
            (Packed53.rangeOne case4NBound_1482_ok)
            (Packed53.rangeSplit 1484
              (Packed53.rangeOne case4NBound_1483_ok)
              (Packed53.rangeOne case4NBound_1484_ok))))))
    (Packed53.rangeSplit 1494
      (Packed53.rangeSplit 1489
        (Packed53.rangeSplit 1487
          (Packed53.rangeSplit 1486
            (Packed53.rangeOne case4NBound_1485_ok)
            (Packed53.rangeOne case4NBound_1486_ok))
          (Packed53.rangeSplit 1488
            (Packed53.rangeOne case4NBound_1487_ok)
            (Packed53.rangeOne case4NBound_1488_ok)))
        (Packed53.rangeSplit 1491
          (Packed53.rangeSplit 1490
            (Packed53.rangeOne case4NBound_1489_ok)
            (Packed53.rangeOne case4NBound_1490_ok))
          (Packed53.rangeSplit 1492
            (Packed53.rangeOne case4NBound_1491_ok)
            (Packed53.rangeSplit 1493
              (Packed53.rangeOne case4NBound_1492_ok)
              (Packed53.rangeOne case4NBound_1493_ok)))))
      (Packed53.rangeSplit 1498
        (Packed53.rangeSplit 1496
          (Packed53.rangeSplit 1495
            (Packed53.rangeOne case4NBound_1494_ok)
            (Packed53.rangeOne case4NBound_1495_ok))
          (Packed53.rangeSplit 1497
            (Packed53.rangeOne case4NBound_1496_ok)
            (Packed53.rangeOne case4NBound_1497_ok)))
        (Packed53.rangeSplit 1500
          (Packed53.rangeSplit 1499
            (Packed53.rangeOne case4NBound_1498_ok)
            (Packed53.rangeOne case4NBound_1499_ok))
          (Packed53.rangeSplit 1501
            (Packed53.rangeOne case4NBound_1500_ok)
            (Packed53.rangeSplit 1502
              (Packed53.rangeOne case4NBound_1501_ok)
              (Packed53.rangeOne case4NBound_1502_ok)))))))

theorem case4MRow_bind_c42 (i : ℕ) (h1 : 1468 ≤ i) (h2 : i < 1503) :
    case4MRows_42.getD (i - 1468) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1485
    (Packed53.rangeSplit 1476
      (Packed53.rangeSplit 1472
        (Packed53.rangeSplit 1470
          (Packed53.rangeSplit 1469
            (Packed53.rangeOne case4MRow_1468_bind)
            (Packed53.rangeOne case4MRow_1469_bind))
          (Packed53.rangeSplit 1471
            (Packed53.rangeOne case4MRow_1470_bind)
            (Packed53.rangeOne case4MRow_1471_bind)))
        (Packed53.rangeSplit 1474
          (Packed53.rangeSplit 1473
            (Packed53.rangeOne case4MRow_1472_bind)
            (Packed53.rangeOne case4MRow_1473_bind))
          (Packed53.rangeSplit 1475
            (Packed53.rangeOne case4MRow_1474_bind)
            (Packed53.rangeOne case4MRow_1475_bind))))
      (Packed53.rangeSplit 1480
        (Packed53.rangeSplit 1478
          (Packed53.rangeSplit 1477
            (Packed53.rangeOne case4MRow_1476_bind)
            (Packed53.rangeOne case4MRow_1477_bind))
          (Packed53.rangeSplit 1479
            (Packed53.rangeOne case4MRow_1478_bind)
            (Packed53.rangeOne case4MRow_1479_bind)))
        (Packed53.rangeSplit 1482
          (Packed53.rangeSplit 1481
            (Packed53.rangeOne case4MRow_1480_bind)
            (Packed53.rangeOne case4MRow_1481_bind))
          (Packed53.rangeSplit 1483
            (Packed53.rangeOne case4MRow_1482_bind)
            (Packed53.rangeSplit 1484
              (Packed53.rangeOne case4MRow_1483_bind)
              (Packed53.rangeOne case4MRow_1484_bind))))))
    (Packed53.rangeSplit 1494
      (Packed53.rangeSplit 1489
        (Packed53.rangeSplit 1487
          (Packed53.rangeSplit 1486
            (Packed53.rangeOne case4MRow_1485_bind)
            (Packed53.rangeOne case4MRow_1486_bind))
          (Packed53.rangeSplit 1488
            (Packed53.rangeOne case4MRow_1487_bind)
            (Packed53.rangeOne case4MRow_1488_bind)))
        (Packed53.rangeSplit 1491
          (Packed53.rangeSplit 1490
            (Packed53.rangeOne case4MRow_1489_bind)
            (Packed53.rangeOne case4MRow_1490_bind))
          (Packed53.rangeSplit 1492
            (Packed53.rangeOne case4MRow_1491_bind)
            (Packed53.rangeSplit 1493
              (Packed53.rangeOne case4MRow_1492_bind)
              (Packed53.rangeOne case4MRow_1493_bind)))))
      (Packed53.rangeSplit 1498
        (Packed53.rangeSplit 1496
          (Packed53.rangeSplit 1495
            (Packed53.rangeOne case4MRow_1494_bind)
            (Packed53.rangeOne case4MRow_1495_bind))
          (Packed53.rangeSplit 1497
            (Packed53.rangeOne case4MRow_1496_bind)
            (Packed53.rangeOne case4MRow_1497_bind)))
        (Packed53.rangeSplit 1500
          (Packed53.rangeSplit 1499
            (Packed53.rangeOne case4MRow_1498_bind)
            (Packed53.rangeOne case4MRow_1499_bind))
          (Packed53.rangeSplit 1501
            (Packed53.rangeOne case4MRow_1500_bind)
            (Packed53.rangeSplit 1502
              (Packed53.rangeOne case4MRow_1501_bind)
              (Packed53.rangeOne case4MRow_1502_bind)))))))

theorem case4Row_ok_c42 (i : ℕ) (h1 : 1468 ≤ i) (h2 : i < 1503) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_42.getD (i - 1468) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1485
    (Packed53.rangeSplit 1476
      (Packed53.rangeSplit 1472
        (Packed53.rangeSplit 1470
          (Packed53.rangeSplit 1469
            (Packed53.rangeOne case4Row_1468_ok)
            (Packed53.rangeOne case4Row_1469_ok))
          (Packed53.rangeSplit 1471
            (Packed53.rangeOne case4Row_1470_ok)
            (Packed53.rangeOne case4Row_1471_ok)))
        (Packed53.rangeSplit 1474
          (Packed53.rangeSplit 1473
            (Packed53.rangeOne case4Row_1472_ok)
            (Packed53.rangeOne case4Row_1473_ok))
          (Packed53.rangeSplit 1475
            (Packed53.rangeOne case4Row_1474_ok)
            (Packed53.rangeOne case4Row_1475_ok))))
      (Packed53.rangeSplit 1480
        (Packed53.rangeSplit 1478
          (Packed53.rangeSplit 1477
            (Packed53.rangeOne case4Row_1476_ok)
            (Packed53.rangeOne case4Row_1477_ok))
          (Packed53.rangeSplit 1479
            (Packed53.rangeOne case4Row_1478_ok)
            (Packed53.rangeOne case4Row_1479_ok)))
        (Packed53.rangeSplit 1482
          (Packed53.rangeSplit 1481
            (Packed53.rangeOne case4Row_1480_ok)
            (Packed53.rangeOne case4Row_1481_ok))
          (Packed53.rangeSplit 1483
            (Packed53.rangeOne case4Row_1482_ok)
            (Packed53.rangeSplit 1484
              (Packed53.rangeOne case4Row_1483_ok)
              (Packed53.rangeOne case4Row_1484_ok))))))
    (Packed53.rangeSplit 1494
      (Packed53.rangeSplit 1489
        (Packed53.rangeSplit 1487
          (Packed53.rangeSplit 1486
            (Packed53.rangeOne case4Row_1485_ok)
            (Packed53.rangeOne case4Row_1486_ok))
          (Packed53.rangeSplit 1488
            (Packed53.rangeOne case4Row_1487_ok)
            (Packed53.rangeOne case4Row_1488_ok)))
        (Packed53.rangeSplit 1491
          (Packed53.rangeSplit 1490
            (Packed53.rangeOne case4Row_1489_ok)
            (Packed53.rangeOne case4Row_1490_ok))
          (Packed53.rangeSplit 1492
            (Packed53.rangeOne case4Row_1491_ok)
            (Packed53.rangeSplit 1493
              (Packed53.rangeOne case4Row_1492_ok)
              (Packed53.rangeOne case4Row_1493_ok)))))
      (Packed53.rangeSplit 1498
        (Packed53.rangeSplit 1496
          (Packed53.rangeSplit 1495
            (Packed53.rangeOne case4Row_1494_ok)
            (Packed53.rangeOne case4Row_1495_ok))
          (Packed53.rangeSplit 1497
            (Packed53.rangeOne case4Row_1496_ok)
            (Packed53.rangeOne case4Row_1497_ok)))
        (Packed53.rangeSplit 1500
          (Packed53.rangeSplit 1499
            (Packed53.rangeOne case4Row_1498_ok)
            (Packed53.rangeOne case4Row_1499_ok))
          (Packed53.rangeSplit 1501
            (Packed53.rangeOne case4Row_1500_ok)
            (Packed53.rangeSplit 1502
              (Packed53.rangeOne case4Row_1501_ok)
              (Packed53.rangeOne case4Row_1502_ok)))))))

end Conjectures.Erdos.P931
