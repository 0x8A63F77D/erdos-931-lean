module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_1472 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1472_bind : case7MRow_1472 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1472 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1472_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1472 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1472_ok : checkLimbsB 32 4294967296 1009 1601 1472 0 (spComb 0 case7MRow_1472 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1473 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1473_bind : case7MRow_1473 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1473 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1473_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1473 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1473_ok : checkLimbsB 32 4294967296 1009 1601 1473 0 (spComb 0 case7MRow_1473 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1474 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1474_bind : case7MRow_1474 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1474 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1474_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1474 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1474_ok : checkLimbsB 32 4294967296 1009 1601 1474 0 (spComb 0 case7MRow_1474 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1475 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1475_bind : case7MRow_1475 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1475 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1475_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1475 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1475_ok : checkLimbsB 32 4294967296 1009 1601 1475 0 (spComb 0 case7MRow_1475 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1476 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1476_bind : case7MRow_1476 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1476 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1476_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1476 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1476_ok : checkLimbsB 32 4294967296 1009 1601 1476 0 (spComb 0 case7MRow_1476 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1477 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1477_bind : case7MRow_1477 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1477 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1477_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1477 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1477_ok : checkLimbsB 32 4294967296 1009 1601 1477 0 (spComb 0 case7MRow_1477 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1478 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1478_bind : case7MRow_1478 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1478 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1478_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1478 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1478_ok : checkLimbsB 32 4294967296 1009 1601 1478 0 (spComb 0 case7MRow_1478 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1479 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1479_bind : case7MRow_1479 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1479 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1479_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1479 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1479_ok : checkLimbsB 32 4294967296 1009 1601 1479 0 (spComb 0 case7MRow_1479 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1480 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1480_bind : case7MRow_1480 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1480 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1480_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1480 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1480_ok : checkLimbsB 32 4294967296 1009 1601 1480 0 (spComb 0 case7MRow_1480 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1481 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1481_bind : case7MRow_1481 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1481_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1481 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1481_ok : checkLimbsB 32 4294967296 1009 1601 1481 0 (spComb 0 case7MRow_1481 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1482 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1482_bind : case7MRow_1482 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1482_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1482 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1482_ok : checkLimbsB 32 4294967296 1009 1601 1482 0 (spComb 0 case7MRow_1482 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1483 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1483_bind : case7MRow_1483 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1483_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1483 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1483_ok : checkLimbsB 32 4294967296 1009 1601 1483 0 (spComb 0 case7MRow_1483 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1484 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1484_bind : case7MRow_1484 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1484_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1484 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1484_ok : checkLimbsB 32 4294967296 1009 1601 1484 0 (spComb 0 case7MRow_1484 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1485 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1485_bind : case7MRow_1485 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1485_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1485 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1485_ok : checkLimbsB 32 4294967296 1009 1601 1485 0 (spComb 0 case7MRow_1485 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1486 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1486_bind : case7MRow_1486 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1486_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1486 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1486_ok : checkLimbsB 32 4294967296 1009 1601 1486 0 (spComb 0 case7MRow_1486 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1487 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1487_bind : case7MRow_1487 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1487_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1487 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1487_ok : checkLimbsB 32 4294967296 1009 1601 1487 0 (spComb 0 case7MRow_1487 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1488 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1488_bind : case7MRow_1488 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1488_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1488 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1488_ok : checkLimbsB 32 4294967296 1009 1601 1488 0 (spComb 0 case7MRow_1488 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1489 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1489_bind : case7MRow_1489 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1489_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1489 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1489_ok : checkLimbsB 32 4294967296 1009 1601 1489 0 (spComb 0 case7MRow_1489 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1490 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1490_bind : case7MRow_1490 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1490_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1490 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1490_ok : checkLimbsB 32 4294967296 1009 1601 1490 0 (spComb 0 case7MRow_1490 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1491 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1491_bind : case7MRow_1491 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1491_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1491 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1491_ok : checkLimbsB 32 4294967296 1009 1601 1491 0 (spComb 0 case7MRow_1491 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1492 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1492_bind : case7MRow_1492 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1492_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1492 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1492_ok : checkLimbsB 32 4294967296 1009 1601 1492 0 (spComb 0 case7MRow_1492 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1493 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1493_bind : case7MRow_1493 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1493_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1493 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1493_ok : checkLimbsB 32 4294967296 1009 1601 1493 0 (spComb 0 case7MRow_1493 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1494 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1494_bind : case7MRow_1494 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1494_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1494 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1494_ok : checkLimbsB 32 4294967296 1009 1601 1494 0 (spComb 0 case7MRow_1494 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1495 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1495_bind : case7MRow_1495 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1495_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1495 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1495_ok : checkLimbsB 32 4294967296 1009 1601 1495 0 (spComb 0 case7MRow_1495 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1496 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1496_bind : case7MRow_1496 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1496_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1496 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1496_ok : checkLimbsB 32 4294967296 1009 1601 1496 0 (spComb 0 case7MRow_1496 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1497 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1497_bind : case7MRow_1497 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1497_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1497 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1497_ok : checkLimbsB 32 4294967296 1009 1601 1497 0 (spComb 0 case7MRow_1497 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1498 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1498_bind : case7MRow_1498 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1498_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1498 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1498_ok : checkLimbsB 32 4294967296 1009 1601 1498 0 (spComb 0 case7MRow_1498 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1499 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1499_bind : case7MRow_1499 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1499_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1499 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1499_ok : checkLimbsB 32 4294967296 1009 1601 1499 0 (spComb 0 case7MRow_1499 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1500 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1500_bind : case7MRow_1500 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1500_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1500 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1500_ok : checkLimbsB 32 4294967296 1009 1601 1500 0 (spComb 0 case7MRow_1500 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1501 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1501_bind : case7MRow_1501 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1501_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1501 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1501_ok : checkLimbsB 32 4294967296 1009 1601 1501 0 (spComb 0 case7MRow_1501 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1502 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1502_bind : case7MRow_1502 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1502_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1502 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1502_ok : checkLimbsB 32 4294967296 1009 1601 1502 0 (spComb 0 case7MRow_1502 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1503 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1503_bind : case7MRow_1503 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1503_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1503 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1503_ok : checkLimbsB 32 4294967296 1009 1601 1503 0 (spComb 0 case7MRow_1503 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1504 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1504_bind : case7MRow_1504 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1504_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1504 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1504_ok : checkLimbsB 32 4294967296 1009 1601 1504 0 (spComb 0 case7MRow_1504 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_43 : List (List ℕ) := [
  case7MRow_1472, case7MRow_1473, case7MRow_1474, case7MRow_1475, case7MRow_1476, case7MRow_1477, case7MRow_1478, case7MRow_1479,
  case7MRow_1480, case7MRow_1481, case7MRow_1482, case7MRow_1483, case7MRow_1484, case7MRow_1485, case7MRow_1486, case7MRow_1487,
  case7MRow_1488, case7MRow_1489, case7MRow_1490, case7MRow_1491, case7MRow_1492, case7MRow_1493, case7MRow_1494, case7MRow_1495,
  case7MRow_1496, case7MRow_1497, case7MRow_1498, case7MRow_1499, case7MRow_1500, case7MRow_1501, case7MRow_1502, case7MRow_1503,
  case7MRow_1504
]
theorem case7MRows_43_len : case7MRows_43.length = 33 := by simp only [case7MRows_43, List.length_cons, List.length_nil]

theorem case7NBound_c43 (i : ℕ) (h1 : 1472 ≤ i) (h2 : i < 1505) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1488
    (Packed53.rangeSplit 1480
      (Packed53.rangeSplit 1476
        (Packed53.rangeSplit 1474
          (Packed53.rangeSplit 1473
            (Packed53.rangeOne case7NBound_1472_ok)
            (Packed53.rangeOne case7NBound_1473_ok))
          (Packed53.rangeSplit 1475
            (Packed53.rangeOne case7NBound_1474_ok)
            (Packed53.rangeOne case7NBound_1475_ok)))
        (Packed53.rangeSplit 1478
          (Packed53.rangeSplit 1477
            (Packed53.rangeOne case7NBound_1476_ok)
            (Packed53.rangeOne case7NBound_1477_ok))
          (Packed53.rangeSplit 1479
            (Packed53.rangeOne case7NBound_1478_ok)
            (Packed53.rangeOne case7NBound_1479_ok))))
      (Packed53.rangeSplit 1484
        (Packed53.rangeSplit 1482
          (Packed53.rangeSplit 1481
            (Packed53.rangeOne case7NBound_1480_ok)
            (Packed53.rangeOne case7NBound_1481_ok))
          (Packed53.rangeSplit 1483
            (Packed53.rangeOne case7NBound_1482_ok)
            (Packed53.rangeOne case7NBound_1483_ok)))
        (Packed53.rangeSplit 1486
          (Packed53.rangeSplit 1485
            (Packed53.rangeOne case7NBound_1484_ok)
            (Packed53.rangeOne case7NBound_1485_ok))
          (Packed53.rangeSplit 1487
            (Packed53.rangeOne case7NBound_1486_ok)
            (Packed53.rangeOne case7NBound_1487_ok)))))
    (Packed53.rangeSplit 1496
      (Packed53.rangeSplit 1492
        (Packed53.rangeSplit 1490
          (Packed53.rangeSplit 1489
            (Packed53.rangeOne case7NBound_1488_ok)
            (Packed53.rangeOne case7NBound_1489_ok))
          (Packed53.rangeSplit 1491
            (Packed53.rangeOne case7NBound_1490_ok)
            (Packed53.rangeOne case7NBound_1491_ok)))
        (Packed53.rangeSplit 1494
          (Packed53.rangeSplit 1493
            (Packed53.rangeOne case7NBound_1492_ok)
            (Packed53.rangeOne case7NBound_1493_ok))
          (Packed53.rangeSplit 1495
            (Packed53.rangeOne case7NBound_1494_ok)
            (Packed53.rangeOne case7NBound_1495_ok))))
      (Packed53.rangeSplit 1500
        (Packed53.rangeSplit 1498
          (Packed53.rangeSplit 1497
            (Packed53.rangeOne case7NBound_1496_ok)
            (Packed53.rangeOne case7NBound_1497_ok))
          (Packed53.rangeSplit 1499
            (Packed53.rangeOne case7NBound_1498_ok)
            (Packed53.rangeOne case7NBound_1499_ok)))
        (Packed53.rangeSplit 1502
          (Packed53.rangeSplit 1501
            (Packed53.rangeOne case7NBound_1500_ok)
            (Packed53.rangeOne case7NBound_1501_ok))
          (Packed53.rangeSplit 1503
            (Packed53.rangeOne case7NBound_1502_ok)
            (Packed53.rangeSplit 1504
              (Packed53.rangeOne case7NBound_1503_ok)
              (Packed53.rangeOne case7NBound_1504_ok)))))))

theorem case7MRow_bind_c43 (i : ℕ) (h1 : 1472 ≤ i) (h2 : i < 1505) :
    case7MRows_43.getD (i - 1472) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1488
    (Packed53.rangeSplit 1480
      (Packed53.rangeSplit 1476
        (Packed53.rangeSplit 1474
          (Packed53.rangeSplit 1473
            (Packed53.rangeOne case7MRow_1472_bind)
            (Packed53.rangeOne case7MRow_1473_bind))
          (Packed53.rangeSplit 1475
            (Packed53.rangeOne case7MRow_1474_bind)
            (Packed53.rangeOne case7MRow_1475_bind)))
        (Packed53.rangeSplit 1478
          (Packed53.rangeSplit 1477
            (Packed53.rangeOne case7MRow_1476_bind)
            (Packed53.rangeOne case7MRow_1477_bind))
          (Packed53.rangeSplit 1479
            (Packed53.rangeOne case7MRow_1478_bind)
            (Packed53.rangeOne case7MRow_1479_bind))))
      (Packed53.rangeSplit 1484
        (Packed53.rangeSplit 1482
          (Packed53.rangeSplit 1481
            (Packed53.rangeOne case7MRow_1480_bind)
            (Packed53.rangeOne case7MRow_1481_bind))
          (Packed53.rangeSplit 1483
            (Packed53.rangeOne case7MRow_1482_bind)
            (Packed53.rangeOne case7MRow_1483_bind)))
        (Packed53.rangeSplit 1486
          (Packed53.rangeSplit 1485
            (Packed53.rangeOne case7MRow_1484_bind)
            (Packed53.rangeOne case7MRow_1485_bind))
          (Packed53.rangeSplit 1487
            (Packed53.rangeOne case7MRow_1486_bind)
            (Packed53.rangeOne case7MRow_1487_bind)))))
    (Packed53.rangeSplit 1496
      (Packed53.rangeSplit 1492
        (Packed53.rangeSplit 1490
          (Packed53.rangeSplit 1489
            (Packed53.rangeOne case7MRow_1488_bind)
            (Packed53.rangeOne case7MRow_1489_bind))
          (Packed53.rangeSplit 1491
            (Packed53.rangeOne case7MRow_1490_bind)
            (Packed53.rangeOne case7MRow_1491_bind)))
        (Packed53.rangeSplit 1494
          (Packed53.rangeSplit 1493
            (Packed53.rangeOne case7MRow_1492_bind)
            (Packed53.rangeOne case7MRow_1493_bind))
          (Packed53.rangeSplit 1495
            (Packed53.rangeOne case7MRow_1494_bind)
            (Packed53.rangeOne case7MRow_1495_bind))))
      (Packed53.rangeSplit 1500
        (Packed53.rangeSplit 1498
          (Packed53.rangeSplit 1497
            (Packed53.rangeOne case7MRow_1496_bind)
            (Packed53.rangeOne case7MRow_1497_bind))
          (Packed53.rangeSplit 1499
            (Packed53.rangeOne case7MRow_1498_bind)
            (Packed53.rangeOne case7MRow_1499_bind)))
        (Packed53.rangeSplit 1502
          (Packed53.rangeSplit 1501
            (Packed53.rangeOne case7MRow_1500_bind)
            (Packed53.rangeOne case7MRow_1501_bind))
          (Packed53.rangeSplit 1503
            (Packed53.rangeOne case7MRow_1502_bind)
            (Packed53.rangeSplit 1504
              (Packed53.rangeOne case7MRow_1503_bind)
              (Packed53.rangeOne case7MRow_1504_bind)))))))

theorem case7Row_ok_c43 (i : ℕ) (h1 : 1472 ≤ i) (h2 : i < 1505) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_43.getD (i - 1472) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1488
    (Packed53.rangeSplit 1480
      (Packed53.rangeSplit 1476
        (Packed53.rangeSplit 1474
          (Packed53.rangeSplit 1473
            (Packed53.rangeOne case7Row_1472_ok)
            (Packed53.rangeOne case7Row_1473_ok))
          (Packed53.rangeSplit 1475
            (Packed53.rangeOne case7Row_1474_ok)
            (Packed53.rangeOne case7Row_1475_ok)))
        (Packed53.rangeSplit 1478
          (Packed53.rangeSplit 1477
            (Packed53.rangeOne case7Row_1476_ok)
            (Packed53.rangeOne case7Row_1477_ok))
          (Packed53.rangeSplit 1479
            (Packed53.rangeOne case7Row_1478_ok)
            (Packed53.rangeOne case7Row_1479_ok))))
      (Packed53.rangeSplit 1484
        (Packed53.rangeSplit 1482
          (Packed53.rangeSplit 1481
            (Packed53.rangeOne case7Row_1480_ok)
            (Packed53.rangeOne case7Row_1481_ok))
          (Packed53.rangeSplit 1483
            (Packed53.rangeOne case7Row_1482_ok)
            (Packed53.rangeOne case7Row_1483_ok)))
        (Packed53.rangeSplit 1486
          (Packed53.rangeSplit 1485
            (Packed53.rangeOne case7Row_1484_ok)
            (Packed53.rangeOne case7Row_1485_ok))
          (Packed53.rangeSplit 1487
            (Packed53.rangeOne case7Row_1486_ok)
            (Packed53.rangeOne case7Row_1487_ok)))))
    (Packed53.rangeSplit 1496
      (Packed53.rangeSplit 1492
        (Packed53.rangeSplit 1490
          (Packed53.rangeSplit 1489
            (Packed53.rangeOne case7Row_1488_ok)
            (Packed53.rangeOne case7Row_1489_ok))
          (Packed53.rangeSplit 1491
            (Packed53.rangeOne case7Row_1490_ok)
            (Packed53.rangeOne case7Row_1491_ok)))
        (Packed53.rangeSplit 1494
          (Packed53.rangeSplit 1493
            (Packed53.rangeOne case7Row_1492_ok)
            (Packed53.rangeOne case7Row_1493_ok))
          (Packed53.rangeSplit 1495
            (Packed53.rangeOne case7Row_1494_ok)
            (Packed53.rangeOne case7Row_1495_ok))))
      (Packed53.rangeSplit 1500
        (Packed53.rangeSplit 1498
          (Packed53.rangeSplit 1497
            (Packed53.rangeOne case7Row_1496_ok)
            (Packed53.rangeOne case7Row_1497_ok))
          (Packed53.rangeSplit 1499
            (Packed53.rangeOne case7Row_1498_ok)
            (Packed53.rangeOne case7Row_1499_ok)))
        (Packed53.rangeSplit 1502
          (Packed53.rangeSplit 1501
            (Packed53.rangeOne case7Row_1500_ok)
            (Packed53.rangeOne case7Row_1501_ok))
          (Packed53.rangeSplit 1503
            (Packed53.rangeOne case7Row_1502_ok)
            (Packed53.rangeSplit 1504
              (Packed53.rangeOne case7Row_1503_ok)
              (Packed53.rangeOne case7Row_1504_ok)))))))

end Conjectures.Erdos.P931
