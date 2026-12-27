module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_1536 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1536_bind : case7MRow_1536 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1536_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1536 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1536_ok : checkLimbsB 32 4294967296 1009 1601 1536 0 (spComb 0 case7MRow_1536 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1537 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1537_bind : case7MRow_1537 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1537_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1537 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1537_ok : checkLimbsB 32 4294967296 1009 1601 1537 0 (spComb 0 case7MRow_1537 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1538 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1538_bind : case7MRow_1538 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1538_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1538 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1538_ok : checkLimbsB 32 4294967296 1009 1601 1538 0 (spComb 0 case7MRow_1538 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1539 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1539_bind : case7MRow_1539 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1539_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1539 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1539_ok : checkLimbsB 32 4294967296 1009 1601 1539 0 (spComb 0 case7MRow_1539 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1540 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1540_bind : case7MRow_1540 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1540_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1540 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1540_ok : checkLimbsB 32 4294967296 1009 1601 1540 0 (spComb 0 case7MRow_1540 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1541 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1541_bind : case7MRow_1541 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1541_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1541 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1541_ok : checkLimbsB 32 4294967296 1009 1601 1541 0 (spComb 0 case7MRow_1541 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1542 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1542_bind : case7MRow_1542 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1542_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1542 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1542_ok : checkLimbsB 32 4294967296 1009 1601 1542 0 (spComb 0 case7MRow_1542 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1543 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1543_bind : case7MRow_1543 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1543_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1543 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1543_ok : checkLimbsB 32 4294967296 1009 1601 1543 0 (spComb 0 case7MRow_1543 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1544 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1544_bind : case7MRow_1544 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1544_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1544 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1544_ok : checkLimbsB 32 4294967296 1009 1601 1544 0 (spComb 0 case7MRow_1544 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1545 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1545_bind : case7MRow_1545 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1545_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1545 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1545_ok : checkLimbsB 32 4294967296 1009 1601 1545 0 (spComb 0 case7MRow_1545 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1546 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1546_bind : case7MRow_1546 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1546_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1546 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1546_ok : checkLimbsB 32 4294967296 1009 1601 1546 0 (spComb 0 case7MRow_1546 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1547 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1547_bind : case7MRow_1547 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1547_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1547 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1547_ok : checkLimbsB 32 4294967296 1009 1601 1547 0 (spComb 0 case7MRow_1547 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1548 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1548_bind : case7MRow_1548 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1548_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1548 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1548_ok : checkLimbsB 32 4294967296 1009 1601 1548 0 (spComb 0 case7MRow_1548 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1549 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1549_bind : case7MRow_1549 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1549_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1549 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1549_ok : checkLimbsB 32 4294967296 1009 1601 1549 0 (spComb 0 case7MRow_1549 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1550 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1550_bind : case7MRow_1550 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1550_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1550 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1550_ok : checkLimbsB 32 4294967296 1009 1601 1550 0 (spComb 0 case7MRow_1550 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1551 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1551 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1551_bind : case7MRow_1551 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1551 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1551_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1551 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1551_ok : checkLimbsB 32 4294967296 1009 1601 1551 0 (spComb 0 case7MRow_1551 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1552 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1552 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1552_bind : case7MRow_1552 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1552 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1552_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1552 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1552_ok : checkLimbsB 32 4294967296 1009 1601 1552 0 (spComb 0 case7MRow_1552 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1553 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1553 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1553_bind : case7MRow_1553 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1553 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1553_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1553 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1553_ok : checkLimbsB 32 4294967296 1009 1601 1553 0 (spComb 0 case7MRow_1553 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1554 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1554 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1554_bind : case7MRow_1554 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1554 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1554_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1554 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1554_ok : checkLimbsB 32 4294967296 1009 1601 1554 0 (spComb 0 case7MRow_1554 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1555 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1555 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1555_bind : case7MRow_1555 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1555 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1555_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1555 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1555_ok : checkLimbsB 32 4294967296 1009 1601 1555 0 (spComb 0 case7MRow_1555 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1556 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1556 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1556_bind : case7MRow_1556 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1556 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1556_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1556 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1556_ok : checkLimbsB 32 4294967296 1009 1601 1556 0 (spComb 0 case7MRow_1556 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1557 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1557 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1557_bind : case7MRow_1557 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1557 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1557_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1557 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1557_ok : checkLimbsB 32 4294967296 1009 1601 1557 0 (spComb 0 case7MRow_1557 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1558 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1558 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1558_bind : case7MRow_1558 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1558 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1558_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1558 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1558_ok : checkLimbsB 32 4294967296 1009 1601 1558 0 (spComb 0 case7MRow_1558 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1559 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1559 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1559_bind : case7MRow_1559 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1559 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1559_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1559 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1559_ok : checkLimbsB 32 4294967296 1009 1601 1559 0 (spComb 0 case7MRow_1559 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1560 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1560 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1560_bind : case7MRow_1560 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1560 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1560_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1560 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1560_ok : checkLimbsB 32 4294967296 1009 1601 1560 0 (spComb 0 case7MRow_1560 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1561 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1561 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1561_bind : case7MRow_1561 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1561 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1561_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1561 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1561_ok : checkLimbsB 32 4294967296 1009 1601 1561 0 (spComb 0 case7MRow_1561 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1562 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1562 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1562_bind : case7MRow_1562 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1562 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1562_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1562 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1562_ok : checkLimbsB 32 4294967296 1009 1601 1562 0 (spComb 0 case7MRow_1562 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1563 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1563 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1563_bind : case7MRow_1563 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1563 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1563_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1563 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1563_ok : checkLimbsB 32 4294967296 1009 1601 1563 0 (spComb 0 case7MRow_1563 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1564 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1564 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1564_bind : case7MRow_1564 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1564 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1564_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1564 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1564_ok : checkLimbsB 32 4294967296 1009 1601 1564 0 (spComb 0 case7MRow_1564 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1565 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1565 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1565_bind : case7MRow_1565 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1565 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1565_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1565 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1565_ok : checkLimbsB 32 4294967296 1009 1601 1565 0 (spComb 0 case7MRow_1565 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1566 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1566 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1566_bind : case7MRow_1566 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1566 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1566_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1566 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1566_ok : checkLimbsB 32 4294967296 1009 1601 1566 0 (spComb 0 case7MRow_1566 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_45 : List (List ℕ) := [
  case7MRow_1536, case7MRow_1537, case7MRow_1538, case7MRow_1539, case7MRow_1540, case7MRow_1541, case7MRow_1542, case7MRow_1543,
  case7MRow_1544, case7MRow_1545, case7MRow_1546, case7MRow_1547, case7MRow_1548, case7MRow_1549, case7MRow_1550, case7MRow_1551,
  case7MRow_1552, case7MRow_1553, case7MRow_1554, case7MRow_1555, case7MRow_1556, case7MRow_1557, case7MRow_1558, case7MRow_1559,
  case7MRow_1560, case7MRow_1561, case7MRow_1562, case7MRow_1563, case7MRow_1564, case7MRow_1565, case7MRow_1566
]
theorem case7MRows_45_len : case7MRows_45.length = 31 := by simp only [case7MRows_45, List.length_cons, List.length_nil]

theorem case7NBound_c45 (i : ℕ) (h1 : 1536 ≤ i) (h2 : i < 1567) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1551
    (Packed53.rangeSplit 1543
      (Packed53.rangeSplit 1539
        (Packed53.rangeSplit 1537
          (Packed53.rangeOne case7NBound_1536_ok)
          (Packed53.rangeSplit 1538
            (Packed53.rangeOne case7NBound_1537_ok)
            (Packed53.rangeOne case7NBound_1538_ok)))
        (Packed53.rangeSplit 1541
          (Packed53.rangeSplit 1540
            (Packed53.rangeOne case7NBound_1539_ok)
            (Packed53.rangeOne case7NBound_1540_ok))
          (Packed53.rangeSplit 1542
            (Packed53.rangeOne case7NBound_1541_ok)
            (Packed53.rangeOne case7NBound_1542_ok))))
      (Packed53.rangeSplit 1547
        (Packed53.rangeSplit 1545
          (Packed53.rangeSplit 1544
            (Packed53.rangeOne case7NBound_1543_ok)
            (Packed53.rangeOne case7NBound_1544_ok))
          (Packed53.rangeSplit 1546
            (Packed53.rangeOne case7NBound_1545_ok)
            (Packed53.rangeOne case7NBound_1546_ok)))
        (Packed53.rangeSplit 1549
          (Packed53.rangeSplit 1548
            (Packed53.rangeOne case7NBound_1547_ok)
            (Packed53.rangeOne case7NBound_1548_ok))
          (Packed53.rangeSplit 1550
            (Packed53.rangeOne case7NBound_1549_ok)
            (Packed53.rangeOne case7NBound_1550_ok)))))
    (Packed53.rangeSplit 1559
      (Packed53.rangeSplit 1555
        (Packed53.rangeSplit 1553
          (Packed53.rangeSplit 1552
            (Packed53.rangeOne case7NBound_1551_ok)
            (Packed53.rangeOne case7NBound_1552_ok))
          (Packed53.rangeSplit 1554
            (Packed53.rangeOne case7NBound_1553_ok)
            (Packed53.rangeOne case7NBound_1554_ok)))
        (Packed53.rangeSplit 1557
          (Packed53.rangeSplit 1556
            (Packed53.rangeOne case7NBound_1555_ok)
            (Packed53.rangeOne case7NBound_1556_ok))
          (Packed53.rangeSplit 1558
            (Packed53.rangeOne case7NBound_1557_ok)
            (Packed53.rangeOne case7NBound_1558_ok))))
      (Packed53.rangeSplit 1563
        (Packed53.rangeSplit 1561
          (Packed53.rangeSplit 1560
            (Packed53.rangeOne case7NBound_1559_ok)
            (Packed53.rangeOne case7NBound_1560_ok))
          (Packed53.rangeSplit 1562
            (Packed53.rangeOne case7NBound_1561_ok)
            (Packed53.rangeOne case7NBound_1562_ok)))
        (Packed53.rangeSplit 1565
          (Packed53.rangeSplit 1564
            (Packed53.rangeOne case7NBound_1563_ok)
            (Packed53.rangeOne case7NBound_1564_ok))
          (Packed53.rangeSplit 1566
            (Packed53.rangeOne case7NBound_1565_ok)
            (Packed53.rangeOne case7NBound_1566_ok))))))

theorem case7MRow_bind_c45 (i : ℕ) (h1 : 1536 ≤ i) (h2 : i < 1567) :
    case7MRows_45.getD (i - 1536) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1551
    (Packed53.rangeSplit 1543
      (Packed53.rangeSplit 1539
        (Packed53.rangeSplit 1537
          (Packed53.rangeOne case7MRow_1536_bind)
          (Packed53.rangeSplit 1538
            (Packed53.rangeOne case7MRow_1537_bind)
            (Packed53.rangeOne case7MRow_1538_bind)))
        (Packed53.rangeSplit 1541
          (Packed53.rangeSplit 1540
            (Packed53.rangeOne case7MRow_1539_bind)
            (Packed53.rangeOne case7MRow_1540_bind))
          (Packed53.rangeSplit 1542
            (Packed53.rangeOne case7MRow_1541_bind)
            (Packed53.rangeOne case7MRow_1542_bind))))
      (Packed53.rangeSplit 1547
        (Packed53.rangeSplit 1545
          (Packed53.rangeSplit 1544
            (Packed53.rangeOne case7MRow_1543_bind)
            (Packed53.rangeOne case7MRow_1544_bind))
          (Packed53.rangeSplit 1546
            (Packed53.rangeOne case7MRow_1545_bind)
            (Packed53.rangeOne case7MRow_1546_bind)))
        (Packed53.rangeSplit 1549
          (Packed53.rangeSplit 1548
            (Packed53.rangeOne case7MRow_1547_bind)
            (Packed53.rangeOne case7MRow_1548_bind))
          (Packed53.rangeSplit 1550
            (Packed53.rangeOne case7MRow_1549_bind)
            (Packed53.rangeOne case7MRow_1550_bind)))))
    (Packed53.rangeSplit 1559
      (Packed53.rangeSplit 1555
        (Packed53.rangeSplit 1553
          (Packed53.rangeSplit 1552
            (Packed53.rangeOne case7MRow_1551_bind)
            (Packed53.rangeOne case7MRow_1552_bind))
          (Packed53.rangeSplit 1554
            (Packed53.rangeOne case7MRow_1553_bind)
            (Packed53.rangeOne case7MRow_1554_bind)))
        (Packed53.rangeSplit 1557
          (Packed53.rangeSplit 1556
            (Packed53.rangeOne case7MRow_1555_bind)
            (Packed53.rangeOne case7MRow_1556_bind))
          (Packed53.rangeSplit 1558
            (Packed53.rangeOne case7MRow_1557_bind)
            (Packed53.rangeOne case7MRow_1558_bind))))
      (Packed53.rangeSplit 1563
        (Packed53.rangeSplit 1561
          (Packed53.rangeSplit 1560
            (Packed53.rangeOne case7MRow_1559_bind)
            (Packed53.rangeOne case7MRow_1560_bind))
          (Packed53.rangeSplit 1562
            (Packed53.rangeOne case7MRow_1561_bind)
            (Packed53.rangeOne case7MRow_1562_bind)))
        (Packed53.rangeSplit 1565
          (Packed53.rangeSplit 1564
            (Packed53.rangeOne case7MRow_1563_bind)
            (Packed53.rangeOne case7MRow_1564_bind))
          (Packed53.rangeSplit 1566
            (Packed53.rangeOne case7MRow_1565_bind)
            (Packed53.rangeOne case7MRow_1566_bind))))))

theorem case7Row_ok_c45 (i : ℕ) (h1 : 1536 ≤ i) (h2 : i < 1567) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_45.getD (i - 1536) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1551
    (Packed53.rangeSplit 1543
      (Packed53.rangeSplit 1539
        (Packed53.rangeSplit 1537
          (Packed53.rangeOne case7Row_1536_ok)
          (Packed53.rangeSplit 1538
            (Packed53.rangeOne case7Row_1537_ok)
            (Packed53.rangeOne case7Row_1538_ok)))
        (Packed53.rangeSplit 1541
          (Packed53.rangeSplit 1540
            (Packed53.rangeOne case7Row_1539_ok)
            (Packed53.rangeOne case7Row_1540_ok))
          (Packed53.rangeSplit 1542
            (Packed53.rangeOne case7Row_1541_ok)
            (Packed53.rangeOne case7Row_1542_ok))))
      (Packed53.rangeSplit 1547
        (Packed53.rangeSplit 1545
          (Packed53.rangeSplit 1544
            (Packed53.rangeOne case7Row_1543_ok)
            (Packed53.rangeOne case7Row_1544_ok))
          (Packed53.rangeSplit 1546
            (Packed53.rangeOne case7Row_1545_ok)
            (Packed53.rangeOne case7Row_1546_ok)))
        (Packed53.rangeSplit 1549
          (Packed53.rangeSplit 1548
            (Packed53.rangeOne case7Row_1547_ok)
            (Packed53.rangeOne case7Row_1548_ok))
          (Packed53.rangeSplit 1550
            (Packed53.rangeOne case7Row_1549_ok)
            (Packed53.rangeOne case7Row_1550_ok)))))
    (Packed53.rangeSplit 1559
      (Packed53.rangeSplit 1555
        (Packed53.rangeSplit 1553
          (Packed53.rangeSplit 1552
            (Packed53.rangeOne case7Row_1551_ok)
            (Packed53.rangeOne case7Row_1552_ok))
          (Packed53.rangeSplit 1554
            (Packed53.rangeOne case7Row_1553_ok)
            (Packed53.rangeOne case7Row_1554_ok)))
        (Packed53.rangeSplit 1557
          (Packed53.rangeSplit 1556
            (Packed53.rangeOne case7Row_1555_ok)
            (Packed53.rangeOne case7Row_1556_ok))
          (Packed53.rangeSplit 1558
            (Packed53.rangeOne case7Row_1557_ok)
            (Packed53.rangeOne case7Row_1558_ok))))
      (Packed53.rangeSplit 1563
        (Packed53.rangeSplit 1561
          (Packed53.rangeSplit 1560
            (Packed53.rangeOne case7Row_1559_ok)
            (Packed53.rangeOne case7Row_1560_ok))
          (Packed53.rangeSplit 1562
            (Packed53.rangeOne case7Row_1561_ok)
            (Packed53.rangeOne case7Row_1562_ok)))
        (Packed53.rangeSplit 1565
          (Packed53.rangeSplit 1564
            (Packed53.rangeOne case7Row_1563_ok)
            (Packed53.rangeOne case7Row_1564_ok))
          (Packed53.rangeSplit 1566
            (Packed53.rangeOne case7Row_1565_ok)
            (Packed53.rangeOne case7Row_1566_ok))))))

end Conjectures.Erdos.P931
