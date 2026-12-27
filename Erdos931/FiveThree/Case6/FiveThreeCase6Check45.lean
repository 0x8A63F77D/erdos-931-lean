module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_1542 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1542_bind : case6MRow_1542 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1542_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1542 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1542_ok : checkLimbsB 32 4294967296 1009 1601 1542 0 (spComb 0 case6MRow_1542 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1543 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1543_bind : case6MRow_1543 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1543_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1543 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1543_ok : checkLimbsB 32 4294967296 1009 1601 1543 0 (spComb 0 case6MRow_1543 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1544 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1544_bind : case6MRow_1544 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1544_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1544 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1544_ok : checkLimbsB 32 4294967296 1009 1601 1544 0 (spComb 0 case6MRow_1544 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1545 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1545_bind : case6MRow_1545 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1545_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1545 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1545_ok : checkLimbsB 32 4294967296 1009 1601 1545 0 (spComb 0 case6MRow_1545 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1546 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1546_bind : case6MRow_1546 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1546_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1546 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1546_ok : checkLimbsB 32 4294967296 1009 1601 1546 0 (spComb 0 case6MRow_1546 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1547 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1547_bind : case6MRow_1547 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1547_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1547 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1547_ok : checkLimbsB 32 4294967296 1009 1601 1547 0 (spComb 0 case6MRow_1547 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1548 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1548_bind : case6MRow_1548 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1548_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1548 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1548_ok : checkLimbsB 32 4294967296 1009 1601 1548 0 (spComb 0 case6MRow_1548 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1549 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1549_bind : case6MRow_1549 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1549_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1549 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1549_ok : checkLimbsB 32 4294967296 1009 1601 1549 0 (spComb 0 case6MRow_1549 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1550 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1550_bind : case6MRow_1550 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1550_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1550 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1550_ok : checkLimbsB 32 4294967296 1009 1601 1550 0 (spComb 0 case6MRow_1550 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1551 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1551 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1551_bind : case6MRow_1551 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1551 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1551_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1551 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1551_ok : checkLimbsB 32 4294967296 1009 1601 1551 0 (spComb 0 case6MRow_1551 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1552 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1552 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1552_bind : case6MRow_1552 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1552 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1552_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1552 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1552_ok : checkLimbsB 32 4294967296 1009 1601 1552 0 (spComb 0 case6MRow_1552 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1553 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1553 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1553_bind : case6MRow_1553 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1553 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1553_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1553 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1553_ok : checkLimbsB 32 4294967296 1009 1601 1553 0 (spComb 0 case6MRow_1553 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1554 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1554 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1554_bind : case6MRow_1554 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1554 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1554_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1554 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1554_ok : checkLimbsB 32 4294967296 1009 1601 1554 0 (spComb 0 case6MRow_1554 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1555 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1555 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1555_bind : case6MRow_1555 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1555 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1555_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1555 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1555_ok : checkLimbsB 32 4294967296 1009 1601 1555 0 (spComb 0 case6MRow_1555 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1556 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1556 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1556_bind : case6MRow_1556 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1556 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1556_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1556 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1556_ok : checkLimbsB 32 4294967296 1009 1601 1556 0 (spComb 0 case6MRow_1556 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1557 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1557 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1557_bind : case6MRow_1557 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1557 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1557_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1557 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1557_ok : checkLimbsB 32 4294967296 1009 1601 1557 0 (spComb 0 case6MRow_1557 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1558 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1558 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1558_bind : case6MRow_1558 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1558 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1558_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1558 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1558_ok : checkLimbsB 32 4294967296 1009 1601 1558 0 (spComb 0 case6MRow_1558 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1559 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1559 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1559_bind : case6MRow_1559 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1559 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1559_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1559 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1559_ok : checkLimbsB 32 4294967296 1009 1601 1559 0 (spComb 0 case6MRow_1559 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1560 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1560 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1560_bind : case6MRow_1560 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1560 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1560_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1560 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1560_ok : checkLimbsB 32 4294967296 1009 1601 1560 0 (spComb 0 case6MRow_1560 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1561 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1561 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1561_bind : case6MRow_1561 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1561 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1561_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1561 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1561_ok : checkLimbsB 32 4294967296 1009 1601 1561 0 (spComb 0 case6MRow_1561 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1562 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1562 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1562_bind : case6MRow_1562 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1562 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1562_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1562 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1562_ok : checkLimbsB 32 4294967296 1009 1601 1562 0 (spComb 0 case6MRow_1562 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1563 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1563 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1563_bind : case6MRow_1563 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1563 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1563_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1563 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1563_ok : checkLimbsB 32 4294967296 1009 1601 1563 0 (spComb 0 case6MRow_1563 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1564 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1564 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1564_bind : case6MRow_1564 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1564 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1564_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1564 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1564_ok : checkLimbsB 32 4294967296 1009 1601 1564 0 (spComb 0 case6MRow_1564 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1565 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1565 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1565_bind : case6MRow_1565 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1565 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1565_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1565 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1565_ok : checkLimbsB 32 4294967296 1009 1601 1565 0 (spComb 0 case6MRow_1565 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1566 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1566 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1566_bind : case6MRow_1566 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1566 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1566_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1566 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1566_ok : checkLimbsB 32 4294967296 1009 1601 1566 0 (spComb 0 case6MRow_1566 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1567 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1567 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1567_bind : case6MRow_1567 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1567 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1567_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1567 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1567_ok : checkLimbsB 32 4294967296 1009 1601 1567 0 (spComb 0 case6MRow_1567 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1568 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1568 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1568_bind : case6MRow_1568 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1568 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1568_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1568 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1568_ok : checkLimbsB 32 4294967296 1009 1601 1568 0 (spComb 0 case6MRow_1568 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1569 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1569 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1569_bind : case6MRow_1569 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1569 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1569_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1569 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1569_ok : checkLimbsB 32 4294967296 1009 1601 1569 0 (spComb 0 case6MRow_1569 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1570 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1570 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1570_bind : case6MRow_1570 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1570 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1570_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1570 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1570_ok : checkLimbsB 32 4294967296 1009 1601 1570 0 (spComb 0 case6MRow_1570 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1571 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1571 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1571_bind : case6MRow_1571 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1571 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1571_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1571 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1571_ok : checkLimbsB 32 4294967296 1009 1601 1571 0 (spComb 0 case6MRow_1571 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1572 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1572_bind : case6MRow_1572 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1572_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1572 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1572_ok : checkLimbsB 32 4294967296 1009 1601 1572 0 (spComb 0 case6MRow_1572 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_45 : List (List ℕ) := [
  case6MRow_1542, case6MRow_1543, case6MRow_1544, case6MRow_1545, case6MRow_1546, case6MRow_1547, case6MRow_1548, case6MRow_1549,
  case6MRow_1550, case6MRow_1551, case6MRow_1552, case6MRow_1553, case6MRow_1554, case6MRow_1555, case6MRow_1556, case6MRow_1557,
  case6MRow_1558, case6MRow_1559, case6MRow_1560, case6MRow_1561, case6MRow_1562, case6MRow_1563, case6MRow_1564, case6MRow_1565,
  case6MRow_1566, case6MRow_1567, case6MRow_1568, case6MRow_1569, case6MRow_1570, case6MRow_1571, case6MRow_1572
]
theorem case6MRows_45_len : case6MRows_45.length = 31 := by simp only [case6MRows_45, List.length_cons, List.length_nil]

theorem case6NBound_c45 (i : ℕ) (h1 : 1542 ≤ i) (h2 : i < 1573) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1557
    (Packed53.rangeSplit 1549
      (Packed53.rangeSplit 1545
        (Packed53.rangeSplit 1543
          (Packed53.rangeOne case6NBound_1542_ok)
          (Packed53.rangeSplit 1544
            (Packed53.rangeOne case6NBound_1543_ok)
            (Packed53.rangeOne case6NBound_1544_ok)))
        (Packed53.rangeSplit 1547
          (Packed53.rangeSplit 1546
            (Packed53.rangeOne case6NBound_1545_ok)
            (Packed53.rangeOne case6NBound_1546_ok))
          (Packed53.rangeSplit 1548
            (Packed53.rangeOne case6NBound_1547_ok)
            (Packed53.rangeOne case6NBound_1548_ok))))
      (Packed53.rangeSplit 1553
        (Packed53.rangeSplit 1551
          (Packed53.rangeSplit 1550
            (Packed53.rangeOne case6NBound_1549_ok)
            (Packed53.rangeOne case6NBound_1550_ok))
          (Packed53.rangeSplit 1552
            (Packed53.rangeOne case6NBound_1551_ok)
            (Packed53.rangeOne case6NBound_1552_ok)))
        (Packed53.rangeSplit 1555
          (Packed53.rangeSplit 1554
            (Packed53.rangeOne case6NBound_1553_ok)
            (Packed53.rangeOne case6NBound_1554_ok))
          (Packed53.rangeSplit 1556
            (Packed53.rangeOne case6NBound_1555_ok)
            (Packed53.rangeOne case6NBound_1556_ok)))))
    (Packed53.rangeSplit 1565
      (Packed53.rangeSplit 1561
        (Packed53.rangeSplit 1559
          (Packed53.rangeSplit 1558
            (Packed53.rangeOne case6NBound_1557_ok)
            (Packed53.rangeOne case6NBound_1558_ok))
          (Packed53.rangeSplit 1560
            (Packed53.rangeOne case6NBound_1559_ok)
            (Packed53.rangeOne case6NBound_1560_ok)))
        (Packed53.rangeSplit 1563
          (Packed53.rangeSplit 1562
            (Packed53.rangeOne case6NBound_1561_ok)
            (Packed53.rangeOne case6NBound_1562_ok))
          (Packed53.rangeSplit 1564
            (Packed53.rangeOne case6NBound_1563_ok)
            (Packed53.rangeOne case6NBound_1564_ok))))
      (Packed53.rangeSplit 1569
        (Packed53.rangeSplit 1567
          (Packed53.rangeSplit 1566
            (Packed53.rangeOne case6NBound_1565_ok)
            (Packed53.rangeOne case6NBound_1566_ok))
          (Packed53.rangeSplit 1568
            (Packed53.rangeOne case6NBound_1567_ok)
            (Packed53.rangeOne case6NBound_1568_ok)))
        (Packed53.rangeSplit 1571
          (Packed53.rangeSplit 1570
            (Packed53.rangeOne case6NBound_1569_ok)
            (Packed53.rangeOne case6NBound_1570_ok))
          (Packed53.rangeSplit 1572
            (Packed53.rangeOne case6NBound_1571_ok)
            (Packed53.rangeOne case6NBound_1572_ok))))))

theorem case6MRow_bind_c45 (i : ℕ) (h1 : 1542 ≤ i) (h2 : i < 1573) :
    case6MRows_45.getD (i - 1542) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1557
    (Packed53.rangeSplit 1549
      (Packed53.rangeSplit 1545
        (Packed53.rangeSplit 1543
          (Packed53.rangeOne case6MRow_1542_bind)
          (Packed53.rangeSplit 1544
            (Packed53.rangeOne case6MRow_1543_bind)
            (Packed53.rangeOne case6MRow_1544_bind)))
        (Packed53.rangeSplit 1547
          (Packed53.rangeSplit 1546
            (Packed53.rangeOne case6MRow_1545_bind)
            (Packed53.rangeOne case6MRow_1546_bind))
          (Packed53.rangeSplit 1548
            (Packed53.rangeOne case6MRow_1547_bind)
            (Packed53.rangeOne case6MRow_1548_bind))))
      (Packed53.rangeSplit 1553
        (Packed53.rangeSplit 1551
          (Packed53.rangeSplit 1550
            (Packed53.rangeOne case6MRow_1549_bind)
            (Packed53.rangeOne case6MRow_1550_bind))
          (Packed53.rangeSplit 1552
            (Packed53.rangeOne case6MRow_1551_bind)
            (Packed53.rangeOne case6MRow_1552_bind)))
        (Packed53.rangeSplit 1555
          (Packed53.rangeSplit 1554
            (Packed53.rangeOne case6MRow_1553_bind)
            (Packed53.rangeOne case6MRow_1554_bind))
          (Packed53.rangeSplit 1556
            (Packed53.rangeOne case6MRow_1555_bind)
            (Packed53.rangeOne case6MRow_1556_bind)))))
    (Packed53.rangeSplit 1565
      (Packed53.rangeSplit 1561
        (Packed53.rangeSplit 1559
          (Packed53.rangeSplit 1558
            (Packed53.rangeOne case6MRow_1557_bind)
            (Packed53.rangeOne case6MRow_1558_bind))
          (Packed53.rangeSplit 1560
            (Packed53.rangeOne case6MRow_1559_bind)
            (Packed53.rangeOne case6MRow_1560_bind)))
        (Packed53.rangeSplit 1563
          (Packed53.rangeSplit 1562
            (Packed53.rangeOne case6MRow_1561_bind)
            (Packed53.rangeOne case6MRow_1562_bind))
          (Packed53.rangeSplit 1564
            (Packed53.rangeOne case6MRow_1563_bind)
            (Packed53.rangeOne case6MRow_1564_bind))))
      (Packed53.rangeSplit 1569
        (Packed53.rangeSplit 1567
          (Packed53.rangeSplit 1566
            (Packed53.rangeOne case6MRow_1565_bind)
            (Packed53.rangeOne case6MRow_1566_bind))
          (Packed53.rangeSplit 1568
            (Packed53.rangeOne case6MRow_1567_bind)
            (Packed53.rangeOne case6MRow_1568_bind)))
        (Packed53.rangeSplit 1571
          (Packed53.rangeSplit 1570
            (Packed53.rangeOne case6MRow_1569_bind)
            (Packed53.rangeOne case6MRow_1570_bind))
          (Packed53.rangeSplit 1572
            (Packed53.rangeOne case6MRow_1571_bind)
            (Packed53.rangeOne case6MRow_1572_bind))))))

theorem case6Row_ok_c45 (i : ℕ) (h1 : 1542 ≤ i) (h2 : i < 1573) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_45.getD (i - 1542) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1557
    (Packed53.rangeSplit 1549
      (Packed53.rangeSplit 1545
        (Packed53.rangeSplit 1543
          (Packed53.rangeOne case6Row_1542_ok)
          (Packed53.rangeSplit 1544
            (Packed53.rangeOne case6Row_1543_ok)
            (Packed53.rangeOne case6Row_1544_ok)))
        (Packed53.rangeSplit 1547
          (Packed53.rangeSplit 1546
            (Packed53.rangeOne case6Row_1545_ok)
            (Packed53.rangeOne case6Row_1546_ok))
          (Packed53.rangeSplit 1548
            (Packed53.rangeOne case6Row_1547_ok)
            (Packed53.rangeOne case6Row_1548_ok))))
      (Packed53.rangeSplit 1553
        (Packed53.rangeSplit 1551
          (Packed53.rangeSplit 1550
            (Packed53.rangeOne case6Row_1549_ok)
            (Packed53.rangeOne case6Row_1550_ok))
          (Packed53.rangeSplit 1552
            (Packed53.rangeOne case6Row_1551_ok)
            (Packed53.rangeOne case6Row_1552_ok)))
        (Packed53.rangeSplit 1555
          (Packed53.rangeSplit 1554
            (Packed53.rangeOne case6Row_1553_ok)
            (Packed53.rangeOne case6Row_1554_ok))
          (Packed53.rangeSplit 1556
            (Packed53.rangeOne case6Row_1555_ok)
            (Packed53.rangeOne case6Row_1556_ok)))))
    (Packed53.rangeSplit 1565
      (Packed53.rangeSplit 1561
        (Packed53.rangeSplit 1559
          (Packed53.rangeSplit 1558
            (Packed53.rangeOne case6Row_1557_ok)
            (Packed53.rangeOne case6Row_1558_ok))
          (Packed53.rangeSplit 1560
            (Packed53.rangeOne case6Row_1559_ok)
            (Packed53.rangeOne case6Row_1560_ok)))
        (Packed53.rangeSplit 1563
          (Packed53.rangeSplit 1562
            (Packed53.rangeOne case6Row_1561_ok)
            (Packed53.rangeOne case6Row_1562_ok))
          (Packed53.rangeSplit 1564
            (Packed53.rangeOne case6Row_1563_ok)
            (Packed53.rangeOne case6Row_1564_ok))))
      (Packed53.rangeSplit 1569
        (Packed53.rangeSplit 1567
          (Packed53.rangeSplit 1566
            (Packed53.rangeOne case6Row_1565_ok)
            (Packed53.rangeOne case6Row_1566_ok))
          (Packed53.rangeSplit 1568
            (Packed53.rangeOne case6Row_1567_ok)
            (Packed53.rangeOne case6Row_1568_ok)))
        (Packed53.rangeSplit 1571
          (Packed53.rangeSplit 1570
            (Packed53.rangeOne case6Row_1569_ok)
            (Packed53.rangeOne case6Row_1570_ok))
          (Packed53.rangeSplit 1572
            (Packed53.rangeOne case6Row_1571_ok)
            (Packed53.rangeOne case6Row_1572_ok))))))

end Conjectures.Erdos.P931
