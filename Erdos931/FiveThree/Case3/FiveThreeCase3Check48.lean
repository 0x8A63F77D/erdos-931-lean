module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_1552 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1552 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1552_bind : case3MRow_1552 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1552 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1552_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1552 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1552_ok : checkLimbsB 32 4294967296 1009 1649 1552 0 (spComb 0 case3MRow_1552 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1553 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1553 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1553_bind : case3MRow_1553 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1553 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1553_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1553 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1553_ok : checkLimbsB 32 4294967296 1009 1649 1553 0 (spComb 0 case3MRow_1553 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1554 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1554 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1554_bind : case3MRow_1554 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1554 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1554_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1554 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1554_ok : checkLimbsB 32 4294967296 1009 1649 1554 0 (spComb 0 case3MRow_1554 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1555 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1555 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1555_bind : case3MRow_1555 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1555 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1555_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1555 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1555_ok : checkLimbsB 32 4294967296 1009 1649 1555 0 (spComb 0 case3MRow_1555 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1556 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1556 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1556_bind : case3MRow_1556 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1556 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1556_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1556 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1556_ok : checkLimbsB 32 4294967296 1009 1649 1556 0 (spComb 0 case3MRow_1556 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1557 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1557 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1557_bind : case3MRow_1557 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1557 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1557_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1557 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1557_ok : checkLimbsB 32 4294967296 1009 1649 1557 0 (spComb 0 case3MRow_1557 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1558 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1558 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1558_bind : case3MRow_1558 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1558 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1558_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1558 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1558_ok : checkLimbsB 32 4294967296 1009 1649 1558 0 (spComb 0 case3MRow_1558 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1559 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1559 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1559_bind : case3MRow_1559 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1559 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1559_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1559 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1559_ok : checkLimbsB 32 4294967296 1009 1649 1559 0 (spComb 0 case3MRow_1559 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1560 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1560 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1560_bind : case3MRow_1560 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1560 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1560_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1560 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1560_ok : checkLimbsB 32 4294967296 1009 1649 1560 0 (spComb 0 case3MRow_1560 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1561 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1561 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1561_bind : case3MRow_1561 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1561 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1561_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1561 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1561_ok : checkLimbsB 32 4294967296 1009 1649 1561 0 (spComb 0 case3MRow_1561 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1562 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1562 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1562_bind : case3MRow_1562 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1562 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1562_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1562 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1562_ok : checkLimbsB 32 4294967296 1009 1649 1562 0 (spComb 0 case3MRow_1562 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1563 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1563 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1563_bind : case3MRow_1563 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1563 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1563_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1563 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1563_ok : checkLimbsB 32 4294967296 1009 1649 1563 0 (spComb 0 case3MRow_1563 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1564 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1564 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1564_bind : case3MRow_1564 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1564 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1564_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1564 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1564_ok : checkLimbsB 32 4294967296 1009 1649 1564 0 (spComb 0 case3MRow_1564 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1565 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1565 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1565_bind : case3MRow_1565 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1565 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1565_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1565 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1565_ok : checkLimbsB 32 4294967296 1009 1649 1565 0 (spComb 0 case3MRow_1565 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1566 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1566 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1566_bind : case3MRow_1566 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1566 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1566_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1566 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1566_ok : checkLimbsB 32 4294967296 1009 1649 1566 0 (spComb 0 case3MRow_1566 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1567 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1567 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1567_bind : case3MRow_1567 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1567 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1567_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1567 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1567_ok : checkLimbsB 32 4294967296 1009 1649 1567 0 (spComb 0 case3MRow_1567 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1568 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1568 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1568_bind : case3MRow_1568 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1568 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1568_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1568 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1568_ok : checkLimbsB 32 4294967296 1009 1649 1568 0 (spComb 0 case3MRow_1568 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1569 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1569 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1569_bind : case3MRow_1569 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1569 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1569_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1569 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1569_ok : checkLimbsB 32 4294967296 1009 1649 1569 0 (spComb 0 case3MRow_1569 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1570 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1570 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1570_bind : case3MRow_1570 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1570 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1570_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1570 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1570_ok : checkLimbsB 32 4294967296 1009 1649 1570 0 (spComb 0 case3MRow_1570 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1571 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1571 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1571_bind : case3MRow_1571 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1571 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1571_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1571 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1571_ok : checkLimbsB 32 4294967296 1009 1649 1571 0 (spComb 0 case3MRow_1571 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1572 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1572_bind : case3MRow_1572 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1572_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1572 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1572_ok : checkLimbsB 32 4294967296 1009 1649 1572 0 (spComb 0 case3MRow_1572 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1573 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1573_bind : case3MRow_1573 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1573_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1573 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1573_ok : checkLimbsB 32 4294967296 1009 1649 1573 0 (spComb 0 case3MRow_1573 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1574 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1574 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1574_bind : case3MRow_1574 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1574 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1574_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1574 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1574_ok : checkLimbsB 32 4294967296 1009 1649 1574 0 (spComb 0 case3MRow_1574 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1575 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1575 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1575_bind : case3MRow_1575 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1575 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1575_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1575 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1575_ok : checkLimbsB 32 4294967296 1009 1649 1575 0 (spComb 0 case3MRow_1575 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1576 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1576 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1576_bind : case3MRow_1576 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1576 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1576_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1576 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1576_ok : checkLimbsB 32 4294967296 1009 1649 1576 0 (spComb 0 case3MRow_1576 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1577 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1577 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1577_bind : case3MRow_1577 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1577 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1577_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1577 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1577_ok : checkLimbsB 32 4294967296 1009 1649 1577 0 (spComb 0 case3MRow_1577 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1578 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1578 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1578_bind : case3MRow_1578 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1578 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1578_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1578 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1578_ok : checkLimbsB 32 4294967296 1009 1649 1578 0 (spComb 0 case3MRow_1578 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1579 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1579 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1579_bind : case3MRow_1579 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1579 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1579_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1579 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1579_ok : checkLimbsB 32 4294967296 1009 1649 1579 0 (spComb 0 case3MRow_1579 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1580 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1580 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1580_bind : case3MRow_1580 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1580 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1580_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1580 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1580_ok : checkLimbsB 32 4294967296 1009 1649 1580 0 (spComb 0 case3MRow_1580 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1581 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1581 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1581_bind : case3MRow_1581 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1581 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1581_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1581 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1581_ok : checkLimbsB 32 4294967296 1009 1649 1581 0 (spComb 0 case3MRow_1581 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1582 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1582 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1582_bind : case3MRow_1582 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1582 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1582_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1582 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1582_ok : checkLimbsB 32 4294967296 1009 1649 1582 0 (spComb 0 case3MRow_1582 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_48 : List (List ℕ) := [
  case3MRow_1552, case3MRow_1553, case3MRow_1554, case3MRow_1555, case3MRow_1556, case3MRow_1557, case3MRow_1558, case3MRow_1559,
  case3MRow_1560, case3MRow_1561, case3MRow_1562, case3MRow_1563, case3MRow_1564, case3MRow_1565, case3MRow_1566, case3MRow_1567,
  case3MRow_1568, case3MRow_1569, case3MRow_1570, case3MRow_1571, case3MRow_1572, case3MRow_1573, case3MRow_1574, case3MRow_1575,
  case3MRow_1576, case3MRow_1577, case3MRow_1578, case3MRow_1579, case3MRow_1580, case3MRow_1581, case3MRow_1582
]
theorem case3MRows_48_len : case3MRows_48.length = 31 := by simp only [case3MRows_48, List.length_cons, List.length_nil]

theorem case3NBound_c48 (i : ℕ) (h1 : 1552 ≤ i) (h2 : i < 1583) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1567
    (Packed53.rangeSplit 1559
      (Packed53.rangeSplit 1555
        (Packed53.rangeSplit 1553
          (Packed53.rangeOne case3NBound_1552_ok)
          (Packed53.rangeSplit 1554
            (Packed53.rangeOne case3NBound_1553_ok)
            (Packed53.rangeOne case3NBound_1554_ok)))
        (Packed53.rangeSplit 1557
          (Packed53.rangeSplit 1556
            (Packed53.rangeOne case3NBound_1555_ok)
            (Packed53.rangeOne case3NBound_1556_ok))
          (Packed53.rangeSplit 1558
            (Packed53.rangeOne case3NBound_1557_ok)
            (Packed53.rangeOne case3NBound_1558_ok))))
      (Packed53.rangeSplit 1563
        (Packed53.rangeSplit 1561
          (Packed53.rangeSplit 1560
            (Packed53.rangeOne case3NBound_1559_ok)
            (Packed53.rangeOne case3NBound_1560_ok))
          (Packed53.rangeSplit 1562
            (Packed53.rangeOne case3NBound_1561_ok)
            (Packed53.rangeOne case3NBound_1562_ok)))
        (Packed53.rangeSplit 1565
          (Packed53.rangeSplit 1564
            (Packed53.rangeOne case3NBound_1563_ok)
            (Packed53.rangeOne case3NBound_1564_ok))
          (Packed53.rangeSplit 1566
            (Packed53.rangeOne case3NBound_1565_ok)
            (Packed53.rangeOne case3NBound_1566_ok)))))
    (Packed53.rangeSplit 1575
      (Packed53.rangeSplit 1571
        (Packed53.rangeSplit 1569
          (Packed53.rangeSplit 1568
            (Packed53.rangeOne case3NBound_1567_ok)
            (Packed53.rangeOne case3NBound_1568_ok))
          (Packed53.rangeSplit 1570
            (Packed53.rangeOne case3NBound_1569_ok)
            (Packed53.rangeOne case3NBound_1570_ok)))
        (Packed53.rangeSplit 1573
          (Packed53.rangeSplit 1572
            (Packed53.rangeOne case3NBound_1571_ok)
            (Packed53.rangeOne case3NBound_1572_ok))
          (Packed53.rangeSplit 1574
            (Packed53.rangeOne case3NBound_1573_ok)
            (Packed53.rangeOne case3NBound_1574_ok))))
      (Packed53.rangeSplit 1579
        (Packed53.rangeSplit 1577
          (Packed53.rangeSplit 1576
            (Packed53.rangeOne case3NBound_1575_ok)
            (Packed53.rangeOne case3NBound_1576_ok))
          (Packed53.rangeSplit 1578
            (Packed53.rangeOne case3NBound_1577_ok)
            (Packed53.rangeOne case3NBound_1578_ok)))
        (Packed53.rangeSplit 1581
          (Packed53.rangeSplit 1580
            (Packed53.rangeOne case3NBound_1579_ok)
            (Packed53.rangeOne case3NBound_1580_ok))
          (Packed53.rangeSplit 1582
            (Packed53.rangeOne case3NBound_1581_ok)
            (Packed53.rangeOne case3NBound_1582_ok))))))

theorem case3MRow_bind_c48 (i : ℕ) (h1 : 1552 ≤ i) (h2 : i < 1583) :
    case3MRows_48.getD (i - 1552) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1567
    (Packed53.rangeSplit 1559
      (Packed53.rangeSplit 1555
        (Packed53.rangeSplit 1553
          (Packed53.rangeOne case3MRow_1552_bind)
          (Packed53.rangeSplit 1554
            (Packed53.rangeOne case3MRow_1553_bind)
            (Packed53.rangeOne case3MRow_1554_bind)))
        (Packed53.rangeSplit 1557
          (Packed53.rangeSplit 1556
            (Packed53.rangeOne case3MRow_1555_bind)
            (Packed53.rangeOne case3MRow_1556_bind))
          (Packed53.rangeSplit 1558
            (Packed53.rangeOne case3MRow_1557_bind)
            (Packed53.rangeOne case3MRow_1558_bind))))
      (Packed53.rangeSplit 1563
        (Packed53.rangeSplit 1561
          (Packed53.rangeSplit 1560
            (Packed53.rangeOne case3MRow_1559_bind)
            (Packed53.rangeOne case3MRow_1560_bind))
          (Packed53.rangeSplit 1562
            (Packed53.rangeOne case3MRow_1561_bind)
            (Packed53.rangeOne case3MRow_1562_bind)))
        (Packed53.rangeSplit 1565
          (Packed53.rangeSplit 1564
            (Packed53.rangeOne case3MRow_1563_bind)
            (Packed53.rangeOne case3MRow_1564_bind))
          (Packed53.rangeSplit 1566
            (Packed53.rangeOne case3MRow_1565_bind)
            (Packed53.rangeOne case3MRow_1566_bind)))))
    (Packed53.rangeSplit 1575
      (Packed53.rangeSplit 1571
        (Packed53.rangeSplit 1569
          (Packed53.rangeSplit 1568
            (Packed53.rangeOne case3MRow_1567_bind)
            (Packed53.rangeOne case3MRow_1568_bind))
          (Packed53.rangeSplit 1570
            (Packed53.rangeOne case3MRow_1569_bind)
            (Packed53.rangeOne case3MRow_1570_bind)))
        (Packed53.rangeSplit 1573
          (Packed53.rangeSplit 1572
            (Packed53.rangeOne case3MRow_1571_bind)
            (Packed53.rangeOne case3MRow_1572_bind))
          (Packed53.rangeSplit 1574
            (Packed53.rangeOne case3MRow_1573_bind)
            (Packed53.rangeOne case3MRow_1574_bind))))
      (Packed53.rangeSplit 1579
        (Packed53.rangeSplit 1577
          (Packed53.rangeSplit 1576
            (Packed53.rangeOne case3MRow_1575_bind)
            (Packed53.rangeOne case3MRow_1576_bind))
          (Packed53.rangeSplit 1578
            (Packed53.rangeOne case3MRow_1577_bind)
            (Packed53.rangeOne case3MRow_1578_bind)))
        (Packed53.rangeSplit 1581
          (Packed53.rangeSplit 1580
            (Packed53.rangeOne case3MRow_1579_bind)
            (Packed53.rangeOne case3MRow_1580_bind))
          (Packed53.rangeSplit 1582
            (Packed53.rangeOne case3MRow_1581_bind)
            (Packed53.rangeOne case3MRow_1582_bind))))))

theorem case3Row_ok_c48 (i : ℕ) (h1 : 1552 ≤ i) (h2 : i < 1583) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_48.getD (i - 1552) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1567
    (Packed53.rangeSplit 1559
      (Packed53.rangeSplit 1555
        (Packed53.rangeSplit 1553
          (Packed53.rangeOne case3Row_1552_ok)
          (Packed53.rangeSplit 1554
            (Packed53.rangeOne case3Row_1553_ok)
            (Packed53.rangeOne case3Row_1554_ok)))
        (Packed53.rangeSplit 1557
          (Packed53.rangeSplit 1556
            (Packed53.rangeOne case3Row_1555_ok)
            (Packed53.rangeOne case3Row_1556_ok))
          (Packed53.rangeSplit 1558
            (Packed53.rangeOne case3Row_1557_ok)
            (Packed53.rangeOne case3Row_1558_ok))))
      (Packed53.rangeSplit 1563
        (Packed53.rangeSplit 1561
          (Packed53.rangeSplit 1560
            (Packed53.rangeOne case3Row_1559_ok)
            (Packed53.rangeOne case3Row_1560_ok))
          (Packed53.rangeSplit 1562
            (Packed53.rangeOne case3Row_1561_ok)
            (Packed53.rangeOne case3Row_1562_ok)))
        (Packed53.rangeSplit 1565
          (Packed53.rangeSplit 1564
            (Packed53.rangeOne case3Row_1563_ok)
            (Packed53.rangeOne case3Row_1564_ok))
          (Packed53.rangeSplit 1566
            (Packed53.rangeOne case3Row_1565_ok)
            (Packed53.rangeOne case3Row_1566_ok)))))
    (Packed53.rangeSplit 1575
      (Packed53.rangeSplit 1571
        (Packed53.rangeSplit 1569
          (Packed53.rangeSplit 1568
            (Packed53.rangeOne case3Row_1567_ok)
            (Packed53.rangeOne case3Row_1568_ok))
          (Packed53.rangeSplit 1570
            (Packed53.rangeOne case3Row_1569_ok)
            (Packed53.rangeOne case3Row_1570_ok)))
        (Packed53.rangeSplit 1573
          (Packed53.rangeSplit 1572
            (Packed53.rangeOne case3Row_1571_ok)
            (Packed53.rangeOne case3Row_1572_ok))
          (Packed53.rangeSplit 1574
            (Packed53.rangeOne case3Row_1573_ok)
            (Packed53.rangeOne case3Row_1574_ok))))
      (Packed53.rangeSplit 1579
        (Packed53.rangeSplit 1577
          (Packed53.rangeSplit 1576
            (Packed53.rangeOne case3Row_1575_ok)
            (Packed53.rangeOne case3Row_1576_ok))
          (Packed53.rangeSplit 1578
            (Packed53.rangeOne case3Row_1577_ok)
            (Packed53.rangeOne case3Row_1578_ok)))
        (Packed53.rangeSplit 1581
          (Packed53.rangeSplit 1580
            (Packed53.rangeOne case3Row_1579_ok)
            (Packed53.rangeOne case3Row_1580_ok))
          (Packed53.rangeSplit 1582
            (Packed53.rangeOne case3Row_1581_ok)
            (Packed53.rangeOne case3Row_1582_ok))))))

end Conjectures.Erdos.P931
