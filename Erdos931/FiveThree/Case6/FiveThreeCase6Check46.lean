module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_1573 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1573_bind : case6MRow_1573 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1573_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1573 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1573_ok : checkLimbsB 32 4294967296 1009 1601 1573 0 (spComb 0 case6MRow_1573 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1574 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1574 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1574_bind : case6MRow_1574 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1574 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1574_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1574 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1574_ok : checkLimbsB 32 4294967296 1009 1601 1574 0 (spComb 0 case6MRow_1574 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1575 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1575 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1575_bind : case6MRow_1575 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1575 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1575_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1575 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1575_ok : checkLimbsB 32 4294967296 1009 1601 1575 0 (spComb 0 case6MRow_1575 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1576 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1576 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1576_bind : case6MRow_1576 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1576 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1576_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1576 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1576_ok : checkLimbsB 32 4294967296 1009 1601 1576 0 (spComb 0 case6MRow_1576 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1577 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1577 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1577_bind : case6MRow_1577 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1577 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1577_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1577 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1577_ok : checkLimbsB 32 4294967296 1009 1601 1577 0 (spComb 0 case6MRow_1577 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1578 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1578 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1578_bind : case6MRow_1578 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1578 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1578_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1578 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1578_ok : checkLimbsB 32 4294967296 1009 1601 1578 0 (spComb 0 case6MRow_1578 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1579 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1579 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1579_bind : case6MRow_1579 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1579 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1579_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1579 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1579_ok : checkLimbsB 32 4294967296 1009 1601 1579 0 (spComb 0 case6MRow_1579 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1580 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1580 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1580_bind : case6MRow_1580 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1580 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1580_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1580 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1580_ok : checkLimbsB 32 4294967296 1009 1601 1580 0 (spComb 0 case6MRow_1580 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1581 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1581 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1581_bind : case6MRow_1581 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1581 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1581_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1581 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1581_ok : checkLimbsB 32 4294967296 1009 1601 1581 0 (spComb 0 case6MRow_1581 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1582 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1582 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1582_bind : case6MRow_1582 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1582 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1582_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1582 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1582_ok : checkLimbsB 32 4294967296 1009 1601 1582 0 (spComb 0 case6MRow_1582 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1583 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1583 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1583_bind : case6MRow_1583 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1583 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1583_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1583 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1583_ok : checkLimbsB 32 4294967296 1009 1601 1583 0 (spComb 0 case6MRow_1583 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1584 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1584 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1584_bind : case6MRow_1584 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1584 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1584_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1584 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1584_ok : checkLimbsB 32 4294967296 1009 1601 1584 0 (spComb 0 case6MRow_1584 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1585 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1585 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1585_bind : case6MRow_1585 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1585 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1585_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1585 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1585_ok : checkLimbsB 32 4294967296 1009 1601 1585 0 (spComb 0 case6MRow_1585 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1586 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1586 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1586_bind : case6MRow_1586 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1586 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1586_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1586 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1586_ok : checkLimbsB 32 4294967296 1009 1601 1586 0 (spComb 0 case6MRow_1586 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1587 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1587 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1587_bind : case6MRow_1587 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1587 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1587_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1587 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1587_ok : checkLimbsB 32 4294967296 1009 1601 1587 0 (spComb 0 case6MRow_1587 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1588 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1588 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1588_bind : case6MRow_1588 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1588 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1588_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1588 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1588_ok : checkLimbsB 32 4294967296 1009 1601 1588 0 (spComb 0 case6MRow_1588 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1589 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1589 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1589_bind : case6MRow_1589 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1589 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1589_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1589 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1589_ok : checkLimbsB 32 4294967296 1009 1601 1589 0 (spComb 0 case6MRow_1589 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1590 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1590 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1590_bind : case6MRow_1590 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1590 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1590_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1590 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1590_ok : checkLimbsB 32 4294967296 1009 1601 1590 0 (spComb 0 case6MRow_1590 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1591 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1591 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1591_bind : case6MRow_1591 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1591 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1591_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1591 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1591_ok : checkLimbsB 32 4294967296 1009 1601 1591 0 (spComb 0 case6MRow_1591 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1592 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1592 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1592_bind : case6MRow_1592 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1592 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1592_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1592 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1592_ok : checkLimbsB 32 4294967296 1009 1601 1592 0 (spComb 0 case6MRow_1592 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1593 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1593 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1593_bind : case6MRow_1593 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1593 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1593_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1593 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1593_ok : checkLimbsB 32 4294967296 1009 1601 1593 0 (spComb 0 case6MRow_1593 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1594 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1594_bind : case6MRow_1594 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1594_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1594 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1594_ok : checkLimbsB 32 4294967296 1009 1601 1594 0 (spComb 0 case6MRow_1594 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1595 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1595_bind : case6MRow_1595 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1595_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1595 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1595_ok : checkLimbsB 32 4294967296 1009 1601 1595 0 (spComb 0 case6MRow_1595 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1596 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1596_bind : case6MRow_1596 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1596_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1596 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1596_ok : checkLimbsB 32 4294967296 1009 1601 1596 0 (spComb 0 case6MRow_1596 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1597 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1597_bind : case6MRow_1597 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1597_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1597 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1597_ok : checkLimbsB 32 4294967296 1009 1601 1597 0 (spComb 0 case6MRow_1597 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1598 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1598_bind : case6MRow_1598 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1598_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1598 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1598_ok : checkLimbsB 32 4294967296 1009 1601 1598 0 (spComb 0 case6MRow_1598 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1599 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1599_bind : case6MRow_1599 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1599_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1599 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1599_ok : checkLimbsB 32 4294967296 1009 1601 1599 0 (spComb 0 case6MRow_1599 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1600 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1600_bind : case6MRow_1600 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1600_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1600 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1600_ok : checkLimbsB 32 4294967296 1009 1601 1600 0 (spComb 0 case6MRow_1600 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_46 : List (List ℕ) := [
  case6MRow_1573, case6MRow_1574, case6MRow_1575, case6MRow_1576, case6MRow_1577, case6MRow_1578, case6MRow_1579, case6MRow_1580,
  case6MRow_1581, case6MRow_1582, case6MRow_1583, case6MRow_1584, case6MRow_1585, case6MRow_1586, case6MRow_1587, case6MRow_1588,
  case6MRow_1589, case6MRow_1590, case6MRow_1591, case6MRow_1592, case6MRow_1593, case6MRow_1594, case6MRow_1595, case6MRow_1596,
  case6MRow_1597, case6MRow_1598, case6MRow_1599, case6MRow_1600
]
theorem case6MRows_46_len : case6MRows_46.length = 28 := by simp only [case6MRows_46, List.length_cons, List.length_nil]

theorem case6NBound_c46 (i : ℕ) (h1 : 1573 ≤ i) (h2 : i < 1601) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1587
    (Packed53.rangeSplit 1580
      (Packed53.rangeSplit 1576
        (Packed53.rangeSplit 1574
          (Packed53.rangeOne case6NBound_1573_ok)
          (Packed53.rangeSplit 1575
            (Packed53.rangeOne case6NBound_1574_ok)
            (Packed53.rangeOne case6NBound_1575_ok)))
        (Packed53.rangeSplit 1578
          (Packed53.rangeSplit 1577
            (Packed53.rangeOne case6NBound_1576_ok)
            (Packed53.rangeOne case6NBound_1577_ok))
          (Packed53.rangeSplit 1579
            (Packed53.rangeOne case6NBound_1578_ok)
            (Packed53.rangeOne case6NBound_1579_ok))))
      (Packed53.rangeSplit 1583
        (Packed53.rangeSplit 1581
          (Packed53.rangeOne case6NBound_1580_ok)
          (Packed53.rangeSplit 1582
            (Packed53.rangeOne case6NBound_1581_ok)
            (Packed53.rangeOne case6NBound_1582_ok)))
        (Packed53.rangeSplit 1585
          (Packed53.rangeSplit 1584
            (Packed53.rangeOne case6NBound_1583_ok)
            (Packed53.rangeOne case6NBound_1584_ok))
          (Packed53.rangeSplit 1586
            (Packed53.rangeOne case6NBound_1585_ok)
            (Packed53.rangeOne case6NBound_1586_ok)))))
    (Packed53.rangeSplit 1594
      (Packed53.rangeSplit 1590
        (Packed53.rangeSplit 1588
          (Packed53.rangeOne case6NBound_1587_ok)
          (Packed53.rangeSplit 1589
            (Packed53.rangeOne case6NBound_1588_ok)
            (Packed53.rangeOne case6NBound_1589_ok)))
        (Packed53.rangeSplit 1592
          (Packed53.rangeSplit 1591
            (Packed53.rangeOne case6NBound_1590_ok)
            (Packed53.rangeOne case6NBound_1591_ok))
          (Packed53.rangeSplit 1593
            (Packed53.rangeOne case6NBound_1592_ok)
            (Packed53.rangeOne case6NBound_1593_ok))))
      (Packed53.rangeSplit 1597
        (Packed53.rangeSplit 1595
          (Packed53.rangeOne case6NBound_1594_ok)
          (Packed53.rangeSplit 1596
            (Packed53.rangeOne case6NBound_1595_ok)
            (Packed53.rangeOne case6NBound_1596_ok)))
        (Packed53.rangeSplit 1599
          (Packed53.rangeSplit 1598
            (Packed53.rangeOne case6NBound_1597_ok)
            (Packed53.rangeOne case6NBound_1598_ok))
          (Packed53.rangeSplit 1600
            (Packed53.rangeOne case6NBound_1599_ok)
            (Packed53.rangeOne case6NBound_1600_ok))))))

theorem case6MRow_bind_c46 (i : ℕ) (h1 : 1573 ≤ i) (h2 : i < 1601) :
    case6MRows_46.getD (i - 1573) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1587
    (Packed53.rangeSplit 1580
      (Packed53.rangeSplit 1576
        (Packed53.rangeSplit 1574
          (Packed53.rangeOne case6MRow_1573_bind)
          (Packed53.rangeSplit 1575
            (Packed53.rangeOne case6MRow_1574_bind)
            (Packed53.rangeOne case6MRow_1575_bind)))
        (Packed53.rangeSplit 1578
          (Packed53.rangeSplit 1577
            (Packed53.rangeOne case6MRow_1576_bind)
            (Packed53.rangeOne case6MRow_1577_bind))
          (Packed53.rangeSplit 1579
            (Packed53.rangeOne case6MRow_1578_bind)
            (Packed53.rangeOne case6MRow_1579_bind))))
      (Packed53.rangeSplit 1583
        (Packed53.rangeSplit 1581
          (Packed53.rangeOne case6MRow_1580_bind)
          (Packed53.rangeSplit 1582
            (Packed53.rangeOne case6MRow_1581_bind)
            (Packed53.rangeOne case6MRow_1582_bind)))
        (Packed53.rangeSplit 1585
          (Packed53.rangeSplit 1584
            (Packed53.rangeOne case6MRow_1583_bind)
            (Packed53.rangeOne case6MRow_1584_bind))
          (Packed53.rangeSplit 1586
            (Packed53.rangeOne case6MRow_1585_bind)
            (Packed53.rangeOne case6MRow_1586_bind)))))
    (Packed53.rangeSplit 1594
      (Packed53.rangeSplit 1590
        (Packed53.rangeSplit 1588
          (Packed53.rangeOne case6MRow_1587_bind)
          (Packed53.rangeSplit 1589
            (Packed53.rangeOne case6MRow_1588_bind)
            (Packed53.rangeOne case6MRow_1589_bind)))
        (Packed53.rangeSplit 1592
          (Packed53.rangeSplit 1591
            (Packed53.rangeOne case6MRow_1590_bind)
            (Packed53.rangeOne case6MRow_1591_bind))
          (Packed53.rangeSplit 1593
            (Packed53.rangeOne case6MRow_1592_bind)
            (Packed53.rangeOne case6MRow_1593_bind))))
      (Packed53.rangeSplit 1597
        (Packed53.rangeSplit 1595
          (Packed53.rangeOne case6MRow_1594_bind)
          (Packed53.rangeSplit 1596
            (Packed53.rangeOne case6MRow_1595_bind)
            (Packed53.rangeOne case6MRow_1596_bind)))
        (Packed53.rangeSplit 1599
          (Packed53.rangeSplit 1598
            (Packed53.rangeOne case6MRow_1597_bind)
            (Packed53.rangeOne case6MRow_1598_bind))
          (Packed53.rangeSplit 1600
            (Packed53.rangeOne case6MRow_1599_bind)
            (Packed53.rangeOne case6MRow_1600_bind))))))

theorem case6Row_ok_c46 (i : ℕ) (h1 : 1573 ≤ i) (h2 : i < 1601) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_46.getD (i - 1573) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1587
    (Packed53.rangeSplit 1580
      (Packed53.rangeSplit 1576
        (Packed53.rangeSplit 1574
          (Packed53.rangeOne case6Row_1573_ok)
          (Packed53.rangeSplit 1575
            (Packed53.rangeOne case6Row_1574_ok)
            (Packed53.rangeOne case6Row_1575_ok)))
        (Packed53.rangeSplit 1578
          (Packed53.rangeSplit 1577
            (Packed53.rangeOne case6Row_1576_ok)
            (Packed53.rangeOne case6Row_1577_ok))
          (Packed53.rangeSplit 1579
            (Packed53.rangeOne case6Row_1578_ok)
            (Packed53.rangeOne case6Row_1579_ok))))
      (Packed53.rangeSplit 1583
        (Packed53.rangeSplit 1581
          (Packed53.rangeOne case6Row_1580_ok)
          (Packed53.rangeSplit 1582
            (Packed53.rangeOne case6Row_1581_ok)
            (Packed53.rangeOne case6Row_1582_ok)))
        (Packed53.rangeSplit 1585
          (Packed53.rangeSplit 1584
            (Packed53.rangeOne case6Row_1583_ok)
            (Packed53.rangeOne case6Row_1584_ok))
          (Packed53.rangeSplit 1586
            (Packed53.rangeOne case6Row_1585_ok)
            (Packed53.rangeOne case6Row_1586_ok)))))
    (Packed53.rangeSplit 1594
      (Packed53.rangeSplit 1590
        (Packed53.rangeSplit 1588
          (Packed53.rangeOne case6Row_1587_ok)
          (Packed53.rangeSplit 1589
            (Packed53.rangeOne case6Row_1588_ok)
            (Packed53.rangeOne case6Row_1589_ok)))
        (Packed53.rangeSplit 1592
          (Packed53.rangeSplit 1591
            (Packed53.rangeOne case6Row_1590_ok)
            (Packed53.rangeOne case6Row_1591_ok))
          (Packed53.rangeSplit 1593
            (Packed53.rangeOne case6Row_1592_ok)
            (Packed53.rangeOne case6Row_1593_ok))))
      (Packed53.rangeSplit 1597
        (Packed53.rangeSplit 1595
          (Packed53.rangeOne case6Row_1594_ok)
          (Packed53.rangeSplit 1596
            (Packed53.rangeOne case6Row_1595_ok)
            (Packed53.rangeOne case6Row_1596_ok)))
        (Packed53.rangeSplit 1599
          (Packed53.rangeSplit 1598
            (Packed53.rangeOne case6Row_1597_ok)
            (Packed53.rangeOne case6Row_1598_ok))
          (Packed53.rangeSplit 1600
            (Packed53.rangeOne case6Row_1599_ok)
            (Packed53.rangeOne case6Row_1600_ok))))))

end Conjectures.Erdos.P931
