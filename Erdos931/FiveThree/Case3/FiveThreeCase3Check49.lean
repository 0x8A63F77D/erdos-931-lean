module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_1583 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1583 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1583_bind : case3MRow_1583 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1583 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1583_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1583 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1583_ok : checkLimbsB 32 4294967296 1009 1649 1583 0 (spComb 0 case3MRow_1583 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1584 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1584 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1584_bind : case3MRow_1584 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1584 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1584_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1584 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1584_ok : checkLimbsB 32 4294967296 1009 1649 1584 0 (spComb 0 case3MRow_1584 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1585 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1585 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1585_bind : case3MRow_1585 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1585 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1585_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1585 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1585_ok : checkLimbsB 32 4294967296 1009 1649 1585 0 (spComb 0 case3MRow_1585 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1586 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1586 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1586_bind : case3MRow_1586 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1586 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1586_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1586 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1586_ok : checkLimbsB 32 4294967296 1009 1649 1586 0 (spComb 0 case3MRow_1586 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1587 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1587 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1587_bind : case3MRow_1587 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1587 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1587_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1587 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1587_ok : checkLimbsB 32 4294967296 1009 1649 1587 0 (spComb 0 case3MRow_1587 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1588 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1588 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1588_bind : case3MRow_1588 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1588 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1588_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1588 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1588_ok : checkLimbsB 32 4294967296 1009 1649 1588 0 (spComb 0 case3MRow_1588 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1589 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1589 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1589_bind : case3MRow_1589 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1589 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1589_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1589 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1589_ok : checkLimbsB 32 4294967296 1009 1649 1589 0 (spComb 0 case3MRow_1589 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1590 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1590 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1590_bind : case3MRow_1590 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1590 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1590_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1590 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1590_ok : checkLimbsB 32 4294967296 1009 1649 1590 0 (spComb 0 case3MRow_1590 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1591 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1591 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1591_bind : case3MRow_1591 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1591 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1591_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1591 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1591_ok : checkLimbsB 32 4294967296 1009 1649 1591 0 (spComb 0 case3MRow_1591 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1592 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1592 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1592_bind : case3MRow_1592 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1592 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1592_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1592 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1592_ok : checkLimbsB 32 4294967296 1009 1649 1592 0 (spComb 0 case3MRow_1592 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1593 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1593 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1593_bind : case3MRow_1593 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1593 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1593_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1593 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1593_ok : checkLimbsB 32 4294967296 1009 1649 1593 0 (spComb 0 case3MRow_1593 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1594 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1594_bind : case3MRow_1594 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1594_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1594 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1594_ok : checkLimbsB 32 4294967296 1009 1649 1594 0 (spComb 0 case3MRow_1594 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1595 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1595_bind : case3MRow_1595 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1595_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1595 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1595_ok : checkLimbsB 32 4294967296 1009 1649 1595 0 (spComb 0 case3MRow_1595 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1596 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1596_bind : case3MRow_1596 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1596_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1596 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1596_ok : checkLimbsB 32 4294967296 1009 1649 1596 0 (spComb 0 case3MRow_1596 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1597 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1597_bind : case3MRow_1597 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1597_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1597 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1597_ok : checkLimbsB 32 4294967296 1009 1649 1597 0 (spComb 0 case3MRow_1597 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1598 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1598_bind : case3MRow_1598 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1598_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1598 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1598_ok : checkLimbsB 32 4294967296 1009 1649 1598 0 (spComb 0 case3MRow_1598 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1599 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1599_bind : case3MRow_1599 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1599_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1599 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1599_ok : checkLimbsB 32 4294967296 1009 1649 1599 0 (spComb 0 case3MRow_1599 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1600 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1600_bind : case3MRow_1600 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1600_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1600 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1600_ok : checkLimbsB 32 4294967296 1009 1649 1600 0 (spComb 0 case3MRow_1600 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1601 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1601 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1601_bind : case3MRow_1601 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1601 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1601_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1601 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1601_ok : checkLimbsB 32 4294967296 1009 1649 1601 0 (spComb 0 case3MRow_1601 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1602 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1602 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1602_bind : case3MRow_1602 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1602 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1602_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1602 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1602_ok : checkLimbsB 32 4294967296 1009 1649 1602 0 (spComb 0 case3MRow_1602 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1603 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1603 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1603_bind : case3MRow_1603 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1603 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1603_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1603 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1603_ok : checkLimbsB 32 4294967296 1009 1649 1603 0 (spComb 0 case3MRow_1603 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1604 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1604 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1604_bind : case3MRow_1604 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1604 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1604_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1604 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1604_ok : checkLimbsB 32 4294967296 1009 1649 1604 0 (spComb 0 case3MRow_1604 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1605 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1605 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1605_bind : case3MRow_1605 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1605 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1605_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1605 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1605_ok : checkLimbsB 32 4294967296 1009 1649 1605 0 (spComb 0 case3MRow_1605 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1606 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1606 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1606_bind : case3MRow_1606 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1606 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1606_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1606 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1606_ok : checkLimbsB 32 4294967296 1009 1649 1606 0 (spComb 0 case3MRow_1606 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1607 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1607 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1607_bind : case3MRow_1607 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1607 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1607_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1607 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1607_ok : checkLimbsB 32 4294967296 1009 1649 1607 0 (spComb 0 case3MRow_1607 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1608 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1608 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1608_bind : case3MRow_1608 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1608 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1608_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1608 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1608_ok : checkLimbsB 32 4294967296 1009 1649 1608 0 (spComb 0 case3MRow_1608 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1609 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1609 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1609_bind : case3MRow_1609 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1609 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1609_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1609 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1609_ok : checkLimbsB 32 4294967296 1009 1649 1609 0 (spComb 0 case3MRow_1609 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1610 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1610 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1610_bind : case3MRow_1610 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1610 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1610_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1610 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1610_ok : checkLimbsB 32 4294967296 1009 1649 1610 0 (spComb 0 case3MRow_1610 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1611 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1611 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1611_bind : case3MRow_1611 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1611 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1611_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1611 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1611_ok : checkLimbsB 32 4294967296 1009 1649 1611 0 (spComb 0 case3MRow_1611 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1612 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1612 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1612_bind : case3MRow_1612 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1612 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1612_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1612 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1612_ok : checkLimbsB 32 4294967296 1009 1649 1612 0 (spComb 0 case3MRow_1612 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1613 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1613 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1613_bind : case3MRow_1613 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1613 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1613_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1613 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1613_ok : checkLimbsB 32 4294967296 1009 1649 1613 0 (spComb 0 case3MRow_1613 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_49 : List (List ℕ) := [
  case3MRow_1583, case3MRow_1584, case3MRow_1585, case3MRow_1586, case3MRow_1587, case3MRow_1588, case3MRow_1589, case3MRow_1590,
  case3MRow_1591, case3MRow_1592, case3MRow_1593, case3MRow_1594, case3MRow_1595, case3MRow_1596, case3MRow_1597, case3MRow_1598,
  case3MRow_1599, case3MRow_1600, case3MRow_1601, case3MRow_1602, case3MRow_1603, case3MRow_1604, case3MRow_1605, case3MRow_1606,
  case3MRow_1607, case3MRow_1608, case3MRow_1609, case3MRow_1610, case3MRow_1611, case3MRow_1612, case3MRow_1613
]
theorem case3MRows_49_len : case3MRows_49.length = 31 := by simp only [case3MRows_49, List.length_cons, List.length_nil]

theorem case3NBound_c49 (i : ℕ) (h1 : 1583 ≤ i) (h2 : i < 1614) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1598
    (Packed53.rangeSplit 1590
      (Packed53.rangeSplit 1586
        (Packed53.rangeSplit 1584
          (Packed53.rangeOne case3NBound_1583_ok)
          (Packed53.rangeSplit 1585
            (Packed53.rangeOne case3NBound_1584_ok)
            (Packed53.rangeOne case3NBound_1585_ok)))
        (Packed53.rangeSplit 1588
          (Packed53.rangeSplit 1587
            (Packed53.rangeOne case3NBound_1586_ok)
            (Packed53.rangeOne case3NBound_1587_ok))
          (Packed53.rangeSplit 1589
            (Packed53.rangeOne case3NBound_1588_ok)
            (Packed53.rangeOne case3NBound_1589_ok))))
      (Packed53.rangeSplit 1594
        (Packed53.rangeSplit 1592
          (Packed53.rangeSplit 1591
            (Packed53.rangeOne case3NBound_1590_ok)
            (Packed53.rangeOne case3NBound_1591_ok))
          (Packed53.rangeSplit 1593
            (Packed53.rangeOne case3NBound_1592_ok)
            (Packed53.rangeOne case3NBound_1593_ok)))
        (Packed53.rangeSplit 1596
          (Packed53.rangeSplit 1595
            (Packed53.rangeOne case3NBound_1594_ok)
            (Packed53.rangeOne case3NBound_1595_ok))
          (Packed53.rangeSplit 1597
            (Packed53.rangeOne case3NBound_1596_ok)
            (Packed53.rangeOne case3NBound_1597_ok)))))
    (Packed53.rangeSplit 1606
      (Packed53.rangeSplit 1602
        (Packed53.rangeSplit 1600
          (Packed53.rangeSplit 1599
            (Packed53.rangeOne case3NBound_1598_ok)
            (Packed53.rangeOne case3NBound_1599_ok))
          (Packed53.rangeSplit 1601
            (Packed53.rangeOne case3NBound_1600_ok)
            (Packed53.rangeOne case3NBound_1601_ok)))
        (Packed53.rangeSplit 1604
          (Packed53.rangeSplit 1603
            (Packed53.rangeOne case3NBound_1602_ok)
            (Packed53.rangeOne case3NBound_1603_ok))
          (Packed53.rangeSplit 1605
            (Packed53.rangeOne case3NBound_1604_ok)
            (Packed53.rangeOne case3NBound_1605_ok))))
      (Packed53.rangeSplit 1610
        (Packed53.rangeSplit 1608
          (Packed53.rangeSplit 1607
            (Packed53.rangeOne case3NBound_1606_ok)
            (Packed53.rangeOne case3NBound_1607_ok))
          (Packed53.rangeSplit 1609
            (Packed53.rangeOne case3NBound_1608_ok)
            (Packed53.rangeOne case3NBound_1609_ok)))
        (Packed53.rangeSplit 1612
          (Packed53.rangeSplit 1611
            (Packed53.rangeOne case3NBound_1610_ok)
            (Packed53.rangeOne case3NBound_1611_ok))
          (Packed53.rangeSplit 1613
            (Packed53.rangeOne case3NBound_1612_ok)
            (Packed53.rangeOne case3NBound_1613_ok))))))

theorem case3MRow_bind_c49 (i : ℕ) (h1 : 1583 ≤ i) (h2 : i < 1614) :
    case3MRows_49.getD (i - 1583) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1598
    (Packed53.rangeSplit 1590
      (Packed53.rangeSplit 1586
        (Packed53.rangeSplit 1584
          (Packed53.rangeOne case3MRow_1583_bind)
          (Packed53.rangeSplit 1585
            (Packed53.rangeOne case3MRow_1584_bind)
            (Packed53.rangeOne case3MRow_1585_bind)))
        (Packed53.rangeSplit 1588
          (Packed53.rangeSplit 1587
            (Packed53.rangeOne case3MRow_1586_bind)
            (Packed53.rangeOne case3MRow_1587_bind))
          (Packed53.rangeSplit 1589
            (Packed53.rangeOne case3MRow_1588_bind)
            (Packed53.rangeOne case3MRow_1589_bind))))
      (Packed53.rangeSplit 1594
        (Packed53.rangeSplit 1592
          (Packed53.rangeSplit 1591
            (Packed53.rangeOne case3MRow_1590_bind)
            (Packed53.rangeOne case3MRow_1591_bind))
          (Packed53.rangeSplit 1593
            (Packed53.rangeOne case3MRow_1592_bind)
            (Packed53.rangeOne case3MRow_1593_bind)))
        (Packed53.rangeSplit 1596
          (Packed53.rangeSplit 1595
            (Packed53.rangeOne case3MRow_1594_bind)
            (Packed53.rangeOne case3MRow_1595_bind))
          (Packed53.rangeSplit 1597
            (Packed53.rangeOne case3MRow_1596_bind)
            (Packed53.rangeOne case3MRow_1597_bind)))))
    (Packed53.rangeSplit 1606
      (Packed53.rangeSplit 1602
        (Packed53.rangeSplit 1600
          (Packed53.rangeSplit 1599
            (Packed53.rangeOne case3MRow_1598_bind)
            (Packed53.rangeOne case3MRow_1599_bind))
          (Packed53.rangeSplit 1601
            (Packed53.rangeOne case3MRow_1600_bind)
            (Packed53.rangeOne case3MRow_1601_bind)))
        (Packed53.rangeSplit 1604
          (Packed53.rangeSplit 1603
            (Packed53.rangeOne case3MRow_1602_bind)
            (Packed53.rangeOne case3MRow_1603_bind))
          (Packed53.rangeSplit 1605
            (Packed53.rangeOne case3MRow_1604_bind)
            (Packed53.rangeOne case3MRow_1605_bind))))
      (Packed53.rangeSplit 1610
        (Packed53.rangeSplit 1608
          (Packed53.rangeSplit 1607
            (Packed53.rangeOne case3MRow_1606_bind)
            (Packed53.rangeOne case3MRow_1607_bind))
          (Packed53.rangeSplit 1609
            (Packed53.rangeOne case3MRow_1608_bind)
            (Packed53.rangeOne case3MRow_1609_bind)))
        (Packed53.rangeSplit 1612
          (Packed53.rangeSplit 1611
            (Packed53.rangeOne case3MRow_1610_bind)
            (Packed53.rangeOne case3MRow_1611_bind))
          (Packed53.rangeSplit 1613
            (Packed53.rangeOne case3MRow_1612_bind)
            (Packed53.rangeOne case3MRow_1613_bind))))))

theorem case3Row_ok_c49 (i : ℕ) (h1 : 1583 ≤ i) (h2 : i < 1614) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_49.getD (i - 1583) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1598
    (Packed53.rangeSplit 1590
      (Packed53.rangeSplit 1586
        (Packed53.rangeSplit 1584
          (Packed53.rangeOne case3Row_1583_ok)
          (Packed53.rangeSplit 1585
            (Packed53.rangeOne case3Row_1584_ok)
            (Packed53.rangeOne case3Row_1585_ok)))
        (Packed53.rangeSplit 1588
          (Packed53.rangeSplit 1587
            (Packed53.rangeOne case3Row_1586_ok)
            (Packed53.rangeOne case3Row_1587_ok))
          (Packed53.rangeSplit 1589
            (Packed53.rangeOne case3Row_1588_ok)
            (Packed53.rangeOne case3Row_1589_ok))))
      (Packed53.rangeSplit 1594
        (Packed53.rangeSplit 1592
          (Packed53.rangeSplit 1591
            (Packed53.rangeOne case3Row_1590_ok)
            (Packed53.rangeOne case3Row_1591_ok))
          (Packed53.rangeSplit 1593
            (Packed53.rangeOne case3Row_1592_ok)
            (Packed53.rangeOne case3Row_1593_ok)))
        (Packed53.rangeSplit 1596
          (Packed53.rangeSplit 1595
            (Packed53.rangeOne case3Row_1594_ok)
            (Packed53.rangeOne case3Row_1595_ok))
          (Packed53.rangeSplit 1597
            (Packed53.rangeOne case3Row_1596_ok)
            (Packed53.rangeOne case3Row_1597_ok)))))
    (Packed53.rangeSplit 1606
      (Packed53.rangeSplit 1602
        (Packed53.rangeSplit 1600
          (Packed53.rangeSplit 1599
            (Packed53.rangeOne case3Row_1598_ok)
            (Packed53.rangeOne case3Row_1599_ok))
          (Packed53.rangeSplit 1601
            (Packed53.rangeOne case3Row_1600_ok)
            (Packed53.rangeOne case3Row_1601_ok)))
        (Packed53.rangeSplit 1604
          (Packed53.rangeSplit 1603
            (Packed53.rangeOne case3Row_1602_ok)
            (Packed53.rangeOne case3Row_1603_ok))
          (Packed53.rangeSplit 1605
            (Packed53.rangeOne case3Row_1604_ok)
            (Packed53.rangeOne case3Row_1605_ok))))
      (Packed53.rangeSplit 1610
        (Packed53.rangeSplit 1608
          (Packed53.rangeSplit 1607
            (Packed53.rangeOne case3Row_1606_ok)
            (Packed53.rangeOne case3Row_1607_ok))
          (Packed53.rangeSplit 1609
            (Packed53.rangeOne case3Row_1608_ok)
            (Packed53.rangeOne case3Row_1609_ok)))
        (Packed53.rangeSplit 1612
          (Packed53.rangeSplit 1611
            (Packed53.rangeOne case3Row_1610_ok)
            (Packed53.rangeOne case3Row_1611_ok))
          (Packed53.rangeSplit 1613
            (Packed53.rangeOne case3Row_1612_ok)
            (Packed53.rangeOne case3Row_1613_ok))))))

end Conjectures.Erdos.P931
