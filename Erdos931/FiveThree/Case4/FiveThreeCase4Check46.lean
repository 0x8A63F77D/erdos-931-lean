module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_1595 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1595_bind : case4MRow_1595 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1595_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1595 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1595_ok : checkLimbsB 32 4294967296 1009 1664 1595 0 (spComb 0 case4MRow_1595 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1596 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1596_bind : case4MRow_1596 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1596_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1596 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1596_ok : checkLimbsB 32 4294967296 1009 1664 1596 0 (spComb 0 case4MRow_1596 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1597 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1597_bind : case4MRow_1597 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1597_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1597 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1597_ok : checkLimbsB 32 4294967296 1009 1664 1597 0 (spComb 0 case4MRow_1597 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1598 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1598_bind : case4MRow_1598 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1598_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1598 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1598_ok : checkLimbsB 32 4294967296 1009 1664 1598 0 (spComb 0 case4MRow_1598 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1599 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1599_bind : case4MRow_1599 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1599_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1599 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1599_ok : checkLimbsB 32 4294967296 1009 1664 1599 0 (spComb 0 case4MRow_1599 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1600 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1600_bind : case4MRow_1600 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1600_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1600 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1600_ok : checkLimbsB 32 4294967296 1009 1664 1600 0 (spComb 0 case4MRow_1600 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1601 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1601 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1601_bind : case4MRow_1601 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1601 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1601_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1601 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1601_ok : checkLimbsB 32 4294967296 1009 1664 1601 0 (spComb 0 case4MRow_1601 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1602 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1602 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1602_bind : case4MRow_1602 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1602 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1602_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1602 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1602_ok : checkLimbsB 32 4294967296 1009 1664 1602 0 (spComb 0 case4MRow_1602 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1603 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1603 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1603_bind : case4MRow_1603 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1603 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1603_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1603 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1603_ok : checkLimbsB 32 4294967296 1009 1664 1603 0 (spComb 0 case4MRow_1603 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1604 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1604 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1604_bind : case4MRow_1604 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1604 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1604_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1604 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1604_ok : checkLimbsB 32 4294967296 1009 1664 1604 0 (spComb 0 case4MRow_1604 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1605 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1605 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1605_bind : case4MRow_1605 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1605 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1605_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1605 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1605_ok : checkLimbsB 32 4294967296 1009 1664 1605 0 (spComb 0 case4MRow_1605 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1606 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1606 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1606_bind : case4MRow_1606 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1606 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1606_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1606 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1606_ok : checkLimbsB 32 4294967296 1009 1664 1606 0 (spComb 0 case4MRow_1606 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1607 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1607 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1607_bind : case4MRow_1607 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1607 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1607_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1607 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1607_ok : checkLimbsB 32 4294967296 1009 1664 1607 0 (spComb 0 case4MRow_1607 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1608 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1608 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1608_bind : case4MRow_1608 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1608 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1608_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1608 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1608_ok : checkLimbsB 32 4294967296 1009 1664 1608 0 (spComb 0 case4MRow_1608 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1609 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1609 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1609_bind : case4MRow_1609 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1609 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1609_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1609 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1609_ok : checkLimbsB 32 4294967296 1009 1664 1609 0 (spComb 0 case4MRow_1609 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1610 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1610 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1610_bind : case4MRow_1610 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1610 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1610_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1610 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1610_ok : checkLimbsB 32 4294967296 1009 1664 1610 0 (spComb 0 case4MRow_1610 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1611 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1611 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1611_bind : case4MRow_1611 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1611 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1611_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1611 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1611_ok : checkLimbsB 32 4294967296 1009 1664 1611 0 (spComb 0 case4MRow_1611 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1612 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1612 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1612_bind : case4MRow_1612 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1612 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1612_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1612 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1612_ok : checkLimbsB 32 4294967296 1009 1664 1612 0 (spComb 0 case4MRow_1612 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1613 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1613 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1613_bind : case4MRow_1613 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1613 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1613_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1613 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1613_ok : checkLimbsB 32 4294967296 1009 1664 1613 0 (spComb 0 case4MRow_1613 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1614 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1614 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1614_bind : case4MRow_1614 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1614 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1614_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1614 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1614_ok : checkLimbsB 32 4294967296 1009 1664 1614 0 (spComb 0 case4MRow_1614 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1615 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1615 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1615_bind : case4MRow_1615 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1615 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1615_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1615 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1615_ok : checkLimbsB 32 4294967296 1009 1664 1615 0 (spComb 0 case4MRow_1615 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1616 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1616 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1616_bind : case4MRow_1616 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1616 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1616_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1616 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1616_ok : checkLimbsB 32 4294967296 1009 1664 1616 0 (spComb 0 case4MRow_1616 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1617 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1617 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1617_bind : case4MRow_1617 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1617 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1617_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1617 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1617_ok : checkLimbsB 32 4294967296 1009 1664 1617 0 (spComb 0 case4MRow_1617 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1618 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1618 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1618_bind : case4MRow_1618 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1618 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1618_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1618 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1618_ok : checkLimbsB 32 4294967296 1009 1664 1618 0 (spComb 0 case4MRow_1618 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1619 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1619_bind : case4MRow_1619 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1619_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1619 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1619_ok : checkLimbsB 32 4294967296 1009 1664 1619 0 (spComb 0 case4MRow_1619 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1620 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1620_bind : case4MRow_1620 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1620_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1620 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1620_ok : checkLimbsB 32 4294967296 1009 1664 1620 0 (spComb 0 case4MRow_1620 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1621 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1621_bind : case4MRow_1621 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1621_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1621 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1621_ok : checkLimbsB 32 4294967296 1009 1664 1621 0 (spComb 0 case4MRow_1621 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1622 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1622_bind : case4MRow_1622 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1622_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1622 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1622_ok : checkLimbsB 32 4294967296 1009 1664 1622 0 (spComb 0 case4MRow_1622 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1623 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1623_bind : case4MRow_1623 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1623_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1623 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1623_ok : checkLimbsB 32 4294967296 1009 1664 1623 0 (spComb 0 case4MRow_1623 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1624 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1624 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1624_bind : case4MRow_1624 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1624 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1624_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1624 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1624_ok : checkLimbsB 32 4294967296 1009 1664 1624 0 (spComb 0 case4MRow_1624 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1625 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1625 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1625_bind : case4MRow_1625 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1625 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1625_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1625 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1625_ok : checkLimbsB 32 4294967296 1009 1664 1625 0 (spComb 0 case4MRow_1625 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_46 : List (List ℕ) := [
  case4MRow_1595, case4MRow_1596, case4MRow_1597, case4MRow_1598, case4MRow_1599, case4MRow_1600, case4MRow_1601, case4MRow_1602,
  case4MRow_1603, case4MRow_1604, case4MRow_1605, case4MRow_1606, case4MRow_1607, case4MRow_1608, case4MRow_1609, case4MRow_1610,
  case4MRow_1611, case4MRow_1612, case4MRow_1613, case4MRow_1614, case4MRow_1615, case4MRow_1616, case4MRow_1617, case4MRow_1618,
  case4MRow_1619, case4MRow_1620, case4MRow_1621, case4MRow_1622, case4MRow_1623, case4MRow_1624, case4MRow_1625
]
theorem case4MRows_46_len : case4MRows_46.length = 31 := by simp only [case4MRows_46, List.length_cons, List.length_nil]

theorem case4NBound_c46 (i : ℕ) (h1 : 1595 ≤ i) (h2 : i < 1626) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1610
    (Packed53.rangeSplit 1602
      (Packed53.rangeSplit 1598
        (Packed53.rangeSplit 1596
          (Packed53.rangeOne case4NBound_1595_ok)
          (Packed53.rangeSplit 1597
            (Packed53.rangeOne case4NBound_1596_ok)
            (Packed53.rangeOne case4NBound_1597_ok)))
        (Packed53.rangeSplit 1600
          (Packed53.rangeSplit 1599
            (Packed53.rangeOne case4NBound_1598_ok)
            (Packed53.rangeOne case4NBound_1599_ok))
          (Packed53.rangeSplit 1601
            (Packed53.rangeOne case4NBound_1600_ok)
            (Packed53.rangeOne case4NBound_1601_ok))))
      (Packed53.rangeSplit 1606
        (Packed53.rangeSplit 1604
          (Packed53.rangeSplit 1603
            (Packed53.rangeOne case4NBound_1602_ok)
            (Packed53.rangeOne case4NBound_1603_ok))
          (Packed53.rangeSplit 1605
            (Packed53.rangeOne case4NBound_1604_ok)
            (Packed53.rangeOne case4NBound_1605_ok)))
        (Packed53.rangeSplit 1608
          (Packed53.rangeSplit 1607
            (Packed53.rangeOne case4NBound_1606_ok)
            (Packed53.rangeOne case4NBound_1607_ok))
          (Packed53.rangeSplit 1609
            (Packed53.rangeOne case4NBound_1608_ok)
            (Packed53.rangeOne case4NBound_1609_ok)))))
    (Packed53.rangeSplit 1618
      (Packed53.rangeSplit 1614
        (Packed53.rangeSplit 1612
          (Packed53.rangeSplit 1611
            (Packed53.rangeOne case4NBound_1610_ok)
            (Packed53.rangeOne case4NBound_1611_ok))
          (Packed53.rangeSplit 1613
            (Packed53.rangeOne case4NBound_1612_ok)
            (Packed53.rangeOne case4NBound_1613_ok)))
        (Packed53.rangeSplit 1616
          (Packed53.rangeSplit 1615
            (Packed53.rangeOne case4NBound_1614_ok)
            (Packed53.rangeOne case4NBound_1615_ok))
          (Packed53.rangeSplit 1617
            (Packed53.rangeOne case4NBound_1616_ok)
            (Packed53.rangeOne case4NBound_1617_ok))))
      (Packed53.rangeSplit 1622
        (Packed53.rangeSplit 1620
          (Packed53.rangeSplit 1619
            (Packed53.rangeOne case4NBound_1618_ok)
            (Packed53.rangeOne case4NBound_1619_ok))
          (Packed53.rangeSplit 1621
            (Packed53.rangeOne case4NBound_1620_ok)
            (Packed53.rangeOne case4NBound_1621_ok)))
        (Packed53.rangeSplit 1624
          (Packed53.rangeSplit 1623
            (Packed53.rangeOne case4NBound_1622_ok)
            (Packed53.rangeOne case4NBound_1623_ok))
          (Packed53.rangeSplit 1625
            (Packed53.rangeOne case4NBound_1624_ok)
            (Packed53.rangeOne case4NBound_1625_ok))))))

theorem case4MRow_bind_c46 (i : ℕ) (h1 : 1595 ≤ i) (h2 : i < 1626) :
    case4MRows_46.getD (i - 1595) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1610
    (Packed53.rangeSplit 1602
      (Packed53.rangeSplit 1598
        (Packed53.rangeSplit 1596
          (Packed53.rangeOne case4MRow_1595_bind)
          (Packed53.rangeSplit 1597
            (Packed53.rangeOne case4MRow_1596_bind)
            (Packed53.rangeOne case4MRow_1597_bind)))
        (Packed53.rangeSplit 1600
          (Packed53.rangeSplit 1599
            (Packed53.rangeOne case4MRow_1598_bind)
            (Packed53.rangeOne case4MRow_1599_bind))
          (Packed53.rangeSplit 1601
            (Packed53.rangeOne case4MRow_1600_bind)
            (Packed53.rangeOne case4MRow_1601_bind))))
      (Packed53.rangeSplit 1606
        (Packed53.rangeSplit 1604
          (Packed53.rangeSplit 1603
            (Packed53.rangeOne case4MRow_1602_bind)
            (Packed53.rangeOne case4MRow_1603_bind))
          (Packed53.rangeSplit 1605
            (Packed53.rangeOne case4MRow_1604_bind)
            (Packed53.rangeOne case4MRow_1605_bind)))
        (Packed53.rangeSplit 1608
          (Packed53.rangeSplit 1607
            (Packed53.rangeOne case4MRow_1606_bind)
            (Packed53.rangeOne case4MRow_1607_bind))
          (Packed53.rangeSplit 1609
            (Packed53.rangeOne case4MRow_1608_bind)
            (Packed53.rangeOne case4MRow_1609_bind)))))
    (Packed53.rangeSplit 1618
      (Packed53.rangeSplit 1614
        (Packed53.rangeSplit 1612
          (Packed53.rangeSplit 1611
            (Packed53.rangeOne case4MRow_1610_bind)
            (Packed53.rangeOne case4MRow_1611_bind))
          (Packed53.rangeSplit 1613
            (Packed53.rangeOne case4MRow_1612_bind)
            (Packed53.rangeOne case4MRow_1613_bind)))
        (Packed53.rangeSplit 1616
          (Packed53.rangeSplit 1615
            (Packed53.rangeOne case4MRow_1614_bind)
            (Packed53.rangeOne case4MRow_1615_bind))
          (Packed53.rangeSplit 1617
            (Packed53.rangeOne case4MRow_1616_bind)
            (Packed53.rangeOne case4MRow_1617_bind))))
      (Packed53.rangeSplit 1622
        (Packed53.rangeSplit 1620
          (Packed53.rangeSplit 1619
            (Packed53.rangeOne case4MRow_1618_bind)
            (Packed53.rangeOne case4MRow_1619_bind))
          (Packed53.rangeSplit 1621
            (Packed53.rangeOne case4MRow_1620_bind)
            (Packed53.rangeOne case4MRow_1621_bind)))
        (Packed53.rangeSplit 1624
          (Packed53.rangeSplit 1623
            (Packed53.rangeOne case4MRow_1622_bind)
            (Packed53.rangeOne case4MRow_1623_bind))
          (Packed53.rangeSplit 1625
            (Packed53.rangeOne case4MRow_1624_bind)
            (Packed53.rangeOne case4MRow_1625_bind))))))

theorem case4Row_ok_c46 (i : ℕ) (h1 : 1595 ≤ i) (h2 : i < 1626) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_46.getD (i - 1595) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1610
    (Packed53.rangeSplit 1602
      (Packed53.rangeSplit 1598
        (Packed53.rangeSplit 1596
          (Packed53.rangeOne case4Row_1595_ok)
          (Packed53.rangeSplit 1597
            (Packed53.rangeOne case4Row_1596_ok)
            (Packed53.rangeOne case4Row_1597_ok)))
        (Packed53.rangeSplit 1600
          (Packed53.rangeSplit 1599
            (Packed53.rangeOne case4Row_1598_ok)
            (Packed53.rangeOne case4Row_1599_ok))
          (Packed53.rangeSplit 1601
            (Packed53.rangeOne case4Row_1600_ok)
            (Packed53.rangeOne case4Row_1601_ok))))
      (Packed53.rangeSplit 1606
        (Packed53.rangeSplit 1604
          (Packed53.rangeSplit 1603
            (Packed53.rangeOne case4Row_1602_ok)
            (Packed53.rangeOne case4Row_1603_ok))
          (Packed53.rangeSplit 1605
            (Packed53.rangeOne case4Row_1604_ok)
            (Packed53.rangeOne case4Row_1605_ok)))
        (Packed53.rangeSplit 1608
          (Packed53.rangeSplit 1607
            (Packed53.rangeOne case4Row_1606_ok)
            (Packed53.rangeOne case4Row_1607_ok))
          (Packed53.rangeSplit 1609
            (Packed53.rangeOne case4Row_1608_ok)
            (Packed53.rangeOne case4Row_1609_ok)))))
    (Packed53.rangeSplit 1618
      (Packed53.rangeSplit 1614
        (Packed53.rangeSplit 1612
          (Packed53.rangeSplit 1611
            (Packed53.rangeOne case4Row_1610_ok)
            (Packed53.rangeOne case4Row_1611_ok))
          (Packed53.rangeSplit 1613
            (Packed53.rangeOne case4Row_1612_ok)
            (Packed53.rangeOne case4Row_1613_ok)))
        (Packed53.rangeSplit 1616
          (Packed53.rangeSplit 1615
            (Packed53.rangeOne case4Row_1614_ok)
            (Packed53.rangeOne case4Row_1615_ok))
          (Packed53.rangeSplit 1617
            (Packed53.rangeOne case4Row_1616_ok)
            (Packed53.rangeOne case4Row_1617_ok))))
      (Packed53.rangeSplit 1622
        (Packed53.rangeSplit 1620
          (Packed53.rangeSplit 1619
            (Packed53.rangeOne case4Row_1618_ok)
            (Packed53.rangeOne case4Row_1619_ok))
          (Packed53.rangeSplit 1621
            (Packed53.rangeOne case4Row_1620_ok)
            (Packed53.rangeOne case4Row_1621_ok)))
        (Packed53.rangeSplit 1624
          (Packed53.rangeSplit 1623
            (Packed53.rangeOne case4Row_1622_ok)
            (Packed53.rangeOne case4Row_1623_ok))
          (Packed53.rangeSplit 1625
            (Packed53.rangeOne case4Row_1624_ok)
            (Packed53.rangeOne case4Row_1625_ok))))))

end Conjectures.Erdos.P931
