module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1610 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1610 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1610_bind : case9MRow_1610 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1610 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1610_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1610 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1610_ok : checkLimbsB 32 4294967296 1009 1919 1610 0 (spComb 0 case9MRow_1610 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1611 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1611 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1611_bind : case9MRow_1611 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1611 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1611_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1611 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1611_ok : checkLimbsB 32 4294967296 1009 1919 1611 0 (spComb 0 case9MRow_1611 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1612 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1612 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1612_bind : case9MRow_1612 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1612 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1612_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1612 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1612_ok : checkLimbsB 32 4294967296 1009 1919 1612 0 (spComb 0 case9MRow_1612 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1613 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1613 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1613_bind : case9MRow_1613 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1613 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1613_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1613 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1613_ok : checkLimbsB 32 4294967296 1009 1919 1613 0 (spComb 0 case9MRow_1613 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1614 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1614 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1614_bind : case9MRow_1614 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1614 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1614_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1614 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1614_ok : checkLimbsB 32 4294967296 1009 1919 1614 0 (spComb 0 case9MRow_1614 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1615 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1615 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1615_bind : case9MRow_1615 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1615 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1615_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1615 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1615_ok : checkLimbsB 32 4294967296 1009 1919 1615 0 (spComb 0 case9MRow_1615 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1616 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1616 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1616_bind : case9MRow_1616 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1616 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1616_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1616 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1616_ok : checkLimbsB 32 4294967296 1009 1919 1616 0 (spComb 0 case9MRow_1616 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1617 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1617 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1617_bind : case9MRow_1617 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1617 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1617_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1617 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1617_ok : checkLimbsB 32 4294967296 1009 1919 1617 0 (spComb 0 case9MRow_1617 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1618 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1618 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1618_bind : case9MRow_1618 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1618 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1618_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1618 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1618_ok : checkLimbsB 32 4294967296 1009 1919 1618 0 (spComb 0 case9MRow_1618 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1619 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1619_bind : case9MRow_1619 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1619_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1619 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1619_ok : checkLimbsB 32 4294967296 1009 1919 1619 0 (spComb 0 case9MRow_1619 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1620 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1620_bind : case9MRow_1620 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1620_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1620 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1620_ok : checkLimbsB 32 4294967296 1009 1919 1620 0 (spComb 0 case9MRow_1620 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1621 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1621_bind : case9MRow_1621 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1621_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1621 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1621_ok : checkLimbsB 32 4294967296 1009 1919 1621 0 (spComb 0 case9MRow_1621 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1622 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1622_bind : case9MRow_1622 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1622_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1622 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1622_ok : checkLimbsB 32 4294967296 1009 1919 1622 0 (spComb 0 case9MRow_1622 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1623 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1623_bind : case9MRow_1623 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1623_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1623 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1623_ok : checkLimbsB 32 4294967296 1009 1919 1623 0 (spComb 0 case9MRow_1623 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1624 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1624 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1624_bind : case9MRow_1624 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1624 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1624_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1624 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1624_ok : checkLimbsB 32 4294967296 1009 1919 1624 0 (spComb 0 case9MRow_1624 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1625 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1625 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1625_bind : case9MRow_1625 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1625 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1625_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1625 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1625_ok : checkLimbsB 32 4294967296 1009 1919 1625 0 (spComb 0 case9MRow_1625 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1626 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1626 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1626_bind : case9MRow_1626 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1626 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1626_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1626 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1626_ok : checkLimbsB 32 4294967296 1009 1919 1626 0 (spComb 0 case9MRow_1626 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1627 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1627_bind : case9MRow_1627 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1627_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1627 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1627_ok : checkLimbsB 32 4294967296 1009 1919 1627 0 (spComb 0 case9MRow_1627 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1628 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1628_bind : case9MRow_1628 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1628_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1628 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1628_ok : checkLimbsB 32 4294967296 1009 1919 1628 0 (spComb 0 case9MRow_1628 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1629 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1629_bind : case9MRow_1629 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1629_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1629 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1629_ok : checkLimbsB 32 4294967296 1009 1919 1629 0 (spComb 0 case9MRow_1629 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1630 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1630_bind : case9MRow_1630 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1630_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1630 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1630_ok : checkLimbsB 32 4294967296 1009 1919 1630 0 (spComb 0 case9MRow_1630 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1631 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1631_bind : case9MRow_1631 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1631_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1631 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1631_ok : checkLimbsB 32 4294967296 1009 1919 1631 0 (spComb 0 case9MRow_1631 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1632 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1632_bind : case9MRow_1632 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1632_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1632 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1632_ok : checkLimbsB 32 4294967296 1009 1919 1632 0 (spComb 0 case9MRow_1632 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1633 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1633_bind : case9MRow_1633 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1633_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1633 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1633_ok : checkLimbsB 32 4294967296 1009 1919 1633 0 (spComb 0 case9MRow_1633 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1634 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1634_bind : case9MRow_1634 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1634_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1634 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1634_ok : checkLimbsB 32 4294967296 1009 1919 1634 0 (spComb 0 case9MRow_1634 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1635 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1635_bind : case9MRow_1635 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1635_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1635 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1635_ok : checkLimbsB 32 4294967296 1009 1919 1635 0 (spComb 0 case9MRow_1635 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1636 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1636_bind : case9MRow_1636 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1636_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1636 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1636_ok : checkLimbsB 32 4294967296 1009 1919 1636 0 (spComb 0 case9MRow_1636 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1637 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1637_bind : case9MRow_1637 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1637_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1637 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1637_ok : checkLimbsB 32 4294967296 1009 1919 1637 0 (spComb 0 case9MRow_1637 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1638 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1638_bind : case9MRow_1638 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1638_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1638 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1638_ok : checkLimbsB 32 4294967296 1009 1919 1638 0 (spComb 0 case9MRow_1638 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1639 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1639_bind : case9MRow_1639 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1639_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1639 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1639_ok : checkLimbsB 32 4294967296 1009 1919 1639 0 (spComb 0 case9MRow_1639 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1640 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1640_bind : case9MRow_1640 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1640_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1640 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1640_ok : checkLimbsB 32 4294967296 1009 1919 1640 0 (spComb 0 case9MRow_1640 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
