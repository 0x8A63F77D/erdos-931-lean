module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_1614 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1614 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1614_bind : case3MRow_1614 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1614 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1614_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1614 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1614_ok : checkLimbsB 32 4294967296 1009 1649 1614 0 (spComb 0 case3MRow_1614 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1615 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1615 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1615_bind : case3MRow_1615 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1615 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1615_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1615 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1615_ok : checkLimbsB 32 4294967296 1009 1649 1615 0 (spComb 0 case3MRow_1615 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1616 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1616 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1616_bind : case3MRow_1616 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1616 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1616_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1616 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1616_ok : checkLimbsB 32 4294967296 1009 1649 1616 0 (spComb 0 case3MRow_1616 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1617 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1617 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1617_bind : case3MRow_1617 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1617 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1617_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1617 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1617_ok : checkLimbsB 32 4294967296 1009 1649 1617 0 (spComb 0 case3MRow_1617 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1618 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1618 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1618_bind : case3MRow_1618 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1618 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1618_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1618 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1618_ok : checkLimbsB 32 4294967296 1009 1649 1618 0 (spComb 0 case3MRow_1618 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1619 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1619_bind : case3MRow_1619 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1619_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1619 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1619_ok : checkLimbsB 32 4294967296 1009 1649 1619 0 (spComb 0 case3MRow_1619 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1620 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1620_bind : case3MRow_1620 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1620_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1620 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1620_ok : checkLimbsB 32 4294967296 1009 1649 1620 0 (spComb 0 case3MRow_1620 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1621 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1621_bind : case3MRow_1621 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1621_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1621 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1621_ok : checkLimbsB 32 4294967296 1009 1649 1621 0 (spComb 0 case3MRow_1621 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1622 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1622_bind : case3MRow_1622 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1622_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1622 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1622_ok : checkLimbsB 32 4294967296 1009 1649 1622 0 (spComb 0 case3MRow_1622 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1623 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1623_bind : case3MRow_1623 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1623_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1623 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1623_ok : checkLimbsB 32 4294967296 1009 1649 1623 0 (spComb 0 case3MRow_1623 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1624 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1624 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1624_bind : case3MRow_1624 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1624 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1624_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1624 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1624_ok : checkLimbsB 32 4294967296 1009 1649 1624 0 (spComb 0 case3MRow_1624 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1625 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1625 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1625_bind : case3MRow_1625 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1625 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1625_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1625 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1625_ok : checkLimbsB 32 4294967296 1009 1649 1625 0 (spComb 0 case3MRow_1625 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1626 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1626 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1626_bind : case3MRow_1626 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1626 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1626_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1626 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1626_ok : checkLimbsB 32 4294967296 1009 1649 1626 0 (spComb 0 case3MRow_1626 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1627 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1627_bind : case3MRow_1627 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1627_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1627 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1627_ok : checkLimbsB 32 4294967296 1009 1649 1627 0 (spComb 0 case3MRow_1627 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1628 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1628_bind : case3MRow_1628 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1628_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1628 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1628_ok : checkLimbsB 32 4294967296 1009 1649 1628 0 (spComb 0 case3MRow_1628 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1629 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1629_bind : case3MRow_1629 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1629_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1629 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1629_ok : checkLimbsB 32 4294967296 1009 1649 1629 0 (spComb 0 case3MRow_1629 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1630 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1630_bind : case3MRow_1630 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1630_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1630 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1630_ok : checkLimbsB 32 4294967296 1009 1649 1630 0 (spComb 0 case3MRow_1630 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1631 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1631_bind : case3MRow_1631 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1631_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1631 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1631_ok : checkLimbsB 32 4294967296 1009 1649 1631 0 (spComb 0 case3MRow_1631 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1632 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1632_bind : case3MRow_1632 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1632_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1632 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1632_ok : checkLimbsB 32 4294967296 1009 1649 1632 0 (spComb 0 case3MRow_1632 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1633 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1633_bind : case3MRow_1633 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1633_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1633 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1633_ok : checkLimbsB 32 4294967296 1009 1649 1633 0 (spComb 0 case3MRow_1633 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1634 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1634_bind : case3MRow_1634 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1634_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1634 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1634_ok : checkLimbsB 32 4294967296 1009 1649 1634 0 (spComb 0 case3MRow_1634 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1635 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1635_bind : case3MRow_1635 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1635_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1635 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1635_ok : checkLimbsB 32 4294967296 1009 1649 1635 0 (spComb 0 case3MRow_1635 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1636 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1636_bind : case3MRow_1636 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1636_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1636 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1636_ok : checkLimbsB 32 4294967296 1009 1649 1636 0 (spComb 0 case3MRow_1636 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1637 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1637_bind : case3MRow_1637 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1637_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1637 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1637_ok : checkLimbsB 32 4294967296 1009 1649 1637 0 (spComb 0 case3MRow_1637 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1638 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1638_bind : case3MRow_1638 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1638_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1638 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1638_ok : checkLimbsB 32 4294967296 1009 1649 1638 0 (spComb 0 case3MRow_1638 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1639 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1639_bind : case3MRow_1639 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1639_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1639 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1639_ok : checkLimbsB 32 4294967296 1009 1649 1639 0 (spComb 0 case3MRow_1639 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1640 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1640_bind : case3MRow_1640 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1640_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1640 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1640_ok : checkLimbsB 32 4294967296 1009 1649 1640 0 (spComb 0 case3MRow_1640 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1641 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1641_bind : case3MRow_1641 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1641_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1641 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1641_ok : checkLimbsB 32 4294967296 1009 1649 1641 0 (spComb 0 case3MRow_1641 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1642 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1642_bind : case3MRow_1642 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1642_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1642 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1642_ok : checkLimbsB 32 4294967296 1009 1649 1642 0 (spComb 0 case3MRow_1642 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1643 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1643_bind : case3MRow_1643 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1643_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1643 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1643_ok : checkLimbsB 32 4294967296 1009 1649 1643 0 (spComb 0 case3MRow_1643 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1644 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1644_bind : case3MRow_1644 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1644_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1644 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1644_ok : checkLimbsB 32 4294967296 1009 1649 1644 0 (spComb 0 case3MRow_1644 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1645 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1645_bind : case3MRow_1645 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1645_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1645 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1645_ok : checkLimbsB 32 4294967296 1009 1649 1645 0 (spComb 0 case3MRow_1645 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1646 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1646_bind : case3MRow_1646 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1646_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1646 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1646_ok : checkLimbsB 32 4294967296 1009 1649 1646 0 (spComb 0 case3MRow_1646 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1647 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1647_bind : case3MRow_1647 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1647_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1647 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1647_ok : checkLimbsB 32 4294967296 1009 1649 1647 0 (spComb 0 case3MRow_1647 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_50 : List (List ℕ) := [
  case3MRow_1614, case3MRow_1615, case3MRow_1616, case3MRow_1617, case3MRow_1618, case3MRow_1619, case3MRow_1620, case3MRow_1621,
  case3MRow_1622, case3MRow_1623, case3MRow_1624, case3MRow_1625, case3MRow_1626, case3MRow_1627, case3MRow_1628, case3MRow_1629,
  case3MRow_1630, case3MRow_1631, case3MRow_1632, case3MRow_1633, case3MRow_1634, case3MRow_1635, case3MRow_1636, case3MRow_1637,
  case3MRow_1638, case3MRow_1639, case3MRow_1640, case3MRow_1641, case3MRow_1642, case3MRow_1643, case3MRow_1644, case3MRow_1645,
  case3MRow_1646, case3MRow_1647
]
theorem case3MRows_50_len : case3MRows_50.length = 34 := by simp only [case3MRows_50, List.length_cons, List.length_nil]

theorem case3NBound_c50 (i : ℕ) (h1 : 1614 ≤ i) (h2 : i < 1648) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1631
    (Packed53.rangeSplit 1622
      (Packed53.rangeSplit 1618
        (Packed53.rangeSplit 1616
          (Packed53.rangeSplit 1615
            (Packed53.rangeOne case3NBound_1614_ok)
            (Packed53.rangeOne case3NBound_1615_ok))
          (Packed53.rangeSplit 1617
            (Packed53.rangeOne case3NBound_1616_ok)
            (Packed53.rangeOne case3NBound_1617_ok)))
        (Packed53.rangeSplit 1620
          (Packed53.rangeSplit 1619
            (Packed53.rangeOne case3NBound_1618_ok)
            (Packed53.rangeOne case3NBound_1619_ok))
          (Packed53.rangeSplit 1621
            (Packed53.rangeOne case3NBound_1620_ok)
            (Packed53.rangeOne case3NBound_1621_ok))))
      (Packed53.rangeSplit 1626
        (Packed53.rangeSplit 1624
          (Packed53.rangeSplit 1623
            (Packed53.rangeOne case3NBound_1622_ok)
            (Packed53.rangeOne case3NBound_1623_ok))
          (Packed53.rangeSplit 1625
            (Packed53.rangeOne case3NBound_1624_ok)
            (Packed53.rangeOne case3NBound_1625_ok)))
        (Packed53.rangeSplit 1628
          (Packed53.rangeSplit 1627
            (Packed53.rangeOne case3NBound_1626_ok)
            (Packed53.rangeOne case3NBound_1627_ok))
          (Packed53.rangeSplit 1629
            (Packed53.rangeOne case3NBound_1628_ok)
            (Packed53.rangeSplit 1630
              (Packed53.rangeOne case3NBound_1629_ok)
              (Packed53.rangeOne case3NBound_1630_ok))))))
    (Packed53.rangeSplit 1639
      (Packed53.rangeSplit 1635
        (Packed53.rangeSplit 1633
          (Packed53.rangeSplit 1632
            (Packed53.rangeOne case3NBound_1631_ok)
            (Packed53.rangeOne case3NBound_1632_ok))
          (Packed53.rangeSplit 1634
            (Packed53.rangeOne case3NBound_1633_ok)
            (Packed53.rangeOne case3NBound_1634_ok)))
        (Packed53.rangeSplit 1637
          (Packed53.rangeSplit 1636
            (Packed53.rangeOne case3NBound_1635_ok)
            (Packed53.rangeOne case3NBound_1636_ok))
          (Packed53.rangeSplit 1638
            (Packed53.rangeOne case3NBound_1637_ok)
            (Packed53.rangeOne case3NBound_1638_ok))))
      (Packed53.rangeSplit 1643
        (Packed53.rangeSplit 1641
          (Packed53.rangeSplit 1640
            (Packed53.rangeOne case3NBound_1639_ok)
            (Packed53.rangeOne case3NBound_1640_ok))
          (Packed53.rangeSplit 1642
            (Packed53.rangeOne case3NBound_1641_ok)
            (Packed53.rangeOne case3NBound_1642_ok)))
        (Packed53.rangeSplit 1645
          (Packed53.rangeSplit 1644
            (Packed53.rangeOne case3NBound_1643_ok)
            (Packed53.rangeOne case3NBound_1644_ok))
          (Packed53.rangeSplit 1646
            (Packed53.rangeOne case3NBound_1645_ok)
            (Packed53.rangeSplit 1647
              (Packed53.rangeOne case3NBound_1646_ok)
              (Packed53.rangeOne case3NBound_1647_ok)))))))

theorem case3MRow_bind_c50 (i : ℕ) (h1 : 1614 ≤ i) (h2 : i < 1648) :
    case3MRows_50.getD (i - 1614) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1631
    (Packed53.rangeSplit 1622
      (Packed53.rangeSplit 1618
        (Packed53.rangeSplit 1616
          (Packed53.rangeSplit 1615
            (Packed53.rangeOne case3MRow_1614_bind)
            (Packed53.rangeOne case3MRow_1615_bind))
          (Packed53.rangeSplit 1617
            (Packed53.rangeOne case3MRow_1616_bind)
            (Packed53.rangeOne case3MRow_1617_bind)))
        (Packed53.rangeSplit 1620
          (Packed53.rangeSplit 1619
            (Packed53.rangeOne case3MRow_1618_bind)
            (Packed53.rangeOne case3MRow_1619_bind))
          (Packed53.rangeSplit 1621
            (Packed53.rangeOne case3MRow_1620_bind)
            (Packed53.rangeOne case3MRow_1621_bind))))
      (Packed53.rangeSplit 1626
        (Packed53.rangeSplit 1624
          (Packed53.rangeSplit 1623
            (Packed53.rangeOne case3MRow_1622_bind)
            (Packed53.rangeOne case3MRow_1623_bind))
          (Packed53.rangeSplit 1625
            (Packed53.rangeOne case3MRow_1624_bind)
            (Packed53.rangeOne case3MRow_1625_bind)))
        (Packed53.rangeSplit 1628
          (Packed53.rangeSplit 1627
            (Packed53.rangeOne case3MRow_1626_bind)
            (Packed53.rangeOne case3MRow_1627_bind))
          (Packed53.rangeSplit 1629
            (Packed53.rangeOne case3MRow_1628_bind)
            (Packed53.rangeSplit 1630
              (Packed53.rangeOne case3MRow_1629_bind)
              (Packed53.rangeOne case3MRow_1630_bind))))))
    (Packed53.rangeSplit 1639
      (Packed53.rangeSplit 1635
        (Packed53.rangeSplit 1633
          (Packed53.rangeSplit 1632
            (Packed53.rangeOne case3MRow_1631_bind)
            (Packed53.rangeOne case3MRow_1632_bind))
          (Packed53.rangeSplit 1634
            (Packed53.rangeOne case3MRow_1633_bind)
            (Packed53.rangeOne case3MRow_1634_bind)))
        (Packed53.rangeSplit 1637
          (Packed53.rangeSplit 1636
            (Packed53.rangeOne case3MRow_1635_bind)
            (Packed53.rangeOne case3MRow_1636_bind))
          (Packed53.rangeSplit 1638
            (Packed53.rangeOne case3MRow_1637_bind)
            (Packed53.rangeOne case3MRow_1638_bind))))
      (Packed53.rangeSplit 1643
        (Packed53.rangeSplit 1641
          (Packed53.rangeSplit 1640
            (Packed53.rangeOne case3MRow_1639_bind)
            (Packed53.rangeOne case3MRow_1640_bind))
          (Packed53.rangeSplit 1642
            (Packed53.rangeOne case3MRow_1641_bind)
            (Packed53.rangeOne case3MRow_1642_bind)))
        (Packed53.rangeSplit 1645
          (Packed53.rangeSplit 1644
            (Packed53.rangeOne case3MRow_1643_bind)
            (Packed53.rangeOne case3MRow_1644_bind))
          (Packed53.rangeSplit 1646
            (Packed53.rangeOne case3MRow_1645_bind)
            (Packed53.rangeSplit 1647
              (Packed53.rangeOne case3MRow_1646_bind)
              (Packed53.rangeOne case3MRow_1647_bind)))))))

theorem case3Row_ok_c50 (i : ℕ) (h1 : 1614 ≤ i) (h2 : i < 1648) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_50.getD (i - 1614) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1631
    (Packed53.rangeSplit 1622
      (Packed53.rangeSplit 1618
        (Packed53.rangeSplit 1616
          (Packed53.rangeSplit 1615
            (Packed53.rangeOne case3Row_1614_ok)
            (Packed53.rangeOne case3Row_1615_ok))
          (Packed53.rangeSplit 1617
            (Packed53.rangeOne case3Row_1616_ok)
            (Packed53.rangeOne case3Row_1617_ok)))
        (Packed53.rangeSplit 1620
          (Packed53.rangeSplit 1619
            (Packed53.rangeOne case3Row_1618_ok)
            (Packed53.rangeOne case3Row_1619_ok))
          (Packed53.rangeSplit 1621
            (Packed53.rangeOne case3Row_1620_ok)
            (Packed53.rangeOne case3Row_1621_ok))))
      (Packed53.rangeSplit 1626
        (Packed53.rangeSplit 1624
          (Packed53.rangeSplit 1623
            (Packed53.rangeOne case3Row_1622_ok)
            (Packed53.rangeOne case3Row_1623_ok))
          (Packed53.rangeSplit 1625
            (Packed53.rangeOne case3Row_1624_ok)
            (Packed53.rangeOne case3Row_1625_ok)))
        (Packed53.rangeSplit 1628
          (Packed53.rangeSplit 1627
            (Packed53.rangeOne case3Row_1626_ok)
            (Packed53.rangeOne case3Row_1627_ok))
          (Packed53.rangeSplit 1629
            (Packed53.rangeOne case3Row_1628_ok)
            (Packed53.rangeSplit 1630
              (Packed53.rangeOne case3Row_1629_ok)
              (Packed53.rangeOne case3Row_1630_ok))))))
    (Packed53.rangeSplit 1639
      (Packed53.rangeSplit 1635
        (Packed53.rangeSplit 1633
          (Packed53.rangeSplit 1632
            (Packed53.rangeOne case3Row_1631_ok)
            (Packed53.rangeOne case3Row_1632_ok))
          (Packed53.rangeSplit 1634
            (Packed53.rangeOne case3Row_1633_ok)
            (Packed53.rangeOne case3Row_1634_ok)))
        (Packed53.rangeSplit 1637
          (Packed53.rangeSplit 1636
            (Packed53.rangeOne case3Row_1635_ok)
            (Packed53.rangeOne case3Row_1636_ok))
          (Packed53.rangeSplit 1638
            (Packed53.rangeOne case3Row_1637_ok)
            (Packed53.rangeOne case3Row_1638_ok))))
      (Packed53.rangeSplit 1643
        (Packed53.rangeSplit 1641
          (Packed53.rangeSplit 1640
            (Packed53.rangeOne case3Row_1639_ok)
            (Packed53.rangeOne case3Row_1640_ok))
          (Packed53.rangeSplit 1642
            (Packed53.rangeOne case3Row_1641_ok)
            (Packed53.rangeOne case3Row_1642_ok)))
        (Packed53.rangeSplit 1645
          (Packed53.rangeSplit 1644
            (Packed53.rangeOne case3Row_1643_ok)
            (Packed53.rangeOne case3Row_1644_ok))
          (Packed53.rangeSplit 1646
            (Packed53.rangeOne case3Row_1645_ok)
            (Packed53.rangeSplit 1647
              (Packed53.rangeOne case3Row_1646_ok)
              (Packed53.rangeOne case3Row_1647_ok)))))))

end Conjectures.Erdos.P931
