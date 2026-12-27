module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_1626 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1626 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1626_bind : case4MRow_1626 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1626 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1626_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1626 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1626_ok : checkLimbsB 32 4294967296 1009 1664 1626 0 (spComb 0 case4MRow_1626 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1627 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1627_bind : case4MRow_1627 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1627_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1627 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1627_ok : checkLimbsB 32 4294967296 1009 1664 1627 0 (spComb 0 case4MRow_1627 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1628 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1628_bind : case4MRow_1628 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1628_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1628 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1628_ok : checkLimbsB 32 4294967296 1009 1664 1628 0 (spComb 0 case4MRow_1628 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1629 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1629_bind : case4MRow_1629 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1629_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1629 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1629_ok : checkLimbsB 32 4294967296 1009 1664 1629 0 (spComb 0 case4MRow_1629 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1630 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1630_bind : case4MRow_1630 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1630_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1630 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1630_ok : checkLimbsB 32 4294967296 1009 1664 1630 0 (spComb 0 case4MRow_1630 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1631 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1631_bind : case4MRow_1631 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1631_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1631 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1631_ok : checkLimbsB 32 4294967296 1009 1664 1631 0 (spComb 0 case4MRow_1631 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1632 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1632_bind : case4MRow_1632 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1632_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1632 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1632_ok : checkLimbsB 32 4294967296 1009 1664 1632 0 (spComb 0 case4MRow_1632 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1633 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1633_bind : case4MRow_1633 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1633_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1633 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1633_ok : checkLimbsB 32 4294967296 1009 1664 1633 0 (spComb 0 case4MRow_1633 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1634 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1634_bind : case4MRow_1634 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1634_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1634 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1634_ok : checkLimbsB 32 4294967296 1009 1664 1634 0 (spComb 0 case4MRow_1634 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1635 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1635_bind : case4MRow_1635 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1635_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1635 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1635_ok : checkLimbsB 32 4294967296 1009 1664 1635 0 (spComb 0 case4MRow_1635 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1636 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1636_bind : case4MRow_1636 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1636_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1636 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1636_ok : checkLimbsB 32 4294967296 1009 1664 1636 0 (spComb 0 case4MRow_1636 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1637 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1637_bind : case4MRow_1637 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1637_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1637 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1637_ok : checkLimbsB 32 4294967296 1009 1664 1637 0 (spComb 0 case4MRow_1637 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1638 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1638_bind : case4MRow_1638 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1638_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1638 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1638_ok : checkLimbsB 32 4294967296 1009 1664 1638 0 (spComb 0 case4MRow_1638 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1639 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1639_bind : case4MRow_1639 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1639_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1639 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1639_ok : checkLimbsB 32 4294967296 1009 1664 1639 0 (spComb 0 case4MRow_1639 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1640 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1640_bind : case4MRow_1640 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1640_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1640 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1640_ok : checkLimbsB 32 4294967296 1009 1664 1640 0 (spComb 0 case4MRow_1640 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1641 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1641_bind : case4MRow_1641 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1641_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1641 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1641_ok : checkLimbsB 32 4294967296 1009 1664 1641 0 (spComb 0 case4MRow_1641 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1642 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1642_bind : case4MRow_1642 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1642_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1642 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1642_ok : checkLimbsB 32 4294967296 1009 1664 1642 0 (spComb 0 case4MRow_1642 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1643 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1643_bind : case4MRow_1643 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1643_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1643 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1643_ok : checkLimbsB 32 4294967296 1009 1664 1643 0 (spComb 0 case4MRow_1643 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1644 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1644_bind : case4MRow_1644 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1644_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1644 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1644_ok : checkLimbsB 32 4294967296 1009 1664 1644 0 (spComb 0 case4MRow_1644 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1645 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1645_bind : case4MRow_1645 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1645_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1645 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1645_ok : checkLimbsB 32 4294967296 1009 1664 1645 0 (spComb 0 case4MRow_1645 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1646 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1646_bind : case4MRow_1646 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1646_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1646 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1646_ok : checkLimbsB 32 4294967296 1009 1664 1646 0 (spComb 0 case4MRow_1646 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1647 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1647_bind : case4MRow_1647 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1647_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1647 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1647_ok : checkLimbsB 32 4294967296 1009 1664 1647 0 (spComb 0 case4MRow_1647 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1648 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1648_bind : case4MRow_1648 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1648_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1648 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1648_ok : checkLimbsB 32 4294967296 1009 1664 1648 0 (spComb 0 case4MRow_1648 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1649 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1649 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1649_bind : case4MRow_1649 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1649 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1649_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1649 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1649_ok : checkLimbsB 32 4294967296 1009 1664 1649 0 (spComb 0 case4MRow_1649 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1650 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1650 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1650_bind : case4MRow_1650 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1650 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1650_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1650 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1650_ok : checkLimbsB 32 4294967296 1009 1664 1650 0 (spComb 0 case4MRow_1650 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1651 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1651 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1651_bind : case4MRow_1651 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1651 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1651_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1651 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1651_ok : checkLimbsB 32 4294967296 1009 1664 1651 0 (spComb 0 case4MRow_1651 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1652 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1652 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1652_bind : case4MRow_1652 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1652 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1652_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1652 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1652_ok : checkLimbsB 32 4294967296 1009 1664 1652 0 (spComb 0 case4MRow_1652 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1653 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1653 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1653_bind : case4MRow_1653 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1653 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1653_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1653 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1653_ok : checkLimbsB 32 4294967296 1009 1664 1653 0 (spComb 0 case4MRow_1653 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1654 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1654 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1654_bind : case4MRow_1654 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1654 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1654_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1654 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1654_ok : checkLimbsB 32 4294967296 1009 1664 1654 0 (spComb 0 case4MRow_1654 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1655 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1655 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1655_bind : case4MRow_1655 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1655 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1655_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1655 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1655_ok : checkLimbsB 32 4294967296 1009 1664 1655 0 (spComb 0 case4MRow_1655 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1656 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1656 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1656_bind : case4MRow_1656 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1656 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1656_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1656 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1656_ok : checkLimbsB 32 4294967296 1009 1664 1656 0 (spComb 0 case4MRow_1656 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1657 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1657 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1657_bind : case4MRow_1657 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1657 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1657_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1657 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1657_ok : checkLimbsB 32 4294967296 1009 1664 1657 0 (spComb 0 case4MRow_1657 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1658 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1658 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1658_bind : case4MRow_1658 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1658 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1658_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1658 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1658_ok : checkLimbsB 32 4294967296 1009 1664 1658 0 (spComb 0 case4MRow_1658 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1659 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1659 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1659_bind : case4MRow_1659 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1659 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1659_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1659 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1659_ok : checkLimbsB 32 4294967296 1009 1664 1659 0 (spComb 0 case4MRow_1659 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1660 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1660 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1660_bind : case4MRow_1660 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1660 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1660_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1660 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1660_ok : checkLimbsB 32 4294967296 1009 1664 1660 0 (spComb 0 case4MRow_1660 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1661 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1661 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1661_bind : case4MRow_1661 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1661 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1661_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1661 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1661_ok : checkLimbsB 32 4294967296 1009 1664 1661 0 (spComb 0 case4MRow_1661 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_47 : List (List ℕ) := [
  case4MRow_1626, case4MRow_1627, case4MRow_1628, case4MRow_1629, case4MRow_1630, case4MRow_1631, case4MRow_1632, case4MRow_1633,
  case4MRow_1634, case4MRow_1635, case4MRow_1636, case4MRow_1637, case4MRow_1638, case4MRow_1639, case4MRow_1640, case4MRow_1641,
  case4MRow_1642, case4MRow_1643, case4MRow_1644, case4MRow_1645, case4MRow_1646, case4MRow_1647, case4MRow_1648, case4MRow_1649,
  case4MRow_1650, case4MRow_1651, case4MRow_1652, case4MRow_1653, case4MRow_1654, case4MRow_1655, case4MRow_1656, case4MRow_1657,
  case4MRow_1658, case4MRow_1659, case4MRow_1660, case4MRow_1661
]
theorem case4MRows_47_len : case4MRows_47.length = 36 := by simp only [case4MRows_47, List.length_cons, List.length_nil]

theorem case4NBound_c47 (i : ℕ) (h1 : 1626 ≤ i) (h2 : i < 1662) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1644
    (Packed53.rangeSplit 1635
      (Packed53.rangeSplit 1630
        (Packed53.rangeSplit 1628
          (Packed53.rangeSplit 1627
            (Packed53.rangeOne case4NBound_1626_ok)
            (Packed53.rangeOne case4NBound_1627_ok))
          (Packed53.rangeSplit 1629
            (Packed53.rangeOne case4NBound_1628_ok)
            (Packed53.rangeOne case4NBound_1629_ok)))
        (Packed53.rangeSplit 1632
          (Packed53.rangeSplit 1631
            (Packed53.rangeOne case4NBound_1630_ok)
            (Packed53.rangeOne case4NBound_1631_ok))
          (Packed53.rangeSplit 1633
            (Packed53.rangeOne case4NBound_1632_ok)
            (Packed53.rangeSplit 1634
              (Packed53.rangeOne case4NBound_1633_ok)
              (Packed53.rangeOne case4NBound_1634_ok)))))
      (Packed53.rangeSplit 1639
        (Packed53.rangeSplit 1637
          (Packed53.rangeSplit 1636
            (Packed53.rangeOne case4NBound_1635_ok)
            (Packed53.rangeOne case4NBound_1636_ok))
          (Packed53.rangeSplit 1638
            (Packed53.rangeOne case4NBound_1637_ok)
            (Packed53.rangeOne case4NBound_1638_ok)))
        (Packed53.rangeSplit 1641
          (Packed53.rangeSplit 1640
            (Packed53.rangeOne case4NBound_1639_ok)
            (Packed53.rangeOne case4NBound_1640_ok))
          (Packed53.rangeSplit 1642
            (Packed53.rangeOne case4NBound_1641_ok)
            (Packed53.rangeSplit 1643
              (Packed53.rangeOne case4NBound_1642_ok)
              (Packed53.rangeOne case4NBound_1643_ok))))))
    (Packed53.rangeSplit 1653
      (Packed53.rangeSplit 1648
        (Packed53.rangeSplit 1646
          (Packed53.rangeSplit 1645
            (Packed53.rangeOne case4NBound_1644_ok)
            (Packed53.rangeOne case4NBound_1645_ok))
          (Packed53.rangeSplit 1647
            (Packed53.rangeOne case4NBound_1646_ok)
            (Packed53.rangeOne case4NBound_1647_ok)))
        (Packed53.rangeSplit 1650
          (Packed53.rangeSplit 1649
            (Packed53.rangeOne case4NBound_1648_ok)
            (Packed53.rangeOne case4NBound_1649_ok))
          (Packed53.rangeSplit 1651
            (Packed53.rangeOne case4NBound_1650_ok)
            (Packed53.rangeSplit 1652
              (Packed53.rangeOne case4NBound_1651_ok)
              (Packed53.rangeOne case4NBound_1652_ok)))))
      (Packed53.rangeSplit 1657
        (Packed53.rangeSplit 1655
          (Packed53.rangeSplit 1654
            (Packed53.rangeOne case4NBound_1653_ok)
            (Packed53.rangeOne case4NBound_1654_ok))
          (Packed53.rangeSplit 1656
            (Packed53.rangeOne case4NBound_1655_ok)
            (Packed53.rangeOne case4NBound_1656_ok)))
        (Packed53.rangeSplit 1659
          (Packed53.rangeSplit 1658
            (Packed53.rangeOne case4NBound_1657_ok)
            (Packed53.rangeOne case4NBound_1658_ok))
          (Packed53.rangeSplit 1660
            (Packed53.rangeOne case4NBound_1659_ok)
            (Packed53.rangeSplit 1661
              (Packed53.rangeOne case4NBound_1660_ok)
              (Packed53.rangeOne case4NBound_1661_ok)))))))

theorem case4MRow_bind_c47 (i : ℕ) (h1 : 1626 ≤ i) (h2 : i < 1662) :
    case4MRows_47.getD (i - 1626) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1644
    (Packed53.rangeSplit 1635
      (Packed53.rangeSplit 1630
        (Packed53.rangeSplit 1628
          (Packed53.rangeSplit 1627
            (Packed53.rangeOne case4MRow_1626_bind)
            (Packed53.rangeOne case4MRow_1627_bind))
          (Packed53.rangeSplit 1629
            (Packed53.rangeOne case4MRow_1628_bind)
            (Packed53.rangeOne case4MRow_1629_bind)))
        (Packed53.rangeSplit 1632
          (Packed53.rangeSplit 1631
            (Packed53.rangeOne case4MRow_1630_bind)
            (Packed53.rangeOne case4MRow_1631_bind))
          (Packed53.rangeSplit 1633
            (Packed53.rangeOne case4MRow_1632_bind)
            (Packed53.rangeSplit 1634
              (Packed53.rangeOne case4MRow_1633_bind)
              (Packed53.rangeOne case4MRow_1634_bind)))))
      (Packed53.rangeSplit 1639
        (Packed53.rangeSplit 1637
          (Packed53.rangeSplit 1636
            (Packed53.rangeOne case4MRow_1635_bind)
            (Packed53.rangeOne case4MRow_1636_bind))
          (Packed53.rangeSplit 1638
            (Packed53.rangeOne case4MRow_1637_bind)
            (Packed53.rangeOne case4MRow_1638_bind)))
        (Packed53.rangeSplit 1641
          (Packed53.rangeSplit 1640
            (Packed53.rangeOne case4MRow_1639_bind)
            (Packed53.rangeOne case4MRow_1640_bind))
          (Packed53.rangeSplit 1642
            (Packed53.rangeOne case4MRow_1641_bind)
            (Packed53.rangeSplit 1643
              (Packed53.rangeOne case4MRow_1642_bind)
              (Packed53.rangeOne case4MRow_1643_bind))))))
    (Packed53.rangeSplit 1653
      (Packed53.rangeSplit 1648
        (Packed53.rangeSplit 1646
          (Packed53.rangeSplit 1645
            (Packed53.rangeOne case4MRow_1644_bind)
            (Packed53.rangeOne case4MRow_1645_bind))
          (Packed53.rangeSplit 1647
            (Packed53.rangeOne case4MRow_1646_bind)
            (Packed53.rangeOne case4MRow_1647_bind)))
        (Packed53.rangeSplit 1650
          (Packed53.rangeSplit 1649
            (Packed53.rangeOne case4MRow_1648_bind)
            (Packed53.rangeOne case4MRow_1649_bind))
          (Packed53.rangeSplit 1651
            (Packed53.rangeOne case4MRow_1650_bind)
            (Packed53.rangeSplit 1652
              (Packed53.rangeOne case4MRow_1651_bind)
              (Packed53.rangeOne case4MRow_1652_bind)))))
      (Packed53.rangeSplit 1657
        (Packed53.rangeSplit 1655
          (Packed53.rangeSplit 1654
            (Packed53.rangeOne case4MRow_1653_bind)
            (Packed53.rangeOne case4MRow_1654_bind))
          (Packed53.rangeSplit 1656
            (Packed53.rangeOne case4MRow_1655_bind)
            (Packed53.rangeOne case4MRow_1656_bind)))
        (Packed53.rangeSplit 1659
          (Packed53.rangeSplit 1658
            (Packed53.rangeOne case4MRow_1657_bind)
            (Packed53.rangeOne case4MRow_1658_bind))
          (Packed53.rangeSplit 1660
            (Packed53.rangeOne case4MRow_1659_bind)
            (Packed53.rangeSplit 1661
              (Packed53.rangeOne case4MRow_1660_bind)
              (Packed53.rangeOne case4MRow_1661_bind)))))))

theorem case4Row_ok_c47 (i : ℕ) (h1 : 1626 ≤ i) (h2 : i < 1662) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_47.getD (i - 1626) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1644
    (Packed53.rangeSplit 1635
      (Packed53.rangeSplit 1630
        (Packed53.rangeSplit 1628
          (Packed53.rangeSplit 1627
            (Packed53.rangeOne case4Row_1626_ok)
            (Packed53.rangeOne case4Row_1627_ok))
          (Packed53.rangeSplit 1629
            (Packed53.rangeOne case4Row_1628_ok)
            (Packed53.rangeOne case4Row_1629_ok)))
        (Packed53.rangeSplit 1632
          (Packed53.rangeSplit 1631
            (Packed53.rangeOne case4Row_1630_ok)
            (Packed53.rangeOne case4Row_1631_ok))
          (Packed53.rangeSplit 1633
            (Packed53.rangeOne case4Row_1632_ok)
            (Packed53.rangeSplit 1634
              (Packed53.rangeOne case4Row_1633_ok)
              (Packed53.rangeOne case4Row_1634_ok)))))
      (Packed53.rangeSplit 1639
        (Packed53.rangeSplit 1637
          (Packed53.rangeSplit 1636
            (Packed53.rangeOne case4Row_1635_ok)
            (Packed53.rangeOne case4Row_1636_ok))
          (Packed53.rangeSplit 1638
            (Packed53.rangeOne case4Row_1637_ok)
            (Packed53.rangeOne case4Row_1638_ok)))
        (Packed53.rangeSplit 1641
          (Packed53.rangeSplit 1640
            (Packed53.rangeOne case4Row_1639_ok)
            (Packed53.rangeOne case4Row_1640_ok))
          (Packed53.rangeSplit 1642
            (Packed53.rangeOne case4Row_1641_ok)
            (Packed53.rangeSplit 1643
              (Packed53.rangeOne case4Row_1642_ok)
              (Packed53.rangeOne case4Row_1643_ok))))))
    (Packed53.rangeSplit 1653
      (Packed53.rangeSplit 1648
        (Packed53.rangeSplit 1646
          (Packed53.rangeSplit 1645
            (Packed53.rangeOne case4Row_1644_ok)
            (Packed53.rangeOne case4Row_1645_ok))
          (Packed53.rangeSplit 1647
            (Packed53.rangeOne case4Row_1646_ok)
            (Packed53.rangeOne case4Row_1647_ok)))
        (Packed53.rangeSplit 1650
          (Packed53.rangeSplit 1649
            (Packed53.rangeOne case4Row_1648_ok)
            (Packed53.rangeOne case4Row_1649_ok))
          (Packed53.rangeSplit 1651
            (Packed53.rangeOne case4Row_1650_ok)
            (Packed53.rangeSplit 1652
              (Packed53.rangeOne case4Row_1651_ok)
              (Packed53.rangeOne case4Row_1652_ok)))))
      (Packed53.rangeSplit 1657
        (Packed53.rangeSplit 1655
          (Packed53.rangeSplit 1654
            (Packed53.rangeOne case4Row_1653_ok)
            (Packed53.rangeOne case4Row_1654_ok))
          (Packed53.rangeSplit 1656
            (Packed53.rangeOne case4Row_1655_ok)
            (Packed53.rangeOne case4Row_1656_ok)))
        (Packed53.rangeSplit 1659
          (Packed53.rangeSplit 1658
            (Packed53.rangeOne case4Row_1657_ok)
            (Packed53.rangeOne case4Row_1658_ok))
          (Packed53.rangeSplit 1660
            (Packed53.rangeOne case4Row_1659_ok)
            (Packed53.rangeSplit 1661
              (Packed53.rangeOne case4Row_1660_ok)
              (Packed53.rangeOne case4Row_1661_ok)))))))

end Conjectures.Erdos.P931
