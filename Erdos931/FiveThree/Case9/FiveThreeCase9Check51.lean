module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1681 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1681 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1681_bind : case9MRow_1681 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1681 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1681_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1681 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1681_ok : checkLimbsB 32 4294967296 1009 1919 1681 0 (spComb 0 case9MRow_1681 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1682 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1682 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1682_bind : case9MRow_1682 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1682 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1682_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1682 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1682_ok : checkLimbsB 32 4294967296 1009 1919 1682 0 (spComb 0 case9MRow_1682 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1683 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1683 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1683_bind : case9MRow_1683 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1683 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1683_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1683 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1683_ok : checkLimbsB 32 4294967296 1009 1919 1683 0 (spComb 0 case9MRow_1683 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1684 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1684 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1684_bind : case9MRow_1684 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1684 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1684_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1684 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1684_ok : checkLimbsB 32 4294967296 1009 1919 1684 0 (spComb 0 case9MRow_1684 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1685 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1685 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1685_bind : case9MRow_1685 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1685 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1685_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1685 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1685_ok : checkLimbsB 32 4294967296 1009 1919 1685 0 (spComb 0 case9MRow_1685 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1686 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1686 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1686_bind : case9MRow_1686 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1686 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1686_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1686 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1686_ok : checkLimbsB 32 4294967296 1009 1919 1686 0 (spComb 0 case9MRow_1686 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1687 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1687 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1687_bind : case9MRow_1687 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1687 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1687_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1687 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1687_ok : checkLimbsB 32 4294967296 1009 1919 1687 0 (spComb 0 case9MRow_1687 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1688 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1688 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1688_bind : case9MRow_1688 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1688 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1688_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1688 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1688_ok : checkLimbsB 32 4294967296 1009 1919 1688 0 (spComb 0 case9MRow_1688 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1689 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1689 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1689_bind : case9MRow_1689 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1689 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1689_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1689 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1689_ok : checkLimbsB 32 4294967296 1009 1919 1689 0 (spComb 0 case9MRow_1689 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1690 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1690 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1690_bind : case9MRow_1690 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1690 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1690_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1690 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1690_ok : checkLimbsB 32 4294967296 1009 1919 1690 0 (spComb 0 case9MRow_1690 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1691 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1691 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1691_bind : case9MRow_1691 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1691 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1691_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1691 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1691_ok : checkLimbsB 32 4294967296 1009 1919 1691 0 (spComb 0 case9MRow_1691 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1692 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1692 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1692_bind : case9MRow_1692 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1692 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1692_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1692 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1692_ok : checkLimbsB 32 4294967296 1009 1919 1692 0 (spComb 0 case9MRow_1692 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1693 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1693 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1693_bind : case9MRow_1693 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1693 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1693_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1693 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1693_ok : checkLimbsB 32 4294967296 1009 1919 1693 0 (spComb 0 case9MRow_1693 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1694 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1694 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1694_bind : case9MRow_1694 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1694 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1694_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1694 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1694_ok : checkLimbsB 32 4294967296 1009 1919 1694 0 (spComb 0 case9MRow_1694 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1695 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1695 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1695_bind : case9MRow_1695 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1695 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1695_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1695 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1695_ok : checkLimbsB 32 4294967296 1009 1919 1695 0 (spComb 0 case9MRow_1695 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1696 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1696 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1696_bind : case9MRow_1696 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1696 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1696_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1696 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1696_ok : checkLimbsB 32 4294967296 1009 1919 1696 0 (spComb 0 case9MRow_1696 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1697 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1697 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1697_bind : case9MRow_1697 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1697 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1697_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1697 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1697_ok : checkLimbsB 32 4294967296 1009 1919 1697 0 (spComb 0 case9MRow_1697 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1698 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1698 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1698_bind : case9MRow_1698 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1698 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1698_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1698 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1698_ok : checkLimbsB 32 4294967296 1009 1919 1698 0 (spComb 0 case9MRow_1698 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1699 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1699 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1699_bind : case9MRow_1699 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1699 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1699_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1699 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1699_ok : checkLimbsB 32 4294967296 1009 1919 1699 0 (spComb 0 case9MRow_1699 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1700 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1700 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1700_bind : case9MRow_1700 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1700 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1700_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1700 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1700_ok : checkLimbsB 32 4294967296 1009 1919 1700 0 (spComb 0 case9MRow_1700 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1701 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1701 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1701_bind : case9MRow_1701 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1701 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1701_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1701 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1701_ok : checkLimbsB 32 4294967296 1009 1919 1701 0 (spComb 0 case9MRow_1701 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1702 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1702 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1702_bind : case9MRow_1702 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1702 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1702_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1702 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1702_ok : checkLimbsB 32 4294967296 1009 1919 1702 0 (spComb 0 case9MRow_1702 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1703 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1703 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1703_bind : case9MRow_1703 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1703 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1703_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1703 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1703_ok : checkLimbsB 32 4294967296 1009 1919 1703 0 (spComb 0 case9MRow_1703 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1704 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1704 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1704_bind : case9MRow_1704 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1704 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1704_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1704 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1704_ok : checkLimbsB 32 4294967296 1009 1919 1704 0 (spComb 0 case9MRow_1704 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1705 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1705 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1705_bind : case9MRow_1705 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1705 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1705_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1705 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1705_ok : checkLimbsB 32 4294967296 1009 1919 1705 0 (spComb 0 case9MRow_1705 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1706 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1706 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1706_bind : case9MRow_1706 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1706 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1706_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1706 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1706_ok : checkLimbsB 32 4294967296 1009 1919 1706 0 (spComb 0 case9MRow_1706 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1707 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1707 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1707_bind : case9MRow_1707 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1707 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1707_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1707 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1707_ok : checkLimbsB 32 4294967296 1009 1919 1707 0 (spComb 0 case9MRow_1707 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1708 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1708 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1708_bind : case9MRow_1708 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1708 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1708_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1708 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1708_ok : checkLimbsB 32 4294967296 1009 1919 1708 0 (spComb 0 case9MRow_1708 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1709 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1709 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1709_bind : case9MRow_1709 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1709 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1709_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1709 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1709_ok : checkLimbsB 32 4294967296 1009 1919 1709 0 (spComb 0 case9MRow_1709 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1710 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1710 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1710_bind : case9MRow_1710 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1710 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1710_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1710 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1710_ok : checkLimbsB 32 4294967296 1009 1919 1710 0 (spComb 0 case9MRow_1710 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1711 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1711 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1711_bind : case9MRow_1711 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1711 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1711_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1711 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1711_ok : checkLimbsB 32 4294967296 1009 1919 1711 0 (spComb 0 case9MRow_1711 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1712 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1712 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1712_bind : case9MRow_1712 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1712 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1712_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1712 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1712_ok : checkLimbsB 32 4294967296 1009 1919 1712 0 (spComb 0 case9MRow_1712 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1713 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1713 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1713_bind : case9MRow_1713 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1713 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1713_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1713 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1713_ok : checkLimbsB 32 4294967296 1009 1919 1713 0 (spComb 0 case9MRow_1713 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1714 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1714 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1714_bind : case9MRow_1714 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1714 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1714_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1714 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1714_ok : checkLimbsB 32 4294967296 1009 1919 1714 0 (spComb 0 case9MRow_1714 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1715 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1715 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1715_bind : case9MRow_1715 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1715 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1715_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1715 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1715_ok : checkLimbsB 32 4294967296 1009 1919 1715 0 (spComb 0 case9MRow_1715 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1716 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1716 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1716_bind : case9MRow_1716 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1716 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1716_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1716 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1716_ok : checkLimbsB 32 4294967296 1009 1919 1716 0 (spComb 0 case9MRow_1716 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1717 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1717 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1717_bind : case9MRow_1717 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1717 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1717_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1717 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1717_ok : checkLimbsB 32 4294967296 1009 1919 1717 0 (spComb 0 case9MRow_1717 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1718 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1718 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1718_bind : case9MRow_1718 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1718 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1718_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1718 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1718_ok : checkLimbsB 32 4294967296 1009 1919 1718 0 (spComb 0 case9MRow_1718 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1719 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1719 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1719_bind : case9MRow_1719 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1719 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1719_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1719 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1719_ok : checkLimbsB 32 4294967296 1009 1919 1719 0 (spComb 0 case9MRow_1719 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1720 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1720 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1720_bind : case9MRow_1720 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1720 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1720_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1720 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1720_ok : checkLimbsB 32 4294967296 1009 1919 1720 0 (spComb 0 case9MRow_1720 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
