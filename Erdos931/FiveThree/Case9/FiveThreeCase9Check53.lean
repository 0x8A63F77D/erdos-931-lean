module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1742 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1742 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1742_bind : case9MRow_1742 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1742 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1742_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1742 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1742_ok : checkLimbsB 32 4294967296 1009 1919 1742 0 (spComb 0 case9MRow_1742 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1743 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1743 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1743_bind : case9MRow_1743 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1743 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1743_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1743 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1743_ok : checkLimbsB 32 4294967296 1009 1919 1743 0 (spComb 0 case9MRow_1743 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1744 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1744 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1744_bind : case9MRow_1744 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1744 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1744_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1744 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1744_ok : checkLimbsB 32 4294967296 1009 1919 1744 0 (spComb 0 case9MRow_1744 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1745 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1745 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1745_bind : case9MRow_1745 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1745 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1745_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1745 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1745_ok : checkLimbsB 32 4294967296 1009 1919 1745 0 (spComb 0 case9MRow_1745 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1746 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1746 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1746_bind : case9MRow_1746 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1746 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1746_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1746 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1746_ok : checkLimbsB 32 4294967296 1009 1919 1746 0 (spComb 0 case9MRow_1746 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1747 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1747 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1747_bind : case9MRow_1747 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1747 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1747_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1747 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1747_ok : checkLimbsB 32 4294967296 1009 1919 1747 0 (spComb 0 case9MRow_1747 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1748 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1748 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1748_bind : case9MRow_1748 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1748 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1748_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1748 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1748_ok : checkLimbsB 32 4294967296 1009 1919 1748 0 (spComb 0 case9MRow_1748 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1749 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1749 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1749_bind : case9MRow_1749 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1749 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1749_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1749 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1749_ok : checkLimbsB 32 4294967296 1009 1919 1749 0 (spComb 0 case9MRow_1749 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1750 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1750 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1750_bind : case9MRow_1750 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1750 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1750_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1750 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1750_ok : checkLimbsB 32 4294967296 1009 1919 1750 0 (spComb 0 case9MRow_1750 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1751 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1751 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1751_bind : case9MRow_1751 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1751 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1751_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1751 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1751_ok : checkLimbsB 32 4294967296 1009 1919 1751 0 (spComb 0 case9MRow_1751 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1752 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1752 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1752_bind : case9MRow_1752 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1752 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1752_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1752 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1752_ok : checkLimbsB 32 4294967296 1009 1919 1752 0 (spComb 0 case9MRow_1752 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1753 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1753 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1753_bind : case9MRow_1753 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1753 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1753_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1753 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1753_ok : checkLimbsB 32 4294967296 1009 1919 1753 0 (spComb 0 case9MRow_1753 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1754 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1754 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1754_bind : case9MRow_1754 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1754 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1754_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1754 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1754_ok : checkLimbsB 32 4294967296 1009 1919 1754 0 (spComb 0 case9MRow_1754 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1755 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1755 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1755_bind : case9MRow_1755 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1755 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1755_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1755 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1755_ok : checkLimbsB 32 4294967296 1009 1919 1755 0 (spComb 0 case9MRow_1755 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1756 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1756 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1756_bind : case9MRow_1756 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1756 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1756_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1756 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1756_ok : checkLimbsB 32 4294967296 1009 1919 1756 0 (spComb 0 case9MRow_1756 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1757 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1757 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1757_bind : case9MRow_1757 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1757 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1757_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1757 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1757_ok : checkLimbsB 32 4294967296 1009 1919 1757 0 (spComb 0 case9MRow_1757 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1758 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1758 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1758_bind : case9MRow_1758 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1758 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1758_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1758 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1758_ok : checkLimbsB 32 4294967296 1009 1919 1758 0 (spComb 0 case9MRow_1758 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1759 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1759 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1759_bind : case9MRow_1759 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1759 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1759_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1759 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1759_ok : checkLimbsB 32 4294967296 1009 1919 1759 0 (spComb 0 case9MRow_1759 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1760 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1760 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1760_bind : case9MRow_1760 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1760 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1760_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1760 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1760_ok : checkLimbsB 32 4294967296 1009 1919 1760 0 (spComb 0 case9MRow_1760 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1761 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1761 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1761_bind : case9MRow_1761 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1761 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1761_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1761 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1761_ok : checkLimbsB 32 4294967296 1009 1919 1761 0 (spComb 0 case9MRow_1761 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1762 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1762 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1762_bind : case9MRow_1762 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1762 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1762_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1762 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1762_ok : checkLimbsB 32 4294967296 1009 1919 1762 0 (spComb 0 case9MRow_1762 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1763 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1763 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1763_bind : case9MRow_1763 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1763 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1763_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1763 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1763_ok : checkLimbsB 32 4294967296 1009 1919 1763 0 (spComb 0 case9MRow_1763 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
