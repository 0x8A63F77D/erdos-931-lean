module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1797 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1797 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1797_bind : case9MRow_1797 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1797 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1797_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1797 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1797_ok : checkLimbsB 32 4294967296 1009 1919 1797 0 (spComb 0 case9MRow_1797 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1798 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1798 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1798_bind : case9MRow_1798 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1798 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1798_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1798 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1798_ok : checkLimbsB 32 4294967296 1009 1919 1798 0 (spComb 0 case9MRow_1798 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1799 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1799 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1799_bind : case9MRow_1799 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1799 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1799_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1799 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1799_ok : checkLimbsB 32 4294967296 1009 1919 1799 0 (spComb 0 case9MRow_1799 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1800 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1800 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1800_bind : case9MRow_1800 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1800 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1800_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1800 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1800_ok : checkLimbsB 32 4294967296 1009 1919 1800 0 (spComb 0 case9MRow_1800 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1801 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1801 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1801_bind : case9MRow_1801 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1801 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1801_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1801 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1801_ok : checkLimbsB 32 4294967296 1009 1919 1801 0 (spComb 0 case9MRow_1801 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1802 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1802 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1802_bind : case9MRow_1802 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1802 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1802_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1802 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1802_ok : checkLimbsB 32 4294967296 1009 1919 1802 0 (spComb 0 case9MRow_1802 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1803 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1803 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1803_bind : case9MRow_1803 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1803 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1803_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1803 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1803_ok : checkLimbsB 32 4294967296 1009 1919 1803 0 (spComb 0 case9MRow_1803 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1804 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1804 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1804_bind : case9MRow_1804 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1804 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1804_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1804 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1804_ok : checkLimbsB 32 4294967296 1009 1919 1804 0 (spComb 0 case9MRow_1804 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1805 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1805 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1805_bind : case9MRow_1805 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1805 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1805_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1805 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1805_ok : checkLimbsB 32 4294967296 1009 1919 1805 0 (spComb 0 case9MRow_1805 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1806 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1806 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1806_bind : case9MRow_1806 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1806 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1806_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1806 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1806_ok : checkLimbsB 32 4294967296 1009 1919 1806 0 (spComb 0 case9MRow_1806 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1807 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1807 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1807_bind : case9MRow_1807 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1807 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1807_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1807 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1807_ok : checkLimbsB 32 4294967296 1009 1919 1807 0 (spComb 0 case9MRow_1807 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1808 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1808 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1808_bind : case9MRow_1808 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1808 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1808_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1808 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1808_ok : checkLimbsB 32 4294967296 1009 1919 1808 0 (spComb 0 case9MRow_1808 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1809 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1809 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1809_bind : case9MRow_1809 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1809 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1809_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1809 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1809_ok : checkLimbsB 32 4294967296 1009 1919 1809 0 (spComb 0 case9MRow_1809 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1810 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1810 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1810_bind : case9MRow_1810 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1810 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1810_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1810 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1810_ok : checkLimbsB 32 4294967296 1009 1919 1810 0 (spComb 0 case9MRow_1810 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1811 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1811 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1811_bind : case9MRow_1811 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1811 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1811_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1811 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1811_ok : checkLimbsB 32 4294967296 1009 1919 1811 0 (spComb 0 case9MRow_1811 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1812 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1812 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1812_bind : case9MRow_1812 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1812 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1812_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1812 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1812_ok : checkLimbsB 32 4294967296 1009 1919 1812 0 (spComb 0 case9MRow_1812 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1813 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1813 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1813_bind : case9MRow_1813 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1813 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1813_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1813 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1813_ok : checkLimbsB 32 4294967296 1009 1919 1813 0 (spComb 0 case9MRow_1813 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1814 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1814 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1814_bind : case9MRow_1814 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1814 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1814_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1814 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1814_ok : checkLimbsB 32 4294967296 1009 1919 1814 0 (spComb 0 case9MRow_1814 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1815 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1815 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1815_bind : case9MRow_1815 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1815 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1815_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1815 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1815_ok : checkLimbsB 32 4294967296 1009 1919 1815 0 (spComb 0 case9MRow_1815 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1816 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1816 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1816_bind : case9MRow_1816 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1816 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1816_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1816 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1816_ok : checkLimbsB 32 4294967296 1009 1919 1816 0 (spComb 0 case9MRow_1816 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1817 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1817 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1817_bind : case9MRow_1817 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1817 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1817_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1817 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1817_ok : checkLimbsB 32 4294967296 1009 1919 1817 0 (spComb 0 case9MRow_1817 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1818 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1818 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1818_bind : case9MRow_1818 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1818 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1818_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1818 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1818_ok : checkLimbsB 32 4294967296 1009 1919 1818 0 (spComb 0 case9MRow_1818 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1819 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1819 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1819_bind : case9MRow_1819 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1819 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1819_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1819 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1819_ok : checkLimbsB 32 4294967296 1009 1919 1819 0 (spComb 0 case9MRow_1819 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1820 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1820 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1820_bind : case9MRow_1820 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1820 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1820_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1820 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1820_ok : checkLimbsB 32 4294967296 1009 1919 1820 0 (spComb 0 case9MRow_1820 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1821 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1821 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1821_bind : case9MRow_1821 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1821 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1821_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1821 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1821_ok : checkLimbsB 32 4294967296 1009 1919 1821 0 (spComb 0 case9MRow_1821 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1822 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1822 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1822_bind : case9MRow_1822 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1822 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1822_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1822 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1822_ok : checkLimbsB 32 4294967296 1009 1919 1822 0 (spComb 0 case9MRow_1822 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1823 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1823 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1823_bind : case9MRow_1823 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1823 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1823_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1823 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1823_ok : checkLimbsB 32 4294967296 1009 1919 1823 0 (spComb 0 case9MRow_1823 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1824 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1824 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1824_bind : case9MRow_1824 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1824 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1824_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1824 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1824_ok : checkLimbsB 32 4294967296 1009 1919 1824 0 (spComb 0 case9MRow_1824 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
