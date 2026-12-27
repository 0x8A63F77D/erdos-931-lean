module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1825 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1825 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1825_bind : case9MRow_1825 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1825 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1825_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1825 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1825_ok : checkLimbsB 32 4294967296 1009 1919 1825 0 (spComb 0 case9MRow_1825 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1826 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1826 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1826_bind : case9MRow_1826 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1826 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1826_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1826 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1826_ok : checkLimbsB 32 4294967296 1009 1919 1826 0 (spComb 0 case9MRow_1826 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1827 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1827 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1827_bind : case9MRow_1827 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1827 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1827_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1827 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1827_ok : checkLimbsB 32 4294967296 1009 1919 1827 0 (spComb 0 case9MRow_1827 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1828 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1828 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1828_bind : case9MRow_1828 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1828 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1828_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1828 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1828_ok : checkLimbsB 32 4294967296 1009 1919 1828 0 (spComb 0 case9MRow_1828 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1829 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1829 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1829_bind : case9MRow_1829 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1829 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1829_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1829 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1829_ok : checkLimbsB 32 4294967296 1009 1919 1829 0 (spComb 0 case9MRow_1829 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1830 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1830 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1830_bind : case9MRow_1830 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1830 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1830_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1830 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1830_ok : checkLimbsB 32 4294967296 1009 1919 1830 0 (spComb 0 case9MRow_1830 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1831 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1831 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1831_bind : case9MRow_1831 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1831 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1831_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1831 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1831_ok : checkLimbsB 32 4294967296 1009 1919 1831 0 (spComb 0 case9MRow_1831 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1832 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1832 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1832_bind : case9MRow_1832 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1832 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1832_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1832 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1832_ok : checkLimbsB 32 4294967296 1009 1919 1832 0 (spComb 0 case9MRow_1832 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1833 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1833 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1833_bind : case9MRow_1833 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1833 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1833_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1833 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1833_ok : checkLimbsB 32 4294967296 1009 1919 1833 0 (spComb 0 case9MRow_1833 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1834 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1834 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1834_bind : case9MRow_1834 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1834 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1834_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1834 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1834_ok : checkLimbsB 32 4294967296 1009 1919 1834 0 (spComb 0 case9MRow_1834 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1835 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1835 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1835_bind : case9MRow_1835 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1835 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1835_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1835 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1835_ok : checkLimbsB 32 4294967296 1009 1919 1835 0 (spComb 0 case9MRow_1835 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1836 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1836 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1836_bind : case9MRow_1836 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1836 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1836_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1836 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1836_ok : checkLimbsB 32 4294967296 1009 1919 1836 0 (spComb 0 case9MRow_1836 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1837 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1837 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1837_bind : case9MRow_1837 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1837 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1837_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1837 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1837_ok : checkLimbsB 32 4294967296 1009 1919 1837 0 (spComb 0 case9MRow_1837 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1838 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1838 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1838_bind : case9MRow_1838 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1838 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1838_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1838 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1838_ok : checkLimbsB 32 4294967296 1009 1919 1838 0 (spComb 0 case9MRow_1838 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1839 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1839 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1839_bind : case9MRow_1839 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1839 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1839_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1839 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1839_ok : checkLimbsB 32 4294967296 1009 1919 1839 0 (spComb 0 case9MRow_1839 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1840 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1840 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1840_bind : case9MRow_1840 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1840 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1840_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1840 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1840_ok : checkLimbsB 32 4294967296 1009 1919 1840 0 (spComb 0 case9MRow_1840 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1841 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1841 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1841_bind : case9MRow_1841 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1841 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1841_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1841 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1841_ok : checkLimbsB 32 4294967296 1009 1919 1841 0 (spComb 0 case9MRow_1841 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1842 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1842 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1842_bind : case9MRow_1842 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1842 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1842_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1842 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1842_ok : checkLimbsB 32 4294967296 1009 1919 1842 0 (spComb 0 case9MRow_1842 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1843 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1843 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1843_bind : case9MRow_1843 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1843 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1843_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1843 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1843_ok : checkLimbsB 32 4294967296 1009 1919 1843 0 (spComb 0 case9MRow_1843 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1844 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1844 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1844_bind : case9MRow_1844 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1844 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1844_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1844 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1844_ok : checkLimbsB 32 4294967296 1009 1919 1844 0 (spComb 0 case9MRow_1844 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1845 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1845 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1845_bind : case9MRow_1845 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1845 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1845_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1845 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1845_ok : checkLimbsB 32 4294967296 1009 1919 1845 0 (spComb 0 case9MRow_1845 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1846 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1846 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1846_bind : case9MRow_1846 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1846 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1846_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1846 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1846_ok : checkLimbsB 32 4294967296 1009 1919 1846 0 (spComb 0 case9MRow_1846 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1847 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1847 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1847_bind : case9MRow_1847 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1847 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1847_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1847 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1847_ok : checkLimbsB 32 4294967296 1009 1919 1847 0 (spComb 0 case9MRow_1847 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1848 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1848 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1848_bind : case9MRow_1848 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1848 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1848_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1848 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1848_ok : checkLimbsB 32 4294967296 1009 1919 1848 0 (spComb 0 case9MRow_1848 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
