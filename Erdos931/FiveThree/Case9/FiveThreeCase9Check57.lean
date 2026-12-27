module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1849 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1849 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1849_bind : case9MRow_1849 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1849 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1849_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1849 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1849_ok : checkLimbsB 32 4294967296 1009 1919 1849 0 (spComb 0 case9MRow_1849 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1850 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1850 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1850_bind : case9MRow_1850 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1850 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1850_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1850 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1850_ok : checkLimbsB 32 4294967296 1009 1919 1850 0 (spComb 0 case9MRow_1850 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1851 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1851 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1851_bind : case9MRow_1851 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1851 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1851_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1851 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1851_ok : checkLimbsB 32 4294967296 1009 1919 1851 0 (spComb 0 case9MRow_1851 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1852 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1852 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1852_bind : case9MRow_1852 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1852 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1852_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1852 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1852_ok : checkLimbsB 32 4294967296 1009 1919 1852 0 (spComb 0 case9MRow_1852 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1853 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1853 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1853_bind : case9MRow_1853 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1853 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1853_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1853 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1853_ok : checkLimbsB 32 4294967296 1009 1919 1853 0 (spComb 0 case9MRow_1853 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1854 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1854 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1854_bind : case9MRow_1854 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1854 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1854_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1854 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1854_ok : checkLimbsB 32 4294967296 1009 1919 1854 0 (spComb 0 case9MRow_1854 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1855 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1855 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1855_bind : case9MRow_1855 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1855 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1855_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1855 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1855_ok : checkLimbsB 32 4294967296 1009 1919 1855 0 (spComb 0 case9MRow_1855 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1856 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1856 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1856_bind : case9MRow_1856 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1856 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1856_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1856 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1856_ok : checkLimbsB 32 4294967296 1009 1919 1856 0 (spComb 0 case9MRow_1856 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1857 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1857 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1857_bind : case9MRow_1857 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1857 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1857_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1857 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1857_ok : checkLimbsB 32 4294967296 1009 1919 1857 0 (spComb 0 case9MRow_1857 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1858 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1858 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1858_bind : case9MRow_1858 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1858 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1858_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1858 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1858_ok : checkLimbsB 32 4294967296 1009 1919 1858 0 (spComb 0 case9MRow_1858 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1859 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1859 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1859_bind : case9MRow_1859 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1859 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1859_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1859 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1859_ok : checkLimbsB 32 4294967296 1009 1919 1859 0 (spComb 0 case9MRow_1859 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1860 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1860 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1860_bind : case9MRow_1860 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1860 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1860_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1860 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1860_ok : checkLimbsB 32 4294967296 1009 1919 1860 0 (spComb 0 case9MRow_1860 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1861 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1861 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1861_bind : case9MRow_1861 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1861 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1861_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1861 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1861_ok : checkLimbsB 32 4294967296 1009 1919 1861 0 (spComb 0 case9MRow_1861 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1862 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1862 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1862_bind : case9MRow_1862 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1862 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1862_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1862 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1862_ok : checkLimbsB 32 4294967296 1009 1919 1862 0 (spComb 0 case9MRow_1862 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1863 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1863 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1863_bind : case9MRow_1863 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1863 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1863_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1863 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1863_ok : checkLimbsB 32 4294967296 1009 1919 1863 0 (spComb 0 case9MRow_1863 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1864 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1864 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1864_bind : case9MRow_1864 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1864 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1864_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1864 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1864_ok : checkLimbsB 32 4294967296 1009 1919 1864 0 (spComb 0 case9MRow_1864 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1865 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1865 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1865_bind : case9MRow_1865 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1865 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1865_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1865 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1865_ok : checkLimbsB 32 4294967296 1009 1919 1865 0 (spComb 0 case9MRow_1865 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1866 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1866 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1866_bind : case9MRow_1866 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1866 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1866_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1866 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1866_ok : checkLimbsB 32 4294967296 1009 1919 1866 0 (spComb 0 case9MRow_1866 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1867 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1867 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1867_bind : case9MRow_1867 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1867 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1867_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1867 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1867_ok : checkLimbsB 32 4294967296 1009 1919 1867 0 (spComb 0 case9MRow_1867 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1868 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1868 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1868_bind : case9MRow_1868 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1868 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1868_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1868 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1868_ok : checkLimbsB 32 4294967296 1009 1919 1868 0 (spComb 0 case9MRow_1868 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1869 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1869 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1869_bind : case9MRow_1869 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1869 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1869_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1869 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1869_ok : checkLimbsB 32 4294967296 1009 1919 1869 0 (spComb 0 case9MRow_1869 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1870 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1870 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1870_bind : case9MRow_1870 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1870 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1870_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1870 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1870_ok : checkLimbsB 32 4294967296 1009 1919 1870 0 (spComb 0 case9MRow_1870 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1871 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1871 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1871_bind : case9MRow_1871 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1871 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1871_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1871 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1871_ok : checkLimbsB 32 4294967296 1009 1919 1871 0 (spComb 0 case9MRow_1871 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1872 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1872 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1872_bind : case9MRow_1872 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1872 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1872_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1872 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1872_ok : checkLimbsB 32 4294967296 1009 1919 1872 0 (spComb 0 case9MRow_1872 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1873 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1873 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1873_bind : case9MRow_1873 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1873 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1873_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1873 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1873_ok : checkLimbsB 32 4294967296 1009 1919 1873 0 (spComb 0 case9MRow_1873 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1874 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1874 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1874_bind : case9MRow_1874 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1874 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1874_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1874 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1874_ok : checkLimbsB 32 4294967296 1009 1919 1874 0 (spComb 0 case9MRow_1874 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1875 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1875 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1875_bind : case9MRow_1875 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1875 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1875_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1875 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1875_ok : checkLimbsB 32 4294967296 1009 1919 1875 0 (spComb 0 case9MRow_1875 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1876 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1876 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1876_bind : case9MRow_1876 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1876 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1876_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1876 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1876_ok : checkLimbsB 32 4294967296 1009 1919 1876 0 (spComb 0 case9MRow_1876 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1877 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1877 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1877_bind : case9MRow_1877 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1877 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1877_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1877 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1877_ok : checkLimbsB 32 4294967296 1009 1919 1877 0 (spComb 0 case9MRow_1877 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1878 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1878 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1878_bind : case9MRow_1878 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1878 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1878_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1878 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1878_ok : checkLimbsB 32 4294967296 1009 1919 1878 0 (spComb 0 case9MRow_1878 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
