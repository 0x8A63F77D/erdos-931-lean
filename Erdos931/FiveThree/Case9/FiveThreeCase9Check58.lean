module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1879 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1879 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1879_bind : case9MRow_1879 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1879 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1879_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1879 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1879_ok : checkLimbsB 32 4294967296 1009 1919 1879 0 (spComb 0 case9MRow_1879 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1880 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1880 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1880_bind : case9MRow_1880 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1880 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1880_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1880 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1880_ok : checkLimbsB 32 4294967296 1009 1919 1880 0 (spComb 0 case9MRow_1880 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1881 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1881 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1881_bind : case9MRow_1881 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1881 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1881_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1881 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1881_ok : checkLimbsB 32 4294967296 1009 1919 1881 0 (spComb 0 case9MRow_1881 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1882 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1882 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1882_bind : case9MRow_1882 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1882 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1882_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1882 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1882_ok : checkLimbsB 32 4294967296 1009 1919 1882 0 (spComb 0 case9MRow_1882 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1883 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1883 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1883_bind : case9MRow_1883 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1883 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1883_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1883 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1883_ok : checkLimbsB 32 4294967296 1009 1919 1883 0 (spComb 0 case9MRow_1883 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1884 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1884 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1884_bind : case9MRow_1884 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1884 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1884_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1884 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1884_ok : checkLimbsB 32 4294967296 1009 1919 1884 0 (spComb 0 case9MRow_1884 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1885 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1885 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1885_bind : case9MRow_1885 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1885 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1885_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1885 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1885_ok : checkLimbsB 32 4294967296 1009 1919 1885 0 (spComb 0 case9MRow_1885 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1886 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1886 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1886_bind : case9MRow_1886 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1886 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1886_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1886 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1886_ok : checkLimbsB 32 4294967296 1009 1919 1886 0 (spComb 0 case9MRow_1886 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1887 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1887 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1887_bind : case9MRow_1887 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1887 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1887_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1887 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1887_ok : checkLimbsB 32 4294967296 1009 1919 1887 0 (spComb 0 case9MRow_1887 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1888 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1888 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1888_bind : case9MRow_1888 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1888 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1888_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1888 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1888_ok : checkLimbsB 32 4294967296 1009 1919 1888 0 (spComb 0 case9MRow_1888 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1889 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1889 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1889_bind : case9MRow_1889 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1889 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1889_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1889 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1889_ok : checkLimbsB 32 4294967296 1009 1919 1889 0 (spComb 0 case9MRow_1889 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1890 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1890 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1890_bind : case9MRow_1890 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1890 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1890_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1890 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1890_ok : checkLimbsB 32 4294967296 1009 1919 1890 0 (spComb 0 case9MRow_1890 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1891 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1891 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1891_bind : case9MRow_1891 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1891 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1891_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1891 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1891_ok : checkLimbsB 32 4294967296 1009 1919 1891 0 (spComb 0 case9MRow_1891 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1892 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1892 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1892_bind : case9MRow_1892 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1892 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1892_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1892 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1892_ok : checkLimbsB 32 4294967296 1009 1919 1892 0 (spComb 0 case9MRow_1892 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1893 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1893 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1893_bind : case9MRow_1893 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1893 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1893_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1893 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1893_ok : checkLimbsB 32 4294967296 1009 1919 1893 0 (spComb 0 case9MRow_1893 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1894 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1894 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1894_bind : case9MRow_1894 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1894 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1894_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1894 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1894_ok : checkLimbsB 32 4294967296 1009 1919 1894 0 (spComb 0 case9MRow_1894 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1895 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1895 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1895_bind : case9MRow_1895 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1895 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1895_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1895 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1895_ok : checkLimbsB 32 4294967296 1009 1919 1895 0 (spComb 0 case9MRow_1895 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1896 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1896 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1896_bind : case9MRow_1896 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1896 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1896_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1896 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1896_ok : checkLimbsB 32 4294967296 1009 1919 1896 0 (spComb 0 case9MRow_1896 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1897 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1897 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1897_bind : case9MRow_1897 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1897 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1897_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1897 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1897_ok : checkLimbsB 32 4294967296 1009 1919 1897 0 (spComb 0 case9MRow_1897 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1898 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1898 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1898_bind : case9MRow_1898 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1898 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1898_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1898 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1898_ok : checkLimbsB 32 4294967296 1009 1919 1898 0 (spComb 0 case9MRow_1898 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1899 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1899 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1899_bind : case9MRow_1899 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1899 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1899_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1899 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1899_ok : checkLimbsB 32 4294967296 1009 1919 1899 0 (spComb 0 case9MRow_1899 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1900 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1900 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1900_bind : case9MRow_1900 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1900 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1900_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1900 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1900_ok : checkLimbsB 32 4294967296 1009 1919 1900 0 (spComb 0 case9MRow_1900 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1901 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1901 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1901_bind : case9MRow_1901 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1901 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1901_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1901 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1901_ok : checkLimbsB 32 4294967296 1009 1919 1901 0 (spComb 0 case9MRow_1901 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1902 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1902 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1902_bind : case9MRow_1902 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1902 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1902_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1902 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1902_ok : checkLimbsB 32 4294967296 1009 1919 1902 0 (spComb 0 case9MRow_1902 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1903 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1903 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1903_bind : case9MRow_1903 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1903 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1903_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1903 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1903_ok : checkLimbsB 32 4294967296 1009 1919 1903 0 (spComb 0 case9MRow_1903 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1904 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1904 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1904_bind : case9MRow_1904 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1904 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1904_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1904 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1904_ok : checkLimbsB 32 4294967296 1009 1919 1904 0 (spComb 0 case9MRow_1904 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1905 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1905 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1905_bind : case9MRow_1905 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1905 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1905_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1905 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1905_ok : checkLimbsB 32 4294967296 1009 1919 1905 0 (spComb 0 case9MRow_1905 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1906 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1906 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1906_bind : case9MRow_1906 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1906 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1906_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1906 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1906_ok : checkLimbsB 32 4294967296 1009 1919 1906 0 (spComb 0 case9MRow_1906 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1907 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1907 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1907_bind : case9MRow_1907 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1907 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1907_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1907 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1907_ok : checkLimbsB 32 4294967296 1009 1919 1907 0 (spComb 0 case9MRow_1907 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1908 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1908 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1908_bind : case9MRow_1908 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1908 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1908_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1908 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1908_ok : checkLimbsB 32 4294967296 1009 1919 1908 0 (spComb 0 case9MRow_1908 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1909 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1909 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1909_bind : case9MRow_1909 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1909 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1909_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1909 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1909_ok : checkLimbsB 32 4294967296 1009 1919 1909 0 (spComb 0 case9MRow_1909 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
