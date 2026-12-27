module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1910 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1910 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1910_bind : case9MRow_1910 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1910 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1910_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1910 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1910_ok : checkLimbsB 32 4294967296 1009 1919 1910 0 (spComb 0 case9MRow_1910 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1911 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1911 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1911_bind : case9MRow_1911 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1911 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1911_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1911 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1911_ok : checkLimbsB 32 4294967296 1009 1919 1911 0 (spComb 0 case9MRow_1911 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1912 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1912 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1912_bind : case9MRow_1912 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1912 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1912_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1912 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1912_ok : checkLimbsB 32 4294967296 1009 1919 1912 0 (spComb 0 case9MRow_1912 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1913 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1913 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1913_bind : case9MRow_1913 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1913 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1913_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1913 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1913_ok : checkLimbsB 32 4294967296 1009 1919 1913 0 (spComb 0 case9MRow_1913 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1914 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1914 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1914_bind : case9MRow_1914 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1914 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1914_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1914 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1914_ok : checkLimbsB 32 4294967296 1009 1919 1914 0 (spComb 0 case9MRow_1914 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1915 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1915 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1915_bind : case9MRow_1915 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1915 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1915_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1915 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1915_ok : checkLimbsB 32 4294967296 1009 1919 1915 0 (spComb 0 case9MRow_1915 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1916 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1916 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1916_bind : case9MRow_1916 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1916 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1916_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1916 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1916_ok : checkLimbsB 32 4294967296 1009 1919 1916 0 (spComb 0 case9MRow_1916 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1917 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1917 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1917_bind : case9MRow_1917 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1917 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1917_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1917 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1917_ok : checkLimbsB 32 4294967296 1009 1919 1917 0 (spComb 0 case9MRow_1917 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1918 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1918 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1918_bind : case9MRow_1918 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1918 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1918_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1918 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1918_ok : checkLimbsB 32 4294967296 1009 1919 1918 0 (spComb 0 case9MRow_1918 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
