module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case10.FiveThreeCase10NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case10MRow_840 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 840 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_840_bind : case10MRow_840 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 840 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_840_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 840 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_840_ok : checkLimbsB 32 4294967296 1009 1017 840 0 (spComb 0 case10MRow_840 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_841 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 841 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_841_bind : case10MRow_841 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 841 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_841_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 841 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_841_ok : checkLimbsB 32 4294967296 1009 1017 841 0 (spComb 0 case10MRow_841 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_842 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 842 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_842_bind : case10MRow_842 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 842 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_842_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 842 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_842_ok : checkLimbsB 32 4294967296 1009 1017 842 0 (spComb 0 case10MRow_842 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_843 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 843 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_843_bind : case10MRow_843 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 843 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_843_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 843 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_843_ok : checkLimbsB 32 4294967296 1009 1017 843 0 (spComb 0 case10MRow_843 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_844 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 844 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_844_bind : case10MRow_844 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 844 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_844_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 844 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_844_ok : checkLimbsB 32 4294967296 1009 1017 844 0 (spComb 0 case10MRow_844 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_845 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 845 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_845_bind : case10MRow_845 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 845 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_845_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 845 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_845_ok : checkLimbsB 32 4294967296 1009 1017 845 0 (spComb 0 case10MRow_845 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_846 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 846 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_846_bind : case10MRow_846 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 846 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_846_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 846 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_846_ok : checkLimbsB 32 4294967296 1009 1017 846 0 (spComb 0 case10MRow_846 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_847 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 847 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_847_bind : case10MRow_847 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 847 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_847_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 847 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_847_ok : checkLimbsB 32 4294967296 1009 1017 847 0 (spComb 0 case10MRow_847 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_848 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 848 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_848_bind : case10MRow_848 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 848 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_848_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 848 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_848_ok : checkLimbsB 32 4294967296 1009 1017 848 0 (spComb 0 case10MRow_848 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_849 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 849 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_849_bind : case10MRow_849 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 849 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_849_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 849 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_849_ok : checkLimbsB 32 4294967296 1009 1017 849 0 (spComb 0 case10MRow_849 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_850 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 850 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_850_bind : case10MRow_850 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 850 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_850_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 850 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_850_ok : checkLimbsB 32 4294967296 1009 1017 850 0 (spComb 0 case10MRow_850 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_851 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 851 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_851_bind : case10MRow_851 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 851 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_851_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 851 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_851_ok : checkLimbsB 32 4294967296 1009 1017 851 0 (spComb 0 case10MRow_851 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_852 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 852 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_852_bind : case10MRow_852 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 852 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_852_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 852 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_852_ok : checkLimbsB 32 4294967296 1009 1017 852 0 (spComb 0 case10MRow_852 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_853 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 853 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_853_bind : case10MRow_853 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 853 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_853_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 853 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_853_ok : checkLimbsB 32 4294967296 1009 1017 853 0 (spComb 0 case10MRow_853 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_854 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 854 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_854_bind : case10MRow_854 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 854 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_854_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 854 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_854_ok : checkLimbsB 32 4294967296 1009 1017 854 0 (spComb 0 case10MRow_854 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_855 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 855 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_855_bind : case10MRow_855 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 855 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_855_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 855 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_855_ok : checkLimbsB 32 4294967296 1009 1017 855 0 (spComb 0 case10MRow_855 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_856 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 856 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_856_bind : case10MRow_856 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 856 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_856_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 856 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_856_ok : checkLimbsB 32 4294967296 1009 1017 856 0 (spComb 0 case10MRow_856 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_857 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 857 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_857_bind : case10MRow_857 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 857 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_857_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 857 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_857_ok : checkLimbsB 32 4294967296 1009 1017 857 0 (spComb 0 case10MRow_857 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_858 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 858 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_858_bind : case10MRow_858 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 858 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_858_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 858 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_858_ok : checkLimbsB 32 4294967296 1009 1017 858 0 (spComb 0 case10MRow_858 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_859 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 859 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_859_bind : case10MRow_859 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 859 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_859_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 859 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_859_ok : checkLimbsB 32 4294967296 1009 1017 859 0 (spComb 0 case10MRow_859 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_860 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 860 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_860_bind : case10MRow_860 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 860 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_860_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 860 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_860_ok : checkLimbsB 32 4294967296 1009 1017 860 0 (spComb 0 case10MRow_860 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_861 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 861 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_861_bind : case10MRow_861 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 861 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_861_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 861 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_861_ok : checkLimbsB 32 4294967296 1009 1017 861 0 (spComb 0 case10MRow_861 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_862 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 862 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_862_bind : case10MRow_862 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 862 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_862_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 862 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_862_ok : checkLimbsB 32 4294967296 1009 1017 862 0 (spComb 0 case10MRow_862 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_863 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 863 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_863_bind : case10MRow_863 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 863 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_863_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 863 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_863_ok : checkLimbsB 32 4294967296 1009 1017 863 0 (spComb 0 case10MRow_863 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_864 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 864 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_864_bind : case10MRow_864 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 864 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_864_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 864 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_864_ok : checkLimbsB 32 4294967296 1009 1017 864 0 (spComb 0 case10MRow_864 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_865 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 865 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_865_bind : case10MRow_865 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 865 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_865_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 865 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_865_ok : checkLimbsB 32 4294967296 1009 1017 865 0 (spComb 0 case10MRow_865 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_866 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 866 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_866_bind : case10MRow_866 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 866 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_866_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 866 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_866_ok : checkLimbsB 32 4294967296 1009 1017 866 0 (spComb 0 case10MRow_866 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_867 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 867 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_867_bind : case10MRow_867 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 867 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_867_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 867 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_867_ok : checkLimbsB 32 4294967296 1009 1017 867 0 (spComb 0 case10MRow_867 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_868 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 868 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_868_bind : case10MRow_868 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 868 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_868_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 868 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_868_ok : checkLimbsB 32 4294967296 1009 1017 868 0 (spComb 0 case10MRow_868 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_869 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 869 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_869_bind : case10MRow_869 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 869 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_869_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 869 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_869_ok : checkLimbsB 32 4294967296 1009 1017 869 0 (spComb 0 case10MRow_869 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_870 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 870 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_870_bind : case10MRow_870 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 870 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_870_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 870 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_870_ok : checkLimbsB 32 4294967296 1009 1017 870 0 (spComb 0 case10MRow_870 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_871 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 871 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_871_bind : case10MRow_871 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 871 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_871_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 871 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_871_ok : checkLimbsB 32 4294967296 1009 1017 871 0 (spComb 0 case10MRow_871 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_872 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 872 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_872_bind : case10MRow_872 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 872 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_872_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 872 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_872_ok : checkLimbsB 32 4294967296 1009 1017 872 0 (spComb 0 case10MRow_872 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_873 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 873 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_873_bind : case10MRow_873 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 873 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_873_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 873 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_873_ok : checkLimbsB 32 4294967296 1009 1017 873 0 (spComb 0 case10MRow_873 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_874 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 874 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_874_bind : case10MRow_874 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 874 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_874_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 874 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_874_ok : checkLimbsB 32 4294967296 1009 1017 874 0 (spComb 0 case10MRow_874 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_875 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 875 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_875_bind : case10MRow_875 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 875 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_875_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 875 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_875_ok : checkLimbsB 32 4294967296 1009 1017 875 0 (spComb 0 case10MRow_875 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_876 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 876 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_876_bind : case10MRow_876 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 876 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_876_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 876 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_876_ok : checkLimbsB 32 4294967296 1009 1017 876 0 (spComb 0 case10MRow_876 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_877 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 877 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_877_bind : case10MRow_877 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 877 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_877_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 877 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_877_ok : checkLimbsB 32 4294967296 1009 1017 877 0 (spComb 0 case10MRow_877 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_878 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 878 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_878_bind : case10MRow_878 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 878 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_878_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 878 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_878_ok : checkLimbsB 32 4294967296 1009 1017 878 0 (spComb 0 case10MRow_878 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_879 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 879 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_879_bind : case10MRow_879 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 879 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_879_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 879 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_879_ok : checkLimbsB 32 4294967296 1009 1017 879 0 (spComb 0 case10MRow_879 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_880 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 880 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_880_bind : case10MRow_880 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 880 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_880_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 880 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_880_ok : checkLimbsB 32 4294967296 1009 1017 880 0 (spComb 0 case10MRow_880 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_881 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 881 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_881_bind : case10MRow_881 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 881 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_881_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 881 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_881_ok : checkLimbsB 32 4294967296 1009 1017 881 0 (spComb 0 case10MRow_881 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_882 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 882 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_882_bind : case10MRow_882 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 882 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_882_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 882 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_882_ok : checkLimbsB 32 4294967296 1009 1017 882 0 (spComb 0 case10MRow_882 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_883 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 883 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_883_bind : case10MRow_883 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 883 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_883_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 883 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_883_ok : checkLimbsB 32 4294967296 1009 1017 883 0 (spComb 0 case10MRow_883 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_884 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 884 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_884_bind : case10MRow_884 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 884 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_884_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 884 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_884_ok : checkLimbsB 32 4294967296 1009 1017 884 0 (spComb 0 case10MRow_884 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_885 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 885 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_885_bind : case10MRow_885 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 885 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_885_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 885 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_885_ok : checkLimbsB 32 4294967296 1009 1017 885 0 (spComb 0 case10MRow_885 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_886 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 886 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_886_bind : case10MRow_886 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 886 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_886_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 886 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_886_ok : checkLimbsB 32 4294967296 1009 1017 886 0 (spComb 0 case10MRow_886 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_887 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 887 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_887_bind : case10MRow_887 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 887 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_887_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 887 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_887_ok : checkLimbsB 32 4294967296 1009 1017 887 0 (spComb 0 case10MRow_887 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_888 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 888 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_888_bind : case10MRow_888 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 888 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_888_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 888 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_888_ok : checkLimbsB 32 4294967296 1009 1017 888 0 (spComb 0 case10MRow_888 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_889 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 889 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_889_bind : case10MRow_889 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 889 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_889_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 889 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_889_ok : checkLimbsB 32 4294967296 1009 1017 889 0 (spComb 0 case10MRow_889 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_890 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 890 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_890_bind : case10MRow_890 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 890 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_890_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 890 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_890_ok : checkLimbsB 32 4294967296 1009 1017 890 0 (spComb 0 case10MRow_890 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_891 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 891 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_891_bind : case10MRow_891 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 891 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_891_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 891 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_891_ok : checkLimbsB 32 4294967296 1009 1017 891 0 (spComb 0 case10MRow_891 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_892 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 892 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_892_bind : case10MRow_892 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 892 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_892_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 892 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_892_ok : checkLimbsB 32 4294967296 1009 1017 892 0 (spComb 0 case10MRow_892 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_893 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 893 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_893_bind : case10MRow_893 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 893 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_893_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 893 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_893_ok : checkLimbsB 32 4294967296 1009 1017 893 0 (spComb 0 case10MRow_893 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_894 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 894 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_894_bind : case10MRow_894 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 894 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_894_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 894 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_894_ok : checkLimbsB 32 4294967296 1009 1017 894 0 (spComb 0 case10MRow_894 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_895 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 895 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_895_bind : case10MRow_895 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 895 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_895_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 895 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_895_ok : checkLimbsB 32 4294967296 1009 1017 895 0 (spComb 0 case10MRow_895 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_896 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 896 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_896_bind : case10MRow_896 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 896 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_896_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 896 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_896_ok : checkLimbsB 32 4294967296 1009 1017 896 0 (spComb 0 case10MRow_896 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_897 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 897 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_897_bind : case10MRow_897 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 897 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_897_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 897 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_897_ok : checkLimbsB 32 4294967296 1009 1017 897 0 (spComb 0 case10MRow_897 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_898 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 898 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_898_bind : case10MRow_898 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 898 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_898_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 898 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_898_ok : checkLimbsB 32 4294967296 1009 1017 898 0 (spComb 0 case10MRow_898 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_899 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 899 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_899_bind : case10MRow_899 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 899 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_899_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 899 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_899_ok : checkLimbsB 32 4294967296 1009 1017 899 0 (spComb 0 case10MRow_899 case10NPacked) = true := case10Product (by decide +kernel)

end Conjectures.Erdos.P931
