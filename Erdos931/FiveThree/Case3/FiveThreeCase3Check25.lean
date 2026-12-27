module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_841 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 841 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_841_bind : case3MRow_841 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 841 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_841_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 841 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_841_ok : checkLimbsB 32 4294967296 1009 1649 841 0 (spComb 0 case3MRow_841 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_842 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 842 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_842_bind : case3MRow_842 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 842 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_842_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 842 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_842_ok : checkLimbsB 32 4294967296 1009 1649 842 0 (spComb 0 case3MRow_842 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_843 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 843 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_843_bind : case3MRow_843 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 843 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_843_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 843 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_843_ok : checkLimbsB 32 4294967296 1009 1649 843 0 (spComb 0 case3MRow_843 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_844 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 844 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_844_bind : case3MRow_844 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 844 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_844_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 844 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_844_ok : checkLimbsB 32 4294967296 1009 1649 844 0 (spComb 0 case3MRow_844 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_845 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 845 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_845_bind : case3MRow_845 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 845 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_845_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 845 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_845_ok : checkLimbsB 32 4294967296 1009 1649 845 0 (spComb 0 case3MRow_845 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_846 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 846 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_846_bind : case3MRow_846 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 846 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_846_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 846 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_846_ok : checkLimbsB 32 4294967296 1009 1649 846 0 (spComb 0 case3MRow_846 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_847 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 847 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_847_bind : case3MRow_847 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 847 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_847_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 847 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_847_ok : checkLimbsB 32 4294967296 1009 1649 847 0 (spComb 0 case3MRow_847 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_848 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 848 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_848_bind : case3MRow_848 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 848 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_848_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 848 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_848_ok : checkLimbsB 32 4294967296 1009 1649 848 0 (spComb 0 case3MRow_848 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_849 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 849 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_849_bind : case3MRow_849 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 849 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_849_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 849 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_849_ok : checkLimbsB 32 4294967296 1009 1649 849 0 (spComb 0 case3MRow_849 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_850 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 850 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_850_bind : case3MRow_850 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 850 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_850_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 850 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_850_ok : checkLimbsB 32 4294967296 1009 1649 850 0 (spComb 0 case3MRow_850 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_851 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 851 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_851_bind : case3MRow_851 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 851 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_851_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 851 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_851_ok : checkLimbsB 32 4294967296 1009 1649 851 0 (spComb 0 case3MRow_851 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_852 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 852 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_852_bind : case3MRow_852 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 852 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_852_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 852 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_852_ok : checkLimbsB 32 4294967296 1009 1649 852 0 (spComb 0 case3MRow_852 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_853 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 853 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_853_bind : case3MRow_853 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 853 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_853_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 853 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_853_ok : checkLimbsB 32 4294967296 1009 1649 853 0 (spComb 0 case3MRow_853 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_854 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 854 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_854_bind : case3MRow_854 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 854 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_854_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 854 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_854_ok : checkLimbsB 32 4294967296 1009 1649 854 0 (spComb 0 case3MRow_854 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_855 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 855 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_855_bind : case3MRow_855 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 855 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_855_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 855 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_855_ok : checkLimbsB 32 4294967296 1009 1649 855 0 (spComb 0 case3MRow_855 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_856 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 856 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_856_bind : case3MRow_856 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 856 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_856_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 856 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_856_ok : checkLimbsB 32 4294967296 1009 1649 856 0 (spComb 0 case3MRow_856 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_857 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 857 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_857_bind : case3MRow_857 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 857 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_857_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 857 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_857_ok : checkLimbsB 32 4294967296 1009 1649 857 0 (spComb 0 case3MRow_857 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_858 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 858 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_858_bind : case3MRow_858 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 858 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_858_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 858 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_858_ok : checkLimbsB 32 4294967296 1009 1649 858 0 (spComb 0 case3MRow_858 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_859 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 859 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_859_bind : case3MRow_859 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 859 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_859_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 859 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_859_ok : checkLimbsB 32 4294967296 1009 1649 859 0 (spComb 0 case3MRow_859 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_860 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 860 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_860_bind : case3MRow_860 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 860 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_860_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 860 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_860_ok : checkLimbsB 32 4294967296 1009 1649 860 0 (spComb 0 case3MRow_860 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_861 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 861 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_861_bind : case3MRow_861 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 861 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_861_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 861 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_861_ok : checkLimbsB 32 4294967296 1009 1649 861 0 (spComb 0 case3MRow_861 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_862 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 862 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_862_bind : case3MRow_862 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 862 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_862_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 862 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_862_ok : checkLimbsB 32 4294967296 1009 1649 862 0 (spComb 0 case3MRow_862 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_863 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 863 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_863_bind : case3MRow_863 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 863 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_863_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 863 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_863_ok : checkLimbsB 32 4294967296 1009 1649 863 0 (spComb 0 case3MRow_863 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_864 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 864 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_864_bind : case3MRow_864 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 864 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_864_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 864 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_864_ok : checkLimbsB 32 4294967296 1009 1649 864 0 (spComb 0 case3MRow_864 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_865 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 865 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_865_bind : case3MRow_865 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 865 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_865_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 865 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_865_ok : checkLimbsB 32 4294967296 1009 1649 865 0 (spComb 0 case3MRow_865 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_866 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 866 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_866_bind : case3MRow_866 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 866 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_866_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 866 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_866_ok : checkLimbsB 32 4294967296 1009 1649 866 0 (spComb 0 case3MRow_866 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_867 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 867 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_867_bind : case3MRow_867 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 867 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_867_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 867 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_867_ok : checkLimbsB 32 4294967296 1009 1649 867 0 (spComb 0 case3MRow_867 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_868 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 868 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_868_bind : case3MRow_868 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 868 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_868_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 868 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_868_ok : checkLimbsB 32 4294967296 1009 1649 868 0 (spComb 0 case3MRow_868 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_869 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 869 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_869_bind : case3MRow_869 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 869 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_869_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 869 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_869_ok : checkLimbsB 32 4294967296 1009 1649 869 0 (spComb 0 case3MRow_869 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_870 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 870 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_870_bind : case3MRow_870 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 870 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_870_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 870 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_870_ok : checkLimbsB 32 4294967296 1009 1649 870 0 (spComb 0 case3MRow_870 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_871 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 871 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_871_bind : case3MRow_871 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 871 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_871_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 871 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_871_ok : checkLimbsB 32 4294967296 1009 1649 871 0 (spComb 0 case3MRow_871 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_872 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 872 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_872_bind : case3MRow_872 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 872 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_872_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 872 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_872_ok : checkLimbsB 32 4294967296 1009 1649 872 0 (spComb 0 case3MRow_872 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_25 : List (List ℕ) := [
  case3MRow_841, case3MRow_842, case3MRow_843, case3MRow_844, case3MRow_845, case3MRow_846, case3MRow_847, case3MRow_848,
  case3MRow_849, case3MRow_850, case3MRow_851, case3MRow_852, case3MRow_853, case3MRow_854, case3MRow_855, case3MRow_856,
  case3MRow_857, case3MRow_858, case3MRow_859, case3MRow_860, case3MRow_861, case3MRow_862, case3MRow_863, case3MRow_864,
  case3MRow_865, case3MRow_866, case3MRow_867, case3MRow_868, case3MRow_869, case3MRow_870, case3MRow_871, case3MRow_872
]
theorem case3MRows_25_len : case3MRows_25.length = 32 := by simp only [case3MRows_25, List.length_cons, List.length_nil]

theorem case3NBound_c25 (i : ℕ) (h1 : 841 ≤ i) (h2 : i < 873) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 857
    (Packed53.rangeSplit 849
      (Packed53.rangeSplit 845
        (Packed53.rangeSplit 843
          (Packed53.rangeSplit 842
            (Packed53.rangeOne case3NBound_841_ok)
            (Packed53.rangeOne case3NBound_842_ok))
          (Packed53.rangeSplit 844
            (Packed53.rangeOne case3NBound_843_ok)
            (Packed53.rangeOne case3NBound_844_ok)))
        (Packed53.rangeSplit 847
          (Packed53.rangeSplit 846
            (Packed53.rangeOne case3NBound_845_ok)
            (Packed53.rangeOne case3NBound_846_ok))
          (Packed53.rangeSplit 848
            (Packed53.rangeOne case3NBound_847_ok)
            (Packed53.rangeOne case3NBound_848_ok))))
      (Packed53.rangeSplit 853
        (Packed53.rangeSplit 851
          (Packed53.rangeSplit 850
            (Packed53.rangeOne case3NBound_849_ok)
            (Packed53.rangeOne case3NBound_850_ok))
          (Packed53.rangeSplit 852
            (Packed53.rangeOne case3NBound_851_ok)
            (Packed53.rangeOne case3NBound_852_ok)))
        (Packed53.rangeSplit 855
          (Packed53.rangeSplit 854
            (Packed53.rangeOne case3NBound_853_ok)
            (Packed53.rangeOne case3NBound_854_ok))
          (Packed53.rangeSplit 856
            (Packed53.rangeOne case3NBound_855_ok)
            (Packed53.rangeOne case3NBound_856_ok)))))
    (Packed53.rangeSplit 865
      (Packed53.rangeSplit 861
        (Packed53.rangeSplit 859
          (Packed53.rangeSplit 858
            (Packed53.rangeOne case3NBound_857_ok)
            (Packed53.rangeOne case3NBound_858_ok))
          (Packed53.rangeSplit 860
            (Packed53.rangeOne case3NBound_859_ok)
            (Packed53.rangeOne case3NBound_860_ok)))
        (Packed53.rangeSplit 863
          (Packed53.rangeSplit 862
            (Packed53.rangeOne case3NBound_861_ok)
            (Packed53.rangeOne case3NBound_862_ok))
          (Packed53.rangeSplit 864
            (Packed53.rangeOne case3NBound_863_ok)
            (Packed53.rangeOne case3NBound_864_ok))))
      (Packed53.rangeSplit 869
        (Packed53.rangeSplit 867
          (Packed53.rangeSplit 866
            (Packed53.rangeOne case3NBound_865_ok)
            (Packed53.rangeOne case3NBound_866_ok))
          (Packed53.rangeSplit 868
            (Packed53.rangeOne case3NBound_867_ok)
            (Packed53.rangeOne case3NBound_868_ok)))
        (Packed53.rangeSplit 871
          (Packed53.rangeSplit 870
            (Packed53.rangeOne case3NBound_869_ok)
            (Packed53.rangeOne case3NBound_870_ok))
          (Packed53.rangeSplit 872
            (Packed53.rangeOne case3NBound_871_ok)
            (Packed53.rangeOne case3NBound_872_ok))))))

theorem case3MRow_bind_c25 (i : ℕ) (h1 : 841 ≤ i) (h2 : i < 873) :
    case3MRows_25.getD (i - 841) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 857
    (Packed53.rangeSplit 849
      (Packed53.rangeSplit 845
        (Packed53.rangeSplit 843
          (Packed53.rangeSplit 842
            (Packed53.rangeOne case3MRow_841_bind)
            (Packed53.rangeOne case3MRow_842_bind))
          (Packed53.rangeSplit 844
            (Packed53.rangeOne case3MRow_843_bind)
            (Packed53.rangeOne case3MRow_844_bind)))
        (Packed53.rangeSplit 847
          (Packed53.rangeSplit 846
            (Packed53.rangeOne case3MRow_845_bind)
            (Packed53.rangeOne case3MRow_846_bind))
          (Packed53.rangeSplit 848
            (Packed53.rangeOne case3MRow_847_bind)
            (Packed53.rangeOne case3MRow_848_bind))))
      (Packed53.rangeSplit 853
        (Packed53.rangeSplit 851
          (Packed53.rangeSplit 850
            (Packed53.rangeOne case3MRow_849_bind)
            (Packed53.rangeOne case3MRow_850_bind))
          (Packed53.rangeSplit 852
            (Packed53.rangeOne case3MRow_851_bind)
            (Packed53.rangeOne case3MRow_852_bind)))
        (Packed53.rangeSplit 855
          (Packed53.rangeSplit 854
            (Packed53.rangeOne case3MRow_853_bind)
            (Packed53.rangeOne case3MRow_854_bind))
          (Packed53.rangeSplit 856
            (Packed53.rangeOne case3MRow_855_bind)
            (Packed53.rangeOne case3MRow_856_bind)))))
    (Packed53.rangeSplit 865
      (Packed53.rangeSplit 861
        (Packed53.rangeSplit 859
          (Packed53.rangeSplit 858
            (Packed53.rangeOne case3MRow_857_bind)
            (Packed53.rangeOne case3MRow_858_bind))
          (Packed53.rangeSplit 860
            (Packed53.rangeOne case3MRow_859_bind)
            (Packed53.rangeOne case3MRow_860_bind)))
        (Packed53.rangeSplit 863
          (Packed53.rangeSplit 862
            (Packed53.rangeOne case3MRow_861_bind)
            (Packed53.rangeOne case3MRow_862_bind))
          (Packed53.rangeSplit 864
            (Packed53.rangeOne case3MRow_863_bind)
            (Packed53.rangeOne case3MRow_864_bind))))
      (Packed53.rangeSplit 869
        (Packed53.rangeSplit 867
          (Packed53.rangeSplit 866
            (Packed53.rangeOne case3MRow_865_bind)
            (Packed53.rangeOne case3MRow_866_bind))
          (Packed53.rangeSplit 868
            (Packed53.rangeOne case3MRow_867_bind)
            (Packed53.rangeOne case3MRow_868_bind)))
        (Packed53.rangeSplit 871
          (Packed53.rangeSplit 870
            (Packed53.rangeOne case3MRow_869_bind)
            (Packed53.rangeOne case3MRow_870_bind))
          (Packed53.rangeSplit 872
            (Packed53.rangeOne case3MRow_871_bind)
            (Packed53.rangeOne case3MRow_872_bind))))))

theorem case3Row_ok_c25 (i : ℕ) (h1 : 841 ≤ i) (h2 : i < 873) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_25.getD (i - 841) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 857
    (Packed53.rangeSplit 849
      (Packed53.rangeSplit 845
        (Packed53.rangeSplit 843
          (Packed53.rangeSplit 842
            (Packed53.rangeOne case3Row_841_ok)
            (Packed53.rangeOne case3Row_842_ok))
          (Packed53.rangeSplit 844
            (Packed53.rangeOne case3Row_843_ok)
            (Packed53.rangeOne case3Row_844_ok)))
        (Packed53.rangeSplit 847
          (Packed53.rangeSplit 846
            (Packed53.rangeOne case3Row_845_ok)
            (Packed53.rangeOne case3Row_846_ok))
          (Packed53.rangeSplit 848
            (Packed53.rangeOne case3Row_847_ok)
            (Packed53.rangeOne case3Row_848_ok))))
      (Packed53.rangeSplit 853
        (Packed53.rangeSplit 851
          (Packed53.rangeSplit 850
            (Packed53.rangeOne case3Row_849_ok)
            (Packed53.rangeOne case3Row_850_ok))
          (Packed53.rangeSplit 852
            (Packed53.rangeOne case3Row_851_ok)
            (Packed53.rangeOne case3Row_852_ok)))
        (Packed53.rangeSplit 855
          (Packed53.rangeSplit 854
            (Packed53.rangeOne case3Row_853_ok)
            (Packed53.rangeOne case3Row_854_ok))
          (Packed53.rangeSplit 856
            (Packed53.rangeOne case3Row_855_ok)
            (Packed53.rangeOne case3Row_856_ok)))))
    (Packed53.rangeSplit 865
      (Packed53.rangeSplit 861
        (Packed53.rangeSplit 859
          (Packed53.rangeSplit 858
            (Packed53.rangeOne case3Row_857_ok)
            (Packed53.rangeOne case3Row_858_ok))
          (Packed53.rangeSplit 860
            (Packed53.rangeOne case3Row_859_ok)
            (Packed53.rangeOne case3Row_860_ok)))
        (Packed53.rangeSplit 863
          (Packed53.rangeSplit 862
            (Packed53.rangeOne case3Row_861_ok)
            (Packed53.rangeOne case3Row_862_ok))
          (Packed53.rangeSplit 864
            (Packed53.rangeOne case3Row_863_ok)
            (Packed53.rangeOne case3Row_864_ok))))
      (Packed53.rangeSplit 869
        (Packed53.rangeSplit 867
          (Packed53.rangeSplit 866
            (Packed53.rangeOne case3Row_865_ok)
            (Packed53.rangeOne case3Row_866_ok))
          (Packed53.rangeSplit 868
            (Packed53.rangeOne case3Row_867_ok)
            (Packed53.rangeOne case3Row_868_ok)))
        (Packed53.rangeSplit 871
          (Packed53.rangeSplit 870
            (Packed53.rangeOne case3Row_869_ok)
            (Packed53.rangeOne case3Row_870_ok))
          (Packed53.rangeSplit 872
            (Packed53.rangeOne case3Row_871_ok)
            (Packed53.rangeOne case3Row_872_ok))))))

end Conjectures.Erdos.P931
