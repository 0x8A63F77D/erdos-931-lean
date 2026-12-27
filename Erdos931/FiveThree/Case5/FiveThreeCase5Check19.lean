module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_876 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 876 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_876_bind : case5MRow_876 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 876 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_876_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 876 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_876_ok : checkLimbsB 32 4294967296 1009 1397 876 0 (spComb 0 case5MRow_876 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_877 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 877 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_877_bind : case5MRow_877 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 877 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_877_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 877 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_877_ok : checkLimbsB 32 4294967296 1009 1397 877 0 (spComb 0 case5MRow_877 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_878 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 878 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_878_bind : case5MRow_878 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 878 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_878_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 878 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_878_ok : checkLimbsB 32 4294967296 1009 1397 878 0 (spComb 0 case5MRow_878 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_879 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 879 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_879_bind : case5MRow_879 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 879 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_879_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 879 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_879_ok : checkLimbsB 32 4294967296 1009 1397 879 0 (spComb 0 case5MRow_879 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_880 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 880 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_880_bind : case5MRow_880 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 880 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_880_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 880 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_880_ok : checkLimbsB 32 4294967296 1009 1397 880 0 (spComb 0 case5MRow_880 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_881 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 881 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_881_bind : case5MRow_881 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 881 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_881_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 881 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_881_ok : checkLimbsB 32 4294967296 1009 1397 881 0 (spComb 0 case5MRow_881 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_882 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 882 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_882_bind : case5MRow_882 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 882 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_882_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 882 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_882_ok : checkLimbsB 32 4294967296 1009 1397 882 0 (spComb 0 case5MRow_882 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_883 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 883 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_883_bind : case5MRow_883 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 883 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_883_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 883 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_883_ok : checkLimbsB 32 4294967296 1009 1397 883 0 (spComb 0 case5MRow_883 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_884 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 884 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_884_bind : case5MRow_884 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 884 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_884_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 884 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_884_ok : checkLimbsB 32 4294967296 1009 1397 884 0 (spComb 0 case5MRow_884 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_885 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 885 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_885_bind : case5MRow_885 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 885 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_885_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 885 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_885_ok : checkLimbsB 32 4294967296 1009 1397 885 0 (spComb 0 case5MRow_885 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_886 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 886 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_886_bind : case5MRow_886 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 886 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_886_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 886 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_886_ok : checkLimbsB 32 4294967296 1009 1397 886 0 (spComb 0 case5MRow_886 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_887 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 887 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_887_bind : case5MRow_887 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 887 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_887_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 887 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_887_ok : checkLimbsB 32 4294967296 1009 1397 887 0 (spComb 0 case5MRow_887 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_888 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 888 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_888_bind : case5MRow_888 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 888 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_888_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 888 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_888_ok : checkLimbsB 32 4294967296 1009 1397 888 0 (spComb 0 case5MRow_888 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_889 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 889 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_889_bind : case5MRow_889 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 889 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_889_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 889 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_889_ok : checkLimbsB 32 4294967296 1009 1397 889 0 (spComb 0 case5MRow_889 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_890 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 890 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_890_bind : case5MRow_890 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 890 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_890_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 890 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_890_ok : checkLimbsB 32 4294967296 1009 1397 890 0 (spComb 0 case5MRow_890 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_891 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 891 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_891_bind : case5MRow_891 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 891 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_891_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 891 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_891_ok : checkLimbsB 32 4294967296 1009 1397 891 0 (spComb 0 case5MRow_891 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_892 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 892 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_892_bind : case5MRow_892 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 892 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_892_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 892 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_892_ok : checkLimbsB 32 4294967296 1009 1397 892 0 (spComb 0 case5MRow_892 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_893 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 893 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_893_bind : case5MRow_893 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 893 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_893_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 893 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_893_ok : checkLimbsB 32 4294967296 1009 1397 893 0 (spComb 0 case5MRow_893 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_894 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 894 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_894_bind : case5MRow_894 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 894 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_894_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 894 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_894_ok : checkLimbsB 32 4294967296 1009 1397 894 0 (spComb 0 case5MRow_894 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_895 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 895 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_895_bind : case5MRow_895 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 895 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_895_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 895 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_895_ok : checkLimbsB 32 4294967296 1009 1397 895 0 (spComb 0 case5MRow_895 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_896 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 896 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_896_bind : case5MRow_896 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 896 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_896_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 896 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_896_ok : checkLimbsB 32 4294967296 1009 1397 896 0 (spComb 0 case5MRow_896 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_897 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 897 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_897_bind : case5MRow_897 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 897 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_897_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 897 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_897_ok : checkLimbsB 32 4294967296 1009 1397 897 0 (spComb 0 case5MRow_897 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_898 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 898 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_898_bind : case5MRow_898 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 898 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_898_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 898 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_898_ok : checkLimbsB 32 4294967296 1009 1397 898 0 (spComb 0 case5MRow_898 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_899 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 899 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_899_bind : case5MRow_899 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 899 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_899_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 899 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_899_ok : checkLimbsB 32 4294967296 1009 1397 899 0 (spComb 0 case5MRow_899 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_900 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 900 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_900_bind : case5MRow_900 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 900 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_900_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 900 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_900_ok : checkLimbsB 32 4294967296 1009 1397 900 0 (spComb 0 case5MRow_900 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_901 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 901 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_901_bind : case5MRow_901 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 901 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_901_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 901 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_901_ok : checkLimbsB 32 4294967296 1009 1397 901 0 (spComb 0 case5MRow_901 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_902 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 902 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_902_bind : case5MRow_902 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 902 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_902_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 902 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_902_ok : checkLimbsB 32 4294967296 1009 1397 902 0 (spComb 0 case5MRow_902 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_903 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 903 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_903_bind : case5MRow_903 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 903 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_903_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 903 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_903_ok : checkLimbsB 32 4294967296 1009 1397 903 0 (spComb 0 case5MRow_903 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_904 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 904 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_904_bind : case5MRow_904 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 904 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_904_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 904 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_904_ok : checkLimbsB 32 4294967296 1009 1397 904 0 (spComb 0 case5MRow_904 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_905 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 905 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_905_bind : case5MRow_905 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 905 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_905_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 905 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_905_ok : checkLimbsB 32 4294967296 1009 1397 905 0 (spComb 0 case5MRow_905 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_906 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 906 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_906_bind : case5MRow_906 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 906 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_906_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 906 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_906_ok : checkLimbsB 32 4294967296 1009 1397 906 0 (spComb 0 case5MRow_906 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_907 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 907 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_907_bind : case5MRow_907 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 907 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_907_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 907 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_907_ok : checkLimbsB 32 4294967296 1009 1397 907 0 (spComb 0 case5MRow_907 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_908 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 908 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_908_bind : case5MRow_908 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 908 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_908_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 908 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_908_ok : checkLimbsB 32 4294967296 1009 1397 908 0 (spComb 0 case5MRow_908 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_909 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 909 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_909_bind : case5MRow_909 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 909 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_909_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 909 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_909_ok : checkLimbsB 32 4294967296 1009 1397 909 0 (spComb 0 case5MRow_909 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_910 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 910 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_910_bind : case5MRow_910 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 910 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_910_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 910 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_910_ok : checkLimbsB 32 4294967296 1009 1397 910 0 (spComb 0 case5MRow_910 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_911 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 911 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_911_bind : case5MRow_911 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 911 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_911_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 911 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_911_ok : checkLimbsB 32 4294967296 1009 1397 911 0 (spComb 0 case5MRow_911 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_912 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 912 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_912_bind : case5MRow_912 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 912 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_912_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 912 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_912_ok : checkLimbsB 32 4294967296 1009 1397 912 0 (spComb 0 case5MRow_912 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_913 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 913 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_913_bind : case5MRow_913 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 913 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_913_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 913 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_913_ok : checkLimbsB 32 4294967296 1009 1397 913 0 (spComb 0 case5MRow_913 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_914 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 914 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_914_bind : case5MRow_914 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 914 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_914_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 914 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_914_ok : checkLimbsB 32 4294967296 1009 1397 914 0 (spComb 0 case5MRow_914 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_915 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 915 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_915_bind : case5MRow_915 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 915 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_915_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 915 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_915_ok : checkLimbsB 32 4294967296 1009 1397 915 0 (spComb 0 case5MRow_915 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_916 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 916 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_916_bind : case5MRow_916 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 916 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_916_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 916 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_916_ok : checkLimbsB 32 4294967296 1009 1397 916 0 (spComb 0 case5MRow_916 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_917 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 917 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_917_bind : case5MRow_917 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 917 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_917_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 917 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_917_ok : checkLimbsB 32 4294967296 1009 1397 917 0 (spComb 0 case5MRow_917 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_918 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 918 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_918_bind : case5MRow_918 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 918 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_918_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 918 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_918_ok : checkLimbsB 32 4294967296 1009 1397 918 0 (spComb 0 case5MRow_918 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_919 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 919 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_919_bind : case5MRow_919 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 919 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_919_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 919 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_919_ok : checkLimbsB 32 4294967296 1009 1397 919 0 (spComb 0 case5MRow_919 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_920 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 920 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_920_bind : case5MRow_920 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 920 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_920_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 920 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_920_ok : checkLimbsB 32 4294967296 1009 1397 920 0 (spComb 0 case5MRow_920 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_921 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 921 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_921_bind : case5MRow_921 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 921 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_921_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 921 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_921_ok : checkLimbsB 32 4294967296 1009 1397 921 0 (spComb 0 case5MRow_921 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_922 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 922 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_922_bind : case5MRow_922 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 922 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_922_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 922 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_922_ok : checkLimbsB 32 4294967296 1009 1397 922 0 (spComb 0 case5MRow_922 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_923 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 923 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_923_bind : case5MRow_923 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 923 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_923_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 923 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_923_ok : checkLimbsB 32 4294967296 1009 1397 923 0 (spComb 0 case5MRow_923 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_19 : List (List ℕ) := [
  case5MRow_876, case5MRow_877, case5MRow_878, case5MRow_879, case5MRow_880, case5MRow_881, case5MRow_882, case5MRow_883,
  case5MRow_884, case5MRow_885, case5MRow_886, case5MRow_887, case5MRow_888, case5MRow_889, case5MRow_890, case5MRow_891,
  case5MRow_892, case5MRow_893, case5MRow_894, case5MRow_895, case5MRow_896, case5MRow_897, case5MRow_898, case5MRow_899,
  case5MRow_900, case5MRow_901, case5MRow_902, case5MRow_903, case5MRow_904, case5MRow_905, case5MRow_906, case5MRow_907,
  case5MRow_908, case5MRow_909, case5MRow_910, case5MRow_911, case5MRow_912, case5MRow_913, case5MRow_914, case5MRow_915,
  case5MRow_916, case5MRow_917, case5MRow_918, case5MRow_919, case5MRow_920, case5MRow_921, case5MRow_922, case5MRow_923
]
theorem case5MRows_19_len : case5MRows_19.length = 48 := by simp only [case5MRows_19, List.length_cons, List.length_nil]

theorem case5NBound_c19 (i : ℕ) (h1 : 876 ≤ i) (h2 : i < 924) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 900
    (Packed53.rangeSplit 888
      (Packed53.rangeSplit 882
        (Packed53.rangeSplit 879
          (Packed53.rangeSplit 877
            (Packed53.rangeOne case5NBound_876_ok)
            (Packed53.rangeSplit 878
              (Packed53.rangeOne case5NBound_877_ok)
              (Packed53.rangeOne case5NBound_878_ok)))
          (Packed53.rangeSplit 880
            (Packed53.rangeOne case5NBound_879_ok)
            (Packed53.rangeSplit 881
              (Packed53.rangeOne case5NBound_880_ok)
              (Packed53.rangeOne case5NBound_881_ok))))
        (Packed53.rangeSplit 885
          (Packed53.rangeSplit 883
            (Packed53.rangeOne case5NBound_882_ok)
            (Packed53.rangeSplit 884
              (Packed53.rangeOne case5NBound_883_ok)
              (Packed53.rangeOne case5NBound_884_ok)))
          (Packed53.rangeSplit 886
            (Packed53.rangeOne case5NBound_885_ok)
            (Packed53.rangeSplit 887
              (Packed53.rangeOne case5NBound_886_ok)
              (Packed53.rangeOne case5NBound_887_ok)))))
      (Packed53.rangeSplit 894
        (Packed53.rangeSplit 891
          (Packed53.rangeSplit 889
            (Packed53.rangeOne case5NBound_888_ok)
            (Packed53.rangeSplit 890
              (Packed53.rangeOne case5NBound_889_ok)
              (Packed53.rangeOne case5NBound_890_ok)))
          (Packed53.rangeSplit 892
            (Packed53.rangeOne case5NBound_891_ok)
            (Packed53.rangeSplit 893
              (Packed53.rangeOne case5NBound_892_ok)
              (Packed53.rangeOne case5NBound_893_ok))))
        (Packed53.rangeSplit 897
          (Packed53.rangeSplit 895
            (Packed53.rangeOne case5NBound_894_ok)
            (Packed53.rangeSplit 896
              (Packed53.rangeOne case5NBound_895_ok)
              (Packed53.rangeOne case5NBound_896_ok)))
          (Packed53.rangeSplit 898
            (Packed53.rangeOne case5NBound_897_ok)
            (Packed53.rangeSplit 899
              (Packed53.rangeOne case5NBound_898_ok)
              (Packed53.rangeOne case5NBound_899_ok))))))
    (Packed53.rangeSplit 912
      (Packed53.rangeSplit 906
        (Packed53.rangeSplit 903
          (Packed53.rangeSplit 901
            (Packed53.rangeOne case5NBound_900_ok)
            (Packed53.rangeSplit 902
              (Packed53.rangeOne case5NBound_901_ok)
              (Packed53.rangeOne case5NBound_902_ok)))
          (Packed53.rangeSplit 904
            (Packed53.rangeOne case5NBound_903_ok)
            (Packed53.rangeSplit 905
              (Packed53.rangeOne case5NBound_904_ok)
              (Packed53.rangeOne case5NBound_905_ok))))
        (Packed53.rangeSplit 909
          (Packed53.rangeSplit 907
            (Packed53.rangeOne case5NBound_906_ok)
            (Packed53.rangeSplit 908
              (Packed53.rangeOne case5NBound_907_ok)
              (Packed53.rangeOne case5NBound_908_ok)))
          (Packed53.rangeSplit 910
            (Packed53.rangeOne case5NBound_909_ok)
            (Packed53.rangeSplit 911
              (Packed53.rangeOne case5NBound_910_ok)
              (Packed53.rangeOne case5NBound_911_ok)))))
      (Packed53.rangeSplit 918
        (Packed53.rangeSplit 915
          (Packed53.rangeSplit 913
            (Packed53.rangeOne case5NBound_912_ok)
            (Packed53.rangeSplit 914
              (Packed53.rangeOne case5NBound_913_ok)
              (Packed53.rangeOne case5NBound_914_ok)))
          (Packed53.rangeSplit 916
            (Packed53.rangeOne case5NBound_915_ok)
            (Packed53.rangeSplit 917
              (Packed53.rangeOne case5NBound_916_ok)
              (Packed53.rangeOne case5NBound_917_ok))))
        (Packed53.rangeSplit 921
          (Packed53.rangeSplit 919
            (Packed53.rangeOne case5NBound_918_ok)
            (Packed53.rangeSplit 920
              (Packed53.rangeOne case5NBound_919_ok)
              (Packed53.rangeOne case5NBound_920_ok)))
          (Packed53.rangeSplit 922
            (Packed53.rangeOne case5NBound_921_ok)
            (Packed53.rangeSplit 923
              (Packed53.rangeOne case5NBound_922_ok)
              (Packed53.rangeOne case5NBound_923_ok)))))))

theorem case5MRow_bind_c19 (i : ℕ) (h1 : 876 ≤ i) (h2 : i < 924) :
    case5MRows_19.getD (i - 876) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 900
    (Packed53.rangeSplit 888
      (Packed53.rangeSplit 882
        (Packed53.rangeSplit 879
          (Packed53.rangeSplit 877
            (Packed53.rangeOne case5MRow_876_bind)
            (Packed53.rangeSplit 878
              (Packed53.rangeOne case5MRow_877_bind)
              (Packed53.rangeOne case5MRow_878_bind)))
          (Packed53.rangeSplit 880
            (Packed53.rangeOne case5MRow_879_bind)
            (Packed53.rangeSplit 881
              (Packed53.rangeOne case5MRow_880_bind)
              (Packed53.rangeOne case5MRow_881_bind))))
        (Packed53.rangeSplit 885
          (Packed53.rangeSplit 883
            (Packed53.rangeOne case5MRow_882_bind)
            (Packed53.rangeSplit 884
              (Packed53.rangeOne case5MRow_883_bind)
              (Packed53.rangeOne case5MRow_884_bind)))
          (Packed53.rangeSplit 886
            (Packed53.rangeOne case5MRow_885_bind)
            (Packed53.rangeSplit 887
              (Packed53.rangeOne case5MRow_886_bind)
              (Packed53.rangeOne case5MRow_887_bind)))))
      (Packed53.rangeSplit 894
        (Packed53.rangeSplit 891
          (Packed53.rangeSplit 889
            (Packed53.rangeOne case5MRow_888_bind)
            (Packed53.rangeSplit 890
              (Packed53.rangeOne case5MRow_889_bind)
              (Packed53.rangeOne case5MRow_890_bind)))
          (Packed53.rangeSplit 892
            (Packed53.rangeOne case5MRow_891_bind)
            (Packed53.rangeSplit 893
              (Packed53.rangeOne case5MRow_892_bind)
              (Packed53.rangeOne case5MRow_893_bind))))
        (Packed53.rangeSplit 897
          (Packed53.rangeSplit 895
            (Packed53.rangeOne case5MRow_894_bind)
            (Packed53.rangeSplit 896
              (Packed53.rangeOne case5MRow_895_bind)
              (Packed53.rangeOne case5MRow_896_bind)))
          (Packed53.rangeSplit 898
            (Packed53.rangeOne case5MRow_897_bind)
            (Packed53.rangeSplit 899
              (Packed53.rangeOne case5MRow_898_bind)
              (Packed53.rangeOne case5MRow_899_bind))))))
    (Packed53.rangeSplit 912
      (Packed53.rangeSplit 906
        (Packed53.rangeSplit 903
          (Packed53.rangeSplit 901
            (Packed53.rangeOne case5MRow_900_bind)
            (Packed53.rangeSplit 902
              (Packed53.rangeOne case5MRow_901_bind)
              (Packed53.rangeOne case5MRow_902_bind)))
          (Packed53.rangeSplit 904
            (Packed53.rangeOne case5MRow_903_bind)
            (Packed53.rangeSplit 905
              (Packed53.rangeOne case5MRow_904_bind)
              (Packed53.rangeOne case5MRow_905_bind))))
        (Packed53.rangeSplit 909
          (Packed53.rangeSplit 907
            (Packed53.rangeOne case5MRow_906_bind)
            (Packed53.rangeSplit 908
              (Packed53.rangeOne case5MRow_907_bind)
              (Packed53.rangeOne case5MRow_908_bind)))
          (Packed53.rangeSplit 910
            (Packed53.rangeOne case5MRow_909_bind)
            (Packed53.rangeSplit 911
              (Packed53.rangeOne case5MRow_910_bind)
              (Packed53.rangeOne case5MRow_911_bind)))))
      (Packed53.rangeSplit 918
        (Packed53.rangeSplit 915
          (Packed53.rangeSplit 913
            (Packed53.rangeOne case5MRow_912_bind)
            (Packed53.rangeSplit 914
              (Packed53.rangeOne case5MRow_913_bind)
              (Packed53.rangeOne case5MRow_914_bind)))
          (Packed53.rangeSplit 916
            (Packed53.rangeOne case5MRow_915_bind)
            (Packed53.rangeSplit 917
              (Packed53.rangeOne case5MRow_916_bind)
              (Packed53.rangeOne case5MRow_917_bind))))
        (Packed53.rangeSplit 921
          (Packed53.rangeSplit 919
            (Packed53.rangeOne case5MRow_918_bind)
            (Packed53.rangeSplit 920
              (Packed53.rangeOne case5MRow_919_bind)
              (Packed53.rangeOne case5MRow_920_bind)))
          (Packed53.rangeSplit 922
            (Packed53.rangeOne case5MRow_921_bind)
            (Packed53.rangeSplit 923
              (Packed53.rangeOne case5MRow_922_bind)
              (Packed53.rangeOne case5MRow_923_bind)))))))

theorem case5Row_ok_c19 (i : ℕ) (h1 : 876 ≤ i) (h2 : i < 924) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_19.getD (i - 876) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 900
    (Packed53.rangeSplit 888
      (Packed53.rangeSplit 882
        (Packed53.rangeSplit 879
          (Packed53.rangeSplit 877
            (Packed53.rangeOne case5Row_876_ok)
            (Packed53.rangeSplit 878
              (Packed53.rangeOne case5Row_877_ok)
              (Packed53.rangeOne case5Row_878_ok)))
          (Packed53.rangeSplit 880
            (Packed53.rangeOne case5Row_879_ok)
            (Packed53.rangeSplit 881
              (Packed53.rangeOne case5Row_880_ok)
              (Packed53.rangeOne case5Row_881_ok))))
        (Packed53.rangeSplit 885
          (Packed53.rangeSplit 883
            (Packed53.rangeOne case5Row_882_ok)
            (Packed53.rangeSplit 884
              (Packed53.rangeOne case5Row_883_ok)
              (Packed53.rangeOne case5Row_884_ok)))
          (Packed53.rangeSplit 886
            (Packed53.rangeOne case5Row_885_ok)
            (Packed53.rangeSplit 887
              (Packed53.rangeOne case5Row_886_ok)
              (Packed53.rangeOne case5Row_887_ok)))))
      (Packed53.rangeSplit 894
        (Packed53.rangeSplit 891
          (Packed53.rangeSplit 889
            (Packed53.rangeOne case5Row_888_ok)
            (Packed53.rangeSplit 890
              (Packed53.rangeOne case5Row_889_ok)
              (Packed53.rangeOne case5Row_890_ok)))
          (Packed53.rangeSplit 892
            (Packed53.rangeOne case5Row_891_ok)
            (Packed53.rangeSplit 893
              (Packed53.rangeOne case5Row_892_ok)
              (Packed53.rangeOne case5Row_893_ok))))
        (Packed53.rangeSplit 897
          (Packed53.rangeSplit 895
            (Packed53.rangeOne case5Row_894_ok)
            (Packed53.rangeSplit 896
              (Packed53.rangeOne case5Row_895_ok)
              (Packed53.rangeOne case5Row_896_ok)))
          (Packed53.rangeSplit 898
            (Packed53.rangeOne case5Row_897_ok)
            (Packed53.rangeSplit 899
              (Packed53.rangeOne case5Row_898_ok)
              (Packed53.rangeOne case5Row_899_ok))))))
    (Packed53.rangeSplit 912
      (Packed53.rangeSplit 906
        (Packed53.rangeSplit 903
          (Packed53.rangeSplit 901
            (Packed53.rangeOne case5Row_900_ok)
            (Packed53.rangeSplit 902
              (Packed53.rangeOne case5Row_901_ok)
              (Packed53.rangeOne case5Row_902_ok)))
          (Packed53.rangeSplit 904
            (Packed53.rangeOne case5Row_903_ok)
            (Packed53.rangeSplit 905
              (Packed53.rangeOne case5Row_904_ok)
              (Packed53.rangeOne case5Row_905_ok))))
        (Packed53.rangeSplit 909
          (Packed53.rangeSplit 907
            (Packed53.rangeOne case5Row_906_ok)
            (Packed53.rangeSplit 908
              (Packed53.rangeOne case5Row_907_ok)
              (Packed53.rangeOne case5Row_908_ok)))
          (Packed53.rangeSplit 910
            (Packed53.rangeOne case5Row_909_ok)
            (Packed53.rangeSplit 911
              (Packed53.rangeOne case5Row_910_ok)
              (Packed53.rangeOne case5Row_911_ok)))))
      (Packed53.rangeSplit 918
        (Packed53.rangeSplit 915
          (Packed53.rangeSplit 913
            (Packed53.rangeOne case5Row_912_ok)
            (Packed53.rangeSplit 914
              (Packed53.rangeOne case5Row_913_ok)
              (Packed53.rangeOne case5Row_914_ok)))
          (Packed53.rangeSplit 916
            (Packed53.rangeOne case5Row_915_ok)
            (Packed53.rangeSplit 917
              (Packed53.rangeOne case5Row_916_ok)
              (Packed53.rangeOne case5Row_917_ok))))
        (Packed53.rangeSplit 921
          (Packed53.rangeSplit 919
            (Packed53.rangeOne case5Row_918_ok)
            (Packed53.rangeSplit 920
              (Packed53.rangeOne case5Row_919_ok)
              (Packed53.rangeOne case5Row_920_ok)))
          (Packed53.rangeSplit 922
            (Packed53.rangeOne case5Row_921_ok)
            (Packed53.rangeSplit 923
              (Packed53.rangeOne case5Row_922_ok)
              (Packed53.rangeOne case5Row_923_ok)))))))

end Conjectures.Erdos.P931
