module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_873 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 873 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_873_bind : case3MRow_873 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 873 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_873_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 873 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_873_ok : checkLimbsB 32 4294967296 1009 1649 873 0 (spComb 0 case3MRow_873 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_874 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 874 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_874_bind : case3MRow_874 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 874 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_874_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 874 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_874_ok : checkLimbsB 32 4294967296 1009 1649 874 0 (spComb 0 case3MRow_874 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_875 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 875 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_875_bind : case3MRow_875 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 875 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_875_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 875 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_875_ok : checkLimbsB 32 4294967296 1009 1649 875 0 (spComb 0 case3MRow_875 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_876 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 876 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_876_bind : case3MRow_876 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 876 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_876_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 876 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_876_ok : checkLimbsB 32 4294967296 1009 1649 876 0 (spComb 0 case3MRow_876 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_877 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 877 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_877_bind : case3MRow_877 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 877 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_877_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 877 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_877_ok : checkLimbsB 32 4294967296 1009 1649 877 0 (spComb 0 case3MRow_877 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_878 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 878 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_878_bind : case3MRow_878 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 878 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_878_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 878 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_878_ok : checkLimbsB 32 4294967296 1009 1649 878 0 (spComb 0 case3MRow_878 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_879 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 879 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_879_bind : case3MRow_879 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 879 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_879_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 879 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_879_ok : checkLimbsB 32 4294967296 1009 1649 879 0 (spComb 0 case3MRow_879 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_880 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 880 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_880_bind : case3MRow_880 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 880 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_880_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 880 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_880_ok : checkLimbsB 32 4294967296 1009 1649 880 0 (spComb 0 case3MRow_880 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_881 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 881 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_881_bind : case3MRow_881 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 881 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_881_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 881 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_881_ok : checkLimbsB 32 4294967296 1009 1649 881 0 (spComb 0 case3MRow_881 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_882 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 882 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_882_bind : case3MRow_882 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 882 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_882_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 882 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_882_ok : checkLimbsB 32 4294967296 1009 1649 882 0 (spComb 0 case3MRow_882 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_883 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 883 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_883_bind : case3MRow_883 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 883 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_883_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 883 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_883_ok : checkLimbsB 32 4294967296 1009 1649 883 0 (spComb 0 case3MRow_883 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_884 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 884 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_884_bind : case3MRow_884 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 884 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_884_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 884 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_884_ok : checkLimbsB 32 4294967296 1009 1649 884 0 (spComb 0 case3MRow_884 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_885 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 885 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_885_bind : case3MRow_885 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 885 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_885_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 885 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_885_ok : checkLimbsB 32 4294967296 1009 1649 885 0 (spComb 0 case3MRow_885 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_886 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 886 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_886_bind : case3MRow_886 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 886 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_886_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 886 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_886_ok : checkLimbsB 32 4294967296 1009 1649 886 0 (spComb 0 case3MRow_886 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_887 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 887 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_887_bind : case3MRow_887 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 887 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_887_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 887 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_887_ok : checkLimbsB 32 4294967296 1009 1649 887 0 (spComb 0 case3MRow_887 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_888 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 888 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_888_bind : case3MRow_888 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 888 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_888_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 888 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_888_ok : checkLimbsB 32 4294967296 1009 1649 888 0 (spComb 0 case3MRow_888 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_889 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 889 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_889_bind : case3MRow_889 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 889 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_889_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 889 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_889_ok : checkLimbsB 32 4294967296 1009 1649 889 0 (spComb 0 case3MRow_889 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_890 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 890 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_890_bind : case3MRow_890 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 890 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_890_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 890 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_890_ok : checkLimbsB 32 4294967296 1009 1649 890 0 (spComb 0 case3MRow_890 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_891 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 891 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_891_bind : case3MRow_891 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 891 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_891_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 891 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_891_ok : checkLimbsB 32 4294967296 1009 1649 891 0 (spComb 0 case3MRow_891 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_892 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 892 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_892_bind : case3MRow_892 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 892 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_892_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 892 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_892_ok : checkLimbsB 32 4294967296 1009 1649 892 0 (spComb 0 case3MRow_892 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_893 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 893 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_893_bind : case3MRow_893 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 893 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_893_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 893 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_893_ok : checkLimbsB 32 4294967296 1009 1649 893 0 (spComb 0 case3MRow_893 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_894 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 894 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_894_bind : case3MRow_894 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 894 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_894_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 894 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_894_ok : checkLimbsB 32 4294967296 1009 1649 894 0 (spComb 0 case3MRow_894 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_895 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 895 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_895_bind : case3MRow_895 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 895 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_895_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 895 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_895_ok : checkLimbsB 32 4294967296 1009 1649 895 0 (spComb 0 case3MRow_895 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_896 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 896 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_896_bind : case3MRow_896 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 896 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_896_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 896 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_896_ok : checkLimbsB 32 4294967296 1009 1649 896 0 (spComb 0 case3MRow_896 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_897 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 897 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_897_bind : case3MRow_897 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 897 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_897_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 897 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_897_ok : checkLimbsB 32 4294967296 1009 1649 897 0 (spComb 0 case3MRow_897 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_898 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 898 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_898_bind : case3MRow_898 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 898 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_898_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 898 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_898_ok : checkLimbsB 32 4294967296 1009 1649 898 0 (spComb 0 case3MRow_898 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_899 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 899 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_899_bind : case3MRow_899 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 899 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_899_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 899 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_899_ok : checkLimbsB 32 4294967296 1009 1649 899 0 (spComb 0 case3MRow_899 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_900 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 900 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_900_bind : case3MRow_900 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 900 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_900_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 900 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_900_ok : checkLimbsB 32 4294967296 1009 1649 900 0 (spComb 0 case3MRow_900 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_901 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 901 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_901_bind : case3MRow_901 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 901 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_901_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 901 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_901_ok : checkLimbsB 32 4294967296 1009 1649 901 0 (spComb 0 case3MRow_901 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_902 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 902 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_902_bind : case3MRow_902 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 902 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_902_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 902 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_902_ok : checkLimbsB 32 4294967296 1009 1649 902 0 (spComb 0 case3MRow_902 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_903 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 903 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_903_bind : case3MRow_903 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 903 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_903_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 903 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_903_ok : checkLimbsB 32 4294967296 1009 1649 903 0 (spComb 0 case3MRow_903 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_26 : List (List ℕ) := [
  case3MRow_873, case3MRow_874, case3MRow_875, case3MRow_876, case3MRow_877, case3MRow_878, case3MRow_879, case3MRow_880,
  case3MRow_881, case3MRow_882, case3MRow_883, case3MRow_884, case3MRow_885, case3MRow_886, case3MRow_887, case3MRow_888,
  case3MRow_889, case3MRow_890, case3MRow_891, case3MRow_892, case3MRow_893, case3MRow_894, case3MRow_895, case3MRow_896,
  case3MRow_897, case3MRow_898, case3MRow_899, case3MRow_900, case3MRow_901, case3MRow_902, case3MRow_903
]
theorem case3MRows_26_len : case3MRows_26.length = 31 := by simp only [case3MRows_26, List.length_cons, List.length_nil]

theorem case3NBound_c26 (i : ℕ) (h1 : 873 ≤ i) (h2 : i < 904) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 888
    (Packed53.rangeSplit 880
      (Packed53.rangeSplit 876
        (Packed53.rangeSplit 874
          (Packed53.rangeOne case3NBound_873_ok)
          (Packed53.rangeSplit 875
            (Packed53.rangeOne case3NBound_874_ok)
            (Packed53.rangeOne case3NBound_875_ok)))
        (Packed53.rangeSplit 878
          (Packed53.rangeSplit 877
            (Packed53.rangeOne case3NBound_876_ok)
            (Packed53.rangeOne case3NBound_877_ok))
          (Packed53.rangeSplit 879
            (Packed53.rangeOne case3NBound_878_ok)
            (Packed53.rangeOne case3NBound_879_ok))))
      (Packed53.rangeSplit 884
        (Packed53.rangeSplit 882
          (Packed53.rangeSplit 881
            (Packed53.rangeOne case3NBound_880_ok)
            (Packed53.rangeOne case3NBound_881_ok))
          (Packed53.rangeSplit 883
            (Packed53.rangeOne case3NBound_882_ok)
            (Packed53.rangeOne case3NBound_883_ok)))
        (Packed53.rangeSplit 886
          (Packed53.rangeSplit 885
            (Packed53.rangeOne case3NBound_884_ok)
            (Packed53.rangeOne case3NBound_885_ok))
          (Packed53.rangeSplit 887
            (Packed53.rangeOne case3NBound_886_ok)
            (Packed53.rangeOne case3NBound_887_ok)))))
    (Packed53.rangeSplit 896
      (Packed53.rangeSplit 892
        (Packed53.rangeSplit 890
          (Packed53.rangeSplit 889
            (Packed53.rangeOne case3NBound_888_ok)
            (Packed53.rangeOne case3NBound_889_ok))
          (Packed53.rangeSplit 891
            (Packed53.rangeOne case3NBound_890_ok)
            (Packed53.rangeOne case3NBound_891_ok)))
        (Packed53.rangeSplit 894
          (Packed53.rangeSplit 893
            (Packed53.rangeOne case3NBound_892_ok)
            (Packed53.rangeOne case3NBound_893_ok))
          (Packed53.rangeSplit 895
            (Packed53.rangeOne case3NBound_894_ok)
            (Packed53.rangeOne case3NBound_895_ok))))
      (Packed53.rangeSplit 900
        (Packed53.rangeSplit 898
          (Packed53.rangeSplit 897
            (Packed53.rangeOne case3NBound_896_ok)
            (Packed53.rangeOne case3NBound_897_ok))
          (Packed53.rangeSplit 899
            (Packed53.rangeOne case3NBound_898_ok)
            (Packed53.rangeOne case3NBound_899_ok)))
        (Packed53.rangeSplit 902
          (Packed53.rangeSplit 901
            (Packed53.rangeOne case3NBound_900_ok)
            (Packed53.rangeOne case3NBound_901_ok))
          (Packed53.rangeSplit 903
            (Packed53.rangeOne case3NBound_902_ok)
            (Packed53.rangeOne case3NBound_903_ok))))))

theorem case3MRow_bind_c26 (i : ℕ) (h1 : 873 ≤ i) (h2 : i < 904) :
    case3MRows_26.getD (i - 873) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 888
    (Packed53.rangeSplit 880
      (Packed53.rangeSplit 876
        (Packed53.rangeSplit 874
          (Packed53.rangeOne case3MRow_873_bind)
          (Packed53.rangeSplit 875
            (Packed53.rangeOne case3MRow_874_bind)
            (Packed53.rangeOne case3MRow_875_bind)))
        (Packed53.rangeSplit 878
          (Packed53.rangeSplit 877
            (Packed53.rangeOne case3MRow_876_bind)
            (Packed53.rangeOne case3MRow_877_bind))
          (Packed53.rangeSplit 879
            (Packed53.rangeOne case3MRow_878_bind)
            (Packed53.rangeOne case3MRow_879_bind))))
      (Packed53.rangeSplit 884
        (Packed53.rangeSplit 882
          (Packed53.rangeSplit 881
            (Packed53.rangeOne case3MRow_880_bind)
            (Packed53.rangeOne case3MRow_881_bind))
          (Packed53.rangeSplit 883
            (Packed53.rangeOne case3MRow_882_bind)
            (Packed53.rangeOne case3MRow_883_bind)))
        (Packed53.rangeSplit 886
          (Packed53.rangeSplit 885
            (Packed53.rangeOne case3MRow_884_bind)
            (Packed53.rangeOne case3MRow_885_bind))
          (Packed53.rangeSplit 887
            (Packed53.rangeOne case3MRow_886_bind)
            (Packed53.rangeOne case3MRow_887_bind)))))
    (Packed53.rangeSplit 896
      (Packed53.rangeSplit 892
        (Packed53.rangeSplit 890
          (Packed53.rangeSplit 889
            (Packed53.rangeOne case3MRow_888_bind)
            (Packed53.rangeOne case3MRow_889_bind))
          (Packed53.rangeSplit 891
            (Packed53.rangeOne case3MRow_890_bind)
            (Packed53.rangeOne case3MRow_891_bind)))
        (Packed53.rangeSplit 894
          (Packed53.rangeSplit 893
            (Packed53.rangeOne case3MRow_892_bind)
            (Packed53.rangeOne case3MRow_893_bind))
          (Packed53.rangeSplit 895
            (Packed53.rangeOne case3MRow_894_bind)
            (Packed53.rangeOne case3MRow_895_bind))))
      (Packed53.rangeSplit 900
        (Packed53.rangeSplit 898
          (Packed53.rangeSplit 897
            (Packed53.rangeOne case3MRow_896_bind)
            (Packed53.rangeOne case3MRow_897_bind))
          (Packed53.rangeSplit 899
            (Packed53.rangeOne case3MRow_898_bind)
            (Packed53.rangeOne case3MRow_899_bind)))
        (Packed53.rangeSplit 902
          (Packed53.rangeSplit 901
            (Packed53.rangeOne case3MRow_900_bind)
            (Packed53.rangeOne case3MRow_901_bind))
          (Packed53.rangeSplit 903
            (Packed53.rangeOne case3MRow_902_bind)
            (Packed53.rangeOne case3MRow_903_bind))))))

theorem case3Row_ok_c26 (i : ℕ) (h1 : 873 ≤ i) (h2 : i < 904) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_26.getD (i - 873) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 888
    (Packed53.rangeSplit 880
      (Packed53.rangeSplit 876
        (Packed53.rangeSplit 874
          (Packed53.rangeOne case3Row_873_ok)
          (Packed53.rangeSplit 875
            (Packed53.rangeOne case3Row_874_ok)
            (Packed53.rangeOne case3Row_875_ok)))
        (Packed53.rangeSplit 878
          (Packed53.rangeSplit 877
            (Packed53.rangeOne case3Row_876_ok)
            (Packed53.rangeOne case3Row_877_ok))
          (Packed53.rangeSplit 879
            (Packed53.rangeOne case3Row_878_ok)
            (Packed53.rangeOne case3Row_879_ok))))
      (Packed53.rangeSplit 884
        (Packed53.rangeSplit 882
          (Packed53.rangeSplit 881
            (Packed53.rangeOne case3Row_880_ok)
            (Packed53.rangeOne case3Row_881_ok))
          (Packed53.rangeSplit 883
            (Packed53.rangeOne case3Row_882_ok)
            (Packed53.rangeOne case3Row_883_ok)))
        (Packed53.rangeSplit 886
          (Packed53.rangeSplit 885
            (Packed53.rangeOne case3Row_884_ok)
            (Packed53.rangeOne case3Row_885_ok))
          (Packed53.rangeSplit 887
            (Packed53.rangeOne case3Row_886_ok)
            (Packed53.rangeOne case3Row_887_ok)))))
    (Packed53.rangeSplit 896
      (Packed53.rangeSplit 892
        (Packed53.rangeSplit 890
          (Packed53.rangeSplit 889
            (Packed53.rangeOne case3Row_888_ok)
            (Packed53.rangeOne case3Row_889_ok))
          (Packed53.rangeSplit 891
            (Packed53.rangeOne case3Row_890_ok)
            (Packed53.rangeOne case3Row_891_ok)))
        (Packed53.rangeSplit 894
          (Packed53.rangeSplit 893
            (Packed53.rangeOne case3Row_892_ok)
            (Packed53.rangeOne case3Row_893_ok))
          (Packed53.rangeSplit 895
            (Packed53.rangeOne case3Row_894_ok)
            (Packed53.rangeOne case3Row_895_ok))))
      (Packed53.rangeSplit 900
        (Packed53.rangeSplit 898
          (Packed53.rangeSplit 897
            (Packed53.rangeOne case3Row_896_ok)
            (Packed53.rangeOne case3Row_897_ok))
          (Packed53.rangeSplit 899
            (Packed53.rangeOne case3Row_898_ok)
            (Packed53.rangeOne case3Row_899_ok)))
        (Packed53.rangeSplit 902
          (Packed53.rangeSplit 901
            (Packed53.rangeOne case3Row_900_ok)
            (Packed53.rangeOne case3Row_901_ok))
          (Packed53.rangeSplit 903
            (Packed53.rangeOne case3Row_902_ok)
            (Packed53.rangeOne case3Row_903_ok))))))

end Conjectures.Erdos.P931
