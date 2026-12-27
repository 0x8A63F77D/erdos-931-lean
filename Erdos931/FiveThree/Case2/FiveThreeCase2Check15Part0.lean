module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case2.FiveThreeCase2NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case2MRow_880 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 880 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_880_bind : case2MRow_880 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 880 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_880_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 880 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_880_ok : checkLimbsB 32 4294967296 1009 1050 880 0 (spComb 0 case2MRow_880 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_881 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 881 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_881_bind : case2MRow_881 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 881 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_881_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 881 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_881_ok : checkLimbsB 32 4294967296 1009 1050 881 0 (spComb 0 case2MRow_881 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_882 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 882 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_882_bind : case2MRow_882 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 882 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_882_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 882 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_882_ok : checkLimbsB 32 4294967296 1009 1050 882 0 (spComb 0 case2MRow_882 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_883 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 883 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_883_bind : case2MRow_883 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 883 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_883_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 883 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_883_ok : checkLimbsB 32 4294967296 1009 1050 883 0 (spComb 0 case2MRow_883 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_884 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 884 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_884_bind : case2MRow_884 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 884 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_884_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 884 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_884_ok : checkLimbsB 32 4294967296 1009 1050 884 0 (spComb 0 case2MRow_884 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_885 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 885 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_885_bind : case2MRow_885 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 885 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_885_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 885 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_885_ok : checkLimbsB 32 4294967296 1009 1050 885 0 (spComb 0 case2MRow_885 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_886 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 886 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_886_bind : case2MRow_886 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 886 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_886_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 886 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_886_ok : checkLimbsB 32 4294967296 1009 1050 886 0 (spComb 0 case2MRow_886 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_887 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 887 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_887_bind : case2MRow_887 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 887 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_887_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 887 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_887_ok : checkLimbsB 32 4294967296 1009 1050 887 0 (spComb 0 case2MRow_887 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_888 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 888 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_888_bind : case2MRow_888 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 888 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_888_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 888 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_888_ok : checkLimbsB 32 4294967296 1009 1050 888 0 (spComb 0 case2MRow_888 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_889 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 889 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_889_bind : case2MRow_889 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 889 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_889_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 889 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_889_ok : checkLimbsB 32 4294967296 1009 1050 889 0 (spComb 0 case2MRow_889 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_890 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 890 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_890_bind : case2MRow_890 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 890 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_890_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 890 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_890_ok : checkLimbsB 32 4294967296 1009 1050 890 0 (spComb 0 case2MRow_890 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_891 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 891 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_891_bind : case2MRow_891 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 891 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_891_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 891 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_891_ok : checkLimbsB 32 4294967296 1009 1050 891 0 (spComb 0 case2MRow_891 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_892 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 892 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_892_bind : case2MRow_892 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 892 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_892_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 892 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_892_ok : checkLimbsB 32 4294967296 1009 1050 892 0 (spComb 0 case2MRow_892 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_893 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 893 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_893_bind : case2MRow_893 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 893 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_893_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 893 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_893_ok : checkLimbsB 32 4294967296 1009 1050 893 0 (spComb 0 case2MRow_893 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_894 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 894 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_894_bind : case2MRow_894 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 894 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_894_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 894 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_894_ok : checkLimbsB 32 4294967296 1009 1050 894 0 (spComb 0 case2MRow_894 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_895 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 895 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_895_bind : case2MRow_895 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 895 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_895_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 895 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_895_ok : checkLimbsB 32 4294967296 1009 1050 895 0 (spComb 0 case2MRow_895 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_896 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 896 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_896_bind : case2MRow_896 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 896 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_896_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 896 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_896_ok : checkLimbsB 32 4294967296 1009 1050 896 0 (spComb 0 case2MRow_896 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_897 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 897 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_897_bind : case2MRow_897 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 897 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_897_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 897 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_897_ok : checkLimbsB 32 4294967296 1009 1050 897 0 (spComb 0 case2MRow_897 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_898 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 898 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_898_bind : case2MRow_898 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 898 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_898_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 898 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_898_ok : checkLimbsB 32 4294967296 1009 1050 898 0 (spComb 0 case2MRow_898 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_899 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 899 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_899_bind : case2MRow_899 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 899 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_899_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 899 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_899_ok : checkLimbsB 32 4294967296 1009 1050 899 0 (spComb 0 case2MRow_899 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_900 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 900 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_900_bind : case2MRow_900 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 900 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_900_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 900 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_900_ok : checkLimbsB 32 4294967296 1009 1050 900 0 (spComb 0 case2MRow_900 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_901 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 901 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_901_bind : case2MRow_901 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 901 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_901_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 901 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_901_ok : checkLimbsB 32 4294967296 1009 1050 901 0 (spComb 0 case2MRow_901 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_902 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 902 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_902_bind : case2MRow_902 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 902 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_902_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 902 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_902_ok : checkLimbsB 32 4294967296 1009 1050 902 0 (spComb 0 case2MRow_902 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_903 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 903 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_903_bind : case2MRow_903 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 903 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_903_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 903 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_903_ok : checkLimbsB 32 4294967296 1009 1050 903 0 (spComb 0 case2MRow_903 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_904 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 904 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_904_bind : case2MRow_904 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 904 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_904_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 904 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_904_ok : checkLimbsB 32 4294967296 1009 1050 904 0 (spComb 0 case2MRow_904 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_905 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 905 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_905_bind : case2MRow_905 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 905 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_905_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 905 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_905_ok : checkLimbsB 32 4294967296 1009 1050 905 0 (spComb 0 case2MRow_905 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_906 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 906 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_906_bind : case2MRow_906 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 906 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_906_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 906 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_906_ok : checkLimbsB 32 4294967296 1009 1050 906 0 (spComb 0 case2MRow_906 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_907 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 907 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_907_bind : case2MRow_907 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 907 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_907_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 907 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_907_ok : checkLimbsB 32 4294967296 1009 1050 907 0 (spComb 0 case2MRow_907 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_908 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 908 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_908_bind : case2MRow_908 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 908 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_908_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 908 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_908_ok : checkLimbsB 32 4294967296 1009 1050 908 0 (spComb 0 case2MRow_908 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_909 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 909 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_909_bind : case2MRow_909 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 909 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_909_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 909 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_909_ok : checkLimbsB 32 4294967296 1009 1050 909 0 (spComb 0 case2MRow_909 case2NPacked) = true := case2Product (by decide +kernel)

end Conjectures.Erdos.P931
