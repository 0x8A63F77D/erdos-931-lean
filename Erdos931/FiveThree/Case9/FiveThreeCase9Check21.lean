module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_797 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 797 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_797_bind : case9MRow_797 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 797 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_797_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 797 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_797_ok : checkLimbsB 32 4294967296 1009 1919 797 0 (spComb 0 case9MRow_797 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_798 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 798 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_798_bind : case9MRow_798 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 798 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_798_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 798 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_798_ok : checkLimbsB 32 4294967296 1009 1919 798 0 (spComb 0 case9MRow_798 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_799 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 799 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_799_bind : case9MRow_799 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 799 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_799_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 799 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_799_ok : checkLimbsB 32 4294967296 1009 1919 799 0 (spComb 0 case9MRow_799 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_800 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 800 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_800_bind : case9MRow_800 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 800 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_800_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 800 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_800_ok : checkLimbsB 32 4294967296 1009 1919 800 0 (spComb 0 case9MRow_800 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_801 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 801 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_801_bind : case9MRow_801 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 801 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_801_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 801 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_801_ok : checkLimbsB 32 4294967296 1009 1919 801 0 (spComb 0 case9MRow_801 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_802 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 802 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_802_bind : case9MRow_802 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 802 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_802_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 802 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_802_ok : checkLimbsB 32 4294967296 1009 1919 802 0 (spComb 0 case9MRow_802 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_803 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 803 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_803_bind : case9MRow_803 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 803 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_803_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 803 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_803_ok : checkLimbsB 32 4294967296 1009 1919 803 0 (spComb 0 case9MRow_803 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_804 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 804 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_804_bind : case9MRow_804 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 804 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_804_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 804 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_804_ok : checkLimbsB 32 4294967296 1009 1919 804 0 (spComb 0 case9MRow_804 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_805 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 805 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_805_bind : case9MRow_805 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 805 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_805_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 805 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_805_ok : checkLimbsB 32 4294967296 1009 1919 805 0 (spComb 0 case9MRow_805 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_806 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 806 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_806_bind : case9MRow_806 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 806 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_806_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 806 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_806_ok : checkLimbsB 32 4294967296 1009 1919 806 0 (spComb 0 case9MRow_806 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_807 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 807 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_807_bind : case9MRow_807 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 807 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_807_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 807 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_807_ok : checkLimbsB 32 4294967296 1009 1919 807 0 (spComb 0 case9MRow_807 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_808 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 808 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_808_bind : case9MRow_808 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 808 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_808_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 808 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_808_ok : checkLimbsB 32 4294967296 1009 1919 808 0 (spComb 0 case9MRow_808 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_809 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 809 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_809_bind : case9MRow_809 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 809 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_809_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 809 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_809_ok : checkLimbsB 32 4294967296 1009 1919 809 0 (spComb 0 case9MRow_809 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_810 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 810 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_810_bind : case9MRow_810 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 810 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_810_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 810 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_810_ok : checkLimbsB 32 4294967296 1009 1919 810 0 (spComb 0 case9MRow_810 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_811 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 811 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_811_bind : case9MRow_811 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 811 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_811_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 811 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_811_ok : checkLimbsB 32 4294967296 1009 1919 811 0 (spComb 0 case9MRow_811 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_812 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 812 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_812_bind : case9MRow_812 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 812 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_812_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 812 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_812_ok : checkLimbsB 32 4294967296 1009 1919 812 0 (spComb 0 case9MRow_812 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_813 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 813 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_813_bind : case9MRow_813 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 813 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_813_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 813 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_813_ok : checkLimbsB 32 4294967296 1009 1919 813 0 (spComb 0 case9MRow_813 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_814 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 814 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_814_bind : case9MRow_814 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 814 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_814_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 814 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_814_ok : checkLimbsB 32 4294967296 1009 1919 814 0 (spComb 0 case9MRow_814 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
