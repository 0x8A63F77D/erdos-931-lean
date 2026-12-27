module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_776 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 776 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_776_bind : case9MRow_776 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 776 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_776_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 776 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_776_ok : checkLimbsB 32 4294967296 1009 1919 776 0 (spComb 0 case9MRow_776 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_777 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 777 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_777_bind : case9MRow_777 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 777 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_777_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 777 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_777_ok : checkLimbsB 32 4294967296 1009 1919 777 0 (spComb 0 case9MRow_777 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_778 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 778 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_778_bind : case9MRow_778 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 778 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_778_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 778 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_778_ok : checkLimbsB 32 4294967296 1009 1919 778 0 (spComb 0 case9MRow_778 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_779 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 779 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_779_bind : case9MRow_779 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 779 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_779_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 779 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_779_ok : checkLimbsB 32 4294967296 1009 1919 779 0 (spComb 0 case9MRow_779 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_780 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 780 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_780_bind : case9MRow_780 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 780 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_780_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 780 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_780_ok : checkLimbsB 32 4294967296 1009 1919 780 0 (spComb 0 case9MRow_780 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_781 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 781 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_781_bind : case9MRow_781 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 781 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_781_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 781 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_781_ok : checkLimbsB 32 4294967296 1009 1919 781 0 (spComb 0 case9MRow_781 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_782 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 782 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_782_bind : case9MRow_782 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 782 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_782_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 782 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_782_ok : checkLimbsB 32 4294967296 1009 1919 782 0 (spComb 0 case9MRow_782 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_783 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 783 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_783_bind : case9MRow_783 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 783 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_783_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 783 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_783_ok : checkLimbsB 32 4294967296 1009 1919 783 0 (spComb 0 case9MRow_783 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_784 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 784 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_784_bind : case9MRow_784 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 784 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_784_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 784 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_784_ok : checkLimbsB 32 4294967296 1009 1919 784 0 (spComb 0 case9MRow_784 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_785 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 785 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_785_bind : case9MRow_785 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 785 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_785_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 785 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_785_ok : checkLimbsB 32 4294967296 1009 1919 785 0 (spComb 0 case9MRow_785 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_786 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 786 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_786_bind : case9MRow_786 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 786 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_786_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 786 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_786_ok : checkLimbsB 32 4294967296 1009 1919 786 0 (spComb 0 case9MRow_786 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_787 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 787 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_787_bind : case9MRow_787 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 787 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_787_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 787 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_787_ok : checkLimbsB 32 4294967296 1009 1919 787 0 (spComb 0 case9MRow_787 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_788 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 788 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_788_bind : case9MRow_788 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 788 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_788_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 788 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_788_ok : checkLimbsB 32 4294967296 1009 1919 788 0 (spComb 0 case9MRow_788 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_789 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 789 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_789_bind : case9MRow_789 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 789 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_789_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 789 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_789_ok : checkLimbsB 32 4294967296 1009 1919 789 0 (spComb 0 case9MRow_789 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_790 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 790 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_790_bind : case9MRow_790 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 790 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_790_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 790 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_790_ok : checkLimbsB 32 4294967296 1009 1919 790 0 (spComb 0 case9MRow_790 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_791 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 791 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_791_bind : case9MRow_791 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 791 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_791_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 791 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_791_ok : checkLimbsB 32 4294967296 1009 1919 791 0 (spComb 0 case9MRow_791 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_792 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 792 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_792_bind : case9MRow_792 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 792 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_792_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 792 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_792_ok : checkLimbsB 32 4294967296 1009 1919 792 0 (spComb 0 case9MRow_792 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_793 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 793 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_793_bind : case9MRow_793 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 793 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_793_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 793 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_793_ok : checkLimbsB 32 4294967296 1009 1919 793 0 (spComb 0 case9MRow_793 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_794 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 794 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_794_bind : case9MRow_794 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 794 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_794_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 794 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_794_ok : checkLimbsB 32 4294967296 1009 1919 794 0 (spComb 0 case9MRow_794 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_795 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 795 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_795_bind : case9MRow_795 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 795 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_795_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 795 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_795_ok : checkLimbsB 32 4294967296 1009 1919 795 0 (spComb 0 case9MRow_795 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_796 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 796 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_796_bind : case9MRow_796 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 796 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_796_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 796 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_796_ok : checkLimbsB 32 4294967296 1009 1919 796 0 (spComb 0 case9MRow_796 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
