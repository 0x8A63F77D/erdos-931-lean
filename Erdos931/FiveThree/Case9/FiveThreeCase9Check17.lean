module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_667 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 667 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_667_bind : case9MRow_667 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 667 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_667_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 667 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_667_ok : checkLimbsB 32 4294967296 1009 1919 667 0 (spComb 0 case9MRow_667 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_668 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 668 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_668_bind : case9MRow_668 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 668 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_668_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 668 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_668_ok : checkLimbsB 32 4294967296 1009 1919 668 0 (spComb 0 case9MRow_668 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_669 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 669 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_669_bind : case9MRow_669 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 669 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_669_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 669 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_669_ok : checkLimbsB 32 4294967296 1009 1919 669 0 (spComb 0 case9MRow_669 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_670 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 670 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_670_bind : case9MRow_670 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 670 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_670_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 670 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_670_ok : checkLimbsB 32 4294967296 1009 1919 670 0 (spComb 0 case9MRow_670 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_671 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 671 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_671_bind : case9MRow_671 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 671 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_671_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 671 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_671_ok : checkLimbsB 32 4294967296 1009 1919 671 0 (spComb 0 case9MRow_671 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_672 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 672 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_672_bind : case9MRow_672 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 672 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_672_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 672 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_672_ok : checkLimbsB 32 4294967296 1009 1919 672 0 (spComb 0 case9MRow_672 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_673 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 673 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_673_bind : case9MRow_673 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 673 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_673_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 673 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_673_ok : checkLimbsB 32 4294967296 1009 1919 673 0 (spComb 0 case9MRow_673 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_674 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 674 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_674_bind : case9MRow_674 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 674 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_674_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 674 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_674_ok : checkLimbsB 32 4294967296 1009 1919 674 0 (spComb 0 case9MRow_674 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_675 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 675 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_675_bind : case9MRow_675 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 675 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_675_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 675 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_675_ok : checkLimbsB 32 4294967296 1009 1919 675 0 (spComb 0 case9MRow_675 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_676 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 676 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_676_bind : case9MRow_676 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 676 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_676_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 676 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_676_ok : checkLimbsB 32 4294967296 1009 1919 676 0 (spComb 0 case9MRow_676 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_677 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 677 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_677_bind : case9MRow_677 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 677 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_677_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 677 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_677_ok : checkLimbsB 32 4294967296 1009 1919 677 0 (spComb 0 case9MRow_677 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_678 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 678 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_678_bind : case9MRow_678 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 678 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_678_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 678 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_678_ok : checkLimbsB 32 4294967296 1009 1919 678 0 (spComb 0 case9MRow_678 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_679 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 679 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_679_bind : case9MRow_679 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 679 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_679_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 679 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_679_ok : checkLimbsB 32 4294967296 1009 1919 679 0 (spComb 0 case9MRow_679 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_680 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 680 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_680_bind : case9MRow_680 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 680 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_680_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 680 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_680_ok : checkLimbsB 32 4294967296 1009 1919 680 0 (spComb 0 case9MRow_680 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_681 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 681 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_681_bind : case9MRow_681 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 681 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_681_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 681 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_681_ok : checkLimbsB 32 4294967296 1009 1919 681 0 (spComb 0 case9MRow_681 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_682 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 682 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_682_bind : case9MRow_682 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 682 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_682_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 682 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_682_ok : checkLimbsB 32 4294967296 1009 1919 682 0 (spComb 0 case9MRow_682 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_683 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 683 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_683_bind : case9MRow_683 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 683 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_683_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 683 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_683_ok : checkLimbsB 32 4294967296 1009 1919 683 0 (spComb 0 case9MRow_683 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_684 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 684 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_684_bind : case9MRow_684 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 684 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_684_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 684 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_684_ok : checkLimbsB 32 4294967296 1009 1919 684 0 (spComb 0 case9MRow_684 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_685 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 685 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_685_bind : case9MRow_685 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 685 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_685_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 685 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_685_ok : checkLimbsB 32 4294967296 1009 1919 685 0 (spComb 0 case9MRow_685 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
