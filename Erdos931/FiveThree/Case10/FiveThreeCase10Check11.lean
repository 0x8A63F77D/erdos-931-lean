module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case10.FiveThreeCase10NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case10MRow_660 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 660 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_660_bind : case10MRow_660 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 660 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_660_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 660 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_660_ok : checkLimbsB 32 4294967296 1009 1017 660 0 (spComb 0 case10MRow_660 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_661 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 661 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_661_bind : case10MRow_661 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 661 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_661_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 661 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_661_ok : checkLimbsB 32 4294967296 1009 1017 661 0 (spComb 0 case10MRow_661 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_662 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_662_bind : case10MRow_662 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_662_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 662 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_662_ok : checkLimbsB 32 4294967296 1009 1017 662 0 (spComb 0 case10MRow_662 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_663 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_663_bind : case10MRow_663 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_663_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 663 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_663_ok : checkLimbsB 32 4294967296 1009 1017 663 0 (spComb 0 case10MRow_663 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_664 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 664 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_664_bind : case10MRow_664 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 664 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_664_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 664 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_664_ok : checkLimbsB 32 4294967296 1009 1017 664 0 (spComb 0 case10MRow_664 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_665 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 665 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_665_bind : case10MRow_665 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 665 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_665_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 665 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_665_ok : checkLimbsB 32 4294967296 1009 1017 665 0 (spComb 0 case10MRow_665 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_666 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 666 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_666_bind : case10MRow_666 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 666 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_666_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 666 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_666_ok : checkLimbsB 32 4294967296 1009 1017 666 0 (spComb 0 case10MRow_666 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_667 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 667 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_667_bind : case10MRow_667 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 667 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_667_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 667 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_667_ok : checkLimbsB 32 4294967296 1009 1017 667 0 (spComb 0 case10MRow_667 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_668 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 668 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_668_bind : case10MRow_668 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 668 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_668_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 668 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_668_ok : checkLimbsB 32 4294967296 1009 1017 668 0 (spComb 0 case10MRow_668 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_669 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 669 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_669_bind : case10MRow_669 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 669 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_669_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 669 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_669_ok : checkLimbsB 32 4294967296 1009 1017 669 0 (spComb 0 case10MRow_669 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_670 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 670 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_670_bind : case10MRow_670 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 670 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_670_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 670 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_670_ok : checkLimbsB 32 4294967296 1009 1017 670 0 (spComb 0 case10MRow_670 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_671 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 671 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_671_bind : case10MRow_671 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 671 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_671_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 671 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_671_ok : checkLimbsB 32 4294967296 1009 1017 671 0 (spComb 0 case10MRow_671 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_672 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 672 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_672_bind : case10MRow_672 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 672 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_672_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 672 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_672_ok : checkLimbsB 32 4294967296 1009 1017 672 0 (spComb 0 case10MRow_672 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_673 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 673 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_673_bind : case10MRow_673 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 673 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_673_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 673 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_673_ok : checkLimbsB 32 4294967296 1009 1017 673 0 (spComb 0 case10MRow_673 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_674 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 674 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_674_bind : case10MRow_674 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 674 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_674_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 674 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_674_ok : checkLimbsB 32 4294967296 1009 1017 674 0 (spComb 0 case10MRow_674 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_675 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 675 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_675_bind : case10MRow_675 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 675 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_675_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 675 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_675_ok : checkLimbsB 32 4294967296 1009 1017 675 0 (spComb 0 case10MRow_675 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_676 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 676 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_676_bind : case10MRow_676 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 676 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_676_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 676 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_676_ok : checkLimbsB 32 4294967296 1009 1017 676 0 (spComb 0 case10MRow_676 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_677 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 677 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_677_bind : case10MRow_677 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 677 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_677_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 677 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_677_ok : checkLimbsB 32 4294967296 1009 1017 677 0 (spComb 0 case10MRow_677 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_678 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 678 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_678_bind : case10MRow_678 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 678 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_678_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 678 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_678_ok : checkLimbsB 32 4294967296 1009 1017 678 0 (spComb 0 case10MRow_678 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_679 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 679 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_679_bind : case10MRow_679 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 679 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_679_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 679 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_679_ok : checkLimbsB 32 4294967296 1009 1017 679 0 (spComb 0 case10MRow_679 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_680 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 680 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_680_bind : case10MRow_680 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 680 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_680_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 680 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_680_ok : checkLimbsB 32 4294967296 1009 1017 680 0 (spComb 0 case10MRow_680 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_681 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 681 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_681_bind : case10MRow_681 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 681 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_681_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 681 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_681_ok : checkLimbsB 32 4294967296 1009 1017 681 0 (spComb 0 case10MRow_681 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_682 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 682 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_682_bind : case10MRow_682 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 682 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_682_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 682 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_682_ok : checkLimbsB 32 4294967296 1009 1017 682 0 (spComb 0 case10MRow_682 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_683 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 683 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_683_bind : case10MRow_683 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 683 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_683_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 683 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_683_ok : checkLimbsB 32 4294967296 1009 1017 683 0 (spComb 0 case10MRow_683 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_684 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 684 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_684_bind : case10MRow_684 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 684 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_684_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 684 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_684_ok : checkLimbsB 32 4294967296 1009 1017 684 0 (spComb 0 case10MRow_684 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_685 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 685 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_685_bind : case10MRow_685 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 685 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_685_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 685 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_685_ok : checkLimbsB 32 4294967296 1009 1017 685 0 (spComb 0 case10MRow_685 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_686 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 686 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_686_bind : case10MRow_686 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 686 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_686_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 686 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_686_ok : checkLimbsB 32 4294967296 1009 1017 686 0 (spComb 0 case10MRow_686 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_687 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 687 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_687_bind : case10MRow_687 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 687 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_687_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 687 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_687_ok : checkLimbsB 32 4294967296 1009 1017 687 0 (spComb 0 case10MRow_687 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_688 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 688 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_688_bind : case10MRow_688 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 688 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_688_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 688 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_688_ok : checkLimbsB 32 4294967296 1009 1017 688 0 (spComb 0 case10MRow_688 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_689 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 689 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_689_bind : case10MRow_689 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 689 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_689_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 689 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_689_ok : checkLimbsB 32 4294967296 1009 1017 689 0 (spComb 0 case10MRow_689 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_690 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 690 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_690_bind : case10MRow_690 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 690 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_690_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 690 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_690_ok : checkLimbsB 32 4294967296 1009 1017 690 0 (spComb 0 case10MRow_690 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_691 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 691 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_691_bind : case10MRow_691 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 691 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_691_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 691 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_691_ok : checkLimbsB 32 4294967296 1009 1017 691 0 (spComb 0 case10MRow_691 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_692 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 692 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_692_bind : case10MRow_692 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 692 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_692_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 692 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_692_ok : checkLimbsB 32 4294967296 1009 1017 692 0 (spComb 0 case10MRow_692 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_693 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 693 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_693_bind : case10MRow_693 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 693 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_693_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 693 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_693_ok : checkLimbsB 32 4294967296 1009 1017 693 0 (spComb 0 case10MRow_693 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_694 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 694 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_694_bind : case10MRow_694 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 694 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_694_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 694 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_694_ok : checkLimbsB 32 4294967296 1009 1017 694 0 (spComb 0 case10MRow_694 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_695 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 695 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_695_bind : case10MRow_695 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 695 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_695_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 695 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_695_ok : checkLimbsB 32 4294967296 1009 1017 695 0 (spComb 0 case10MRow_695 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_696 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 696 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_696_bind : case10MRow_696 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 696 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_696_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 696 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_696_ok : checkLimbsB 32 4294967296 1009 1017 696 0 (spComb 0 case10MRow_696 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_697 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 697 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_697_bind : case10MRow_697 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 697 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_697_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 697 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_697_ok : checkLimbsB 32 4294967296 1009 1017 697 0 (spComb 0 case10MRow_697 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_698 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 698 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_698_bind : case10MRow_698 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 698 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_698_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 698 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_698_ok : checkLimbsB 32 4294967296 1009 1017 698 0 (spComb 0 case10MRow_698 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_699 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 699 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_699_bind : case10MRow_699 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 699 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_699_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 699 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_699_ok : checkLimbsB 32 4294967296 1009 1017 699 0 (spComb 0 case10MRow_699 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_700 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 700 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_700_bind : case10MRow_700 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 700 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_700_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 700 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_700_ok : checkLimbsB 32 4294967296 1009 1017 700 0 (spComb 0 case10MRow_700 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_701 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 701 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_701_bind : case10MRow_701 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 701 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_701_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 701 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_701_ok : checkLimbsB 32 4294967296 1009 1017 701 0 (spComb 0 case10MRow_701 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_702 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 702 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_702_bind : case10MRow_702 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 702 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_702_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 702 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_702_ok : checkLimbsB 32 4294967296 1009 1017 702 0 (spComb 0 case10MRow_702 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_703 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 703 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_703_bind : case10MRow_703 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 703 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_703_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 703 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_703_ok : checkLimbsB 32 4294967296 1009 1017 703 0 (spComb 0 case10MRow_703 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_704 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 704 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_704_bind : case10MRow_704 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 704 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_704_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 704 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_704_ok : checkLimbsB 32 4294967296 1009 1017 704 0 (spComb 0 case10MRow_704 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_705 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 705 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_705_bind : case10MRow_705 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 705 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_705_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 705 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_705_ok : checkLimbsB 32 4294967296 1009 1017 705 0 (spComb 0 case10MRow_705 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_706 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 706 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_706_bind : case10MRow_706 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 706 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_706_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 706 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_706_ok : checkLimbsB 32 4294967296 1009 1017 706 0 (spComb 0 case10MRow_706 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_707 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 707 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_707_bind : case10MRow_707 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 707 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_707_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 707 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_707_ok : checkLimbsB 32 4294967296 1009 1017 707 0 (spComb 0 case10MRow_707 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_708 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 708 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_708_bind : case10MRow_708 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 708 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_708_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 708 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_708_ok : checkLimbsB 32 4294967296 1009 1017 708 0 (spComb 0 case10MRow_708 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_709 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 709 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_709_bind : case10MRow_709 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 709 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_709_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 709 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_709_ok : checkLimbsB 32 4294967296 1009 1017 709 0 (spComb 0 case10MRow_709 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_710 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 710 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_710_bind : case10MRow_710 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 710 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_710_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 710 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_710_ok : checkLimbsB 32 4294967296 1009 1017 710 0 (spComb 0 case10MRow_710 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_711 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 711 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_711_bind : case10MRow_711 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 711 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_711_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 711 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_711_ok : checkLimbsB 32 4294967296 1009 1017 711 0 (spComb 0 case10MRow_711 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_712 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 712 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_712_bind : case10MRow_712 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 712 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_712_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 712 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_712_ok : checkLimbsB 32 4294967296 1009 1017 712 0 (spComb 0 case10MRow_712 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_713 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 713 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_713_bind : case10MRow_713 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 713 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_713_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 713 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_713_ok : checkLimbsB 32 4294967296 1009 1017 713 0 (spComb 0 case10MRow_713 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_714 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 714 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_714_bind : case10MRow_714 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 714 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_714_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 714 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_714_ok : checkLimbsB 32 4294967296 1009 1017 714 0 (spComb 0 case10MRow_714 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_715 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 715 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_715_bind : case10MRow_715 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 715 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_715_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 715 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_715_ok : checkLimbsB 32 4294967296 1009 1017 715 0 (spComb 0 case10MRow_715 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_716 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 716 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_716_bind : case10MRow_716 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 716 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_716_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 716 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_716_ok : checkLimbsB 32 4294967296 1009 1017 716 0 (spComb 0 case10MRow_716 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_717 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 717 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_717_bind : case10MRow_717 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 717 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_717_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 717 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_717_ok : checkLimbsB 32 4294967296 1009 1017 717 0 (spComb 0 case10MRow_717 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_718 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 718 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_718_bind : case10MRow_718 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 718 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_718_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 718 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_718_ok : checkLimbsB 32 4294967296 1009 1017 718 0 (spComb 0 case10MRow_718 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_719 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 719 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_719_bind : case10MRow_719 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 719 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_719_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 719 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_719_ok : checkLimbsB 32 4294967296 1009 1017 719 0 (spComb 0 case10MRow_719 case10NPacked) = true := case10Product (by decide +kernel)

end Conjectures.Erdos.P931
