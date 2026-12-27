module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_669 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 669 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_669_bind : case4MRow_669 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 669 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_669_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 669 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_669_ok : checkLimbsB 32 4294967296 1009 1664 669 0 (spComb 0 case4MRow_669 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_670 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 670 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_670_bind : case4MRow_670 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 670 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_670_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 670 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_670_ok : checkLimbsB 32 4294967296 1009 1664 670 0 (spComb 0 case4MRow_670 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_671 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 671 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_671_bind : case4MRow_671 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 671 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_671_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 671 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_671_ok : checkLimbsB 32 4294967296 1009 1664 671 0 (spComb 0 case4MRow_671 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_672 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 672 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_672_bind : case4MRow_672 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 672 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_672_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 672 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_672_ok : checkLimbsB 32 4294967296 1009 1664 672 0 (spComb 0 case4MRow_672 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_673 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 673 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_673_bind : case4MRow_673 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 673 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_673_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 673 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_673_ok : checkLimbsB 32 4294967296 1009 1664 673 0 (spComb 0 case4MRow_673 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_674 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 674 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_674_bind : case4MRow_674 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 674 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_674_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 674 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_674_ok : checkLimbsB 32 4294967296 1009 1664 674 0 (spComb 0 case4MRow_674 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_675 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 675 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_675_bind : case4MRow_675 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 675 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_675_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 675 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_675_ok : checkLimbsB 32 4294967296 1009 1664 675 0 (spComb 0 case4MRow_675 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_676 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 676 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_676_bind : case4MRow_676 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 676 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_676_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 676 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_676_ok : checkLimbsB 32 4294967296 1009 1664 676 0 (spComb 0 case4MRow_676 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_677 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 677 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_677_bind : case4MRow_677 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 677 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_677_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 677 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_677_ok : checkLimbsB 32 4294967296 1009 1664 677 0 (spComb 0 case4MRow_677 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_678 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 678 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_678_bind : case4MRow_678 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 678 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_678_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 678 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_678_ok : checkLimbsB 32 4294967296 1009 1664 678 0 (spComb 0 case4MRow_678 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_679 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 679 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_679_bind : case4MRow_679 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 679 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_679_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 679 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_679_ok : checkLimbsB 32 4294967296 1009 1664 679 0 (spComb 0 case4MRow_679 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_680 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 680 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_680_bind : case4MRow_680 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 680 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_680_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 680 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_680_ok : checkLimbsB 32 4294967296 1009 1664 680 0 (spComb 0 case4MRow_680 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_681 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 681 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_681_bind : case4MRow_681 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 681 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_681_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 681 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_681_ok : checkLimbsB 32 4294967296 1009 1664 681 0 (spComb 0 case4MRow_681 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_682 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 682 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_682_bind : case4MRow_682 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 682 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_682_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 682 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_682_ok : checkLimbsB 32 4294967296 1009 1664 682 0 (spComb 0 case4MRow_682 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_683 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 683 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_683_bind : case4MRow_683 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 683 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_683_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 683 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_683_ok : checkLimbsB 32 4294967296 1009 1664 683 0 (spComb 0 case4MRow_683 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_684 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 684 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_684_bind : case4MRow_684 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 684 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_684_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 684 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_684_ok : checkLimbsB 32 4294967296 1009 1664 684 0 (spComb 0 case4MRow_684 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_685 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 685 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_685_bind : case4MRow_685 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 685 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_685_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 685 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_685_ok : checkLimbsB 32 4294967296 1009 1664 685 0 (spComb 0 case4MRow_685 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_686 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 686 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_686_bind : case4MRow_686 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 686 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_686_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 686 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_686_ok : checkLimbsB 32 4294967296 1009 1664 686 0 (spComb 0 case4MRow_686 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_687 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 687 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_687_bind : case4MRow_687 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 687 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_687_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 687 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_687_ok : checkLimbsB 32 4294967296 1009 1664 687 0 (spComb 0 case4MRow_687 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_688 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 688 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_688_bind : case4MRow_688 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 688 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_688_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 688 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_688_ok : checkLimbsB 32 4294967296 1009 1664 688 0 (spComb 0 case4MRow_688 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_689 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 689 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_689_bind : case4MRow_689 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 689 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_689_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 689 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_689_ok : checkLimbsB 32 4294967296 1009 1664 689 0 (spComb 0 case4MRow_689 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_690 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 690 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_690_bind : case4MRow_690 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 690 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_690_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 690 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_690_ok : checkLimbsB 32 4294967296 1009 1664 690 0 (spComb 0 case4MRow_690 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_691 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 691 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_691_bind : case4MRow_691 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 691 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_691_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 691 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_691_ok : checkLimbsB 32 4294967296 1009 1664 691 0 (spComb 0 case4MRow_691 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_692 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 692 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_692_bind : case4MRow_692 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 692 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_692_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 692 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_692_ok : checkLimbsB 32 4294967296 1009 1664 692 0 (spComb 0 case4MRow_692 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_693 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 693 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_693_bind : case4MRow_693 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 693 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_693_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 693 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_693_ok : checkLimbsB 32 4294967296 1009 1664 693 0 (spComb 0 case4MRow_693 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_694 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 694 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_694_bind : case4MRow_694 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 694 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_694_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 694 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_694_ok : checkLimbsB 32 4294967296 1009 1664 694 0 (spComb 0 case4MRow_694 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_695 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 695 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_695_bind : case4MRow_695 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 695 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_695_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 695 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_695_ok : checkLimbsB 32 4294967296 1009 1664 695 0 (spComb 0 case4MRow_695 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_696 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 696 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_696_bind : case4MRow_696 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 696 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_696_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 696 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_696_ok : checkLimbsB 32 4294967296 1009 1664 696 0 (spComb 0 case4MRow_696 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_697 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 697 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_697_bind : case4MRow_697 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 697 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_697_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 697 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_697_ok : checkLimbsB 32 4294967296 1009 1664 697 0 (spComb 0 case4MRow_697 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_698 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 698 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_698_bind : case4MRow_698 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 698 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_698_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 698 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_698_ok : checkLimbsB 32 4294967296 1009 1664 698 0 (spComb 0 case4MRow_698 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_699 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 699 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_699_bind : case4MRow_699 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 699 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_699_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 699 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_699_ok : checkLimbsB 32 4294967296 1009 1664 699 0 (spComb 0 case4MRow_699 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_700 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 700 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_700_bind : case4MRow_700 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 700 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_700_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 700 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_700_ok : checkLimbsB 32 4294967296 1009 1664 700 0 (spComb 0 case4MRow_700 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_701 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 701 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_701_bind : case4MRow_701 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 701 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_701_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 701 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_701_ok : checkLimbsB 32 4294967296 1009 1664 701 0 (spComb 0 case4MRow_701 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_702 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 702 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_702_bind : case4MRow_702 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 702 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_702_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 702 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_702_ok : checkLimbsB 32 4294967296 1009 1664 702 0 (spComb 0 case4MRow_702 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_703 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 703 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_703_bind : case4MRow_703 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 703 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_703_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 703 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_703_ok : checkLimbsB 32 4294967296 1009 1664 703 0 (spComb 0 case4MRow_703 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_704 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 704 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_704_bind : case4MRow_704 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 704 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_704_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 704 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_704_ok : checkLimbsB 32 4294967296 1009 1664 704 0 (spComb 0 case4MRow_704 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_705 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 705 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_705_bind : case4MRow_705 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 705 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_705_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 705 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_705_ok : checkLimbsB 32 4294967296 1009 1664 705 0 (spComb 0 case4MRow_705 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_706 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 706 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_706_bind : case4MRow_706 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 706 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_706_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 706 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_706_ok : checkLimbsB 32 4294967296 1009 1664 706 0 (spComb 0 case4MRow_706 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_707 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 707 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_707_bind : case4MRow_707 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 707 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_707_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 707 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_707_ok : checkLimbsB 32 4294967296 1009 1664 707 0 (spComb 0 case4MRow_707 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_708 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 708 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_708_bind : case4MRow_708 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 708 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_708_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 708 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_708_ok : checkLimbsB 32 4294967296 1009 1664 708 0 (spComb 0 case4MRow_708 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_709 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 709 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_709_bind : case4MRow_709 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 709 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_709_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 709 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_709_ok : checkLimbsB 32 4294967296 1009 1664 709 0 (spComb 0 case4MRow_709 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_710 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 710 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_710_bind : case4MRow_710 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 710 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_710_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 710 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_710_ok : checkLimbsB 32 4294967296 1009 1664 710 0 (spComb 0 case4MRow_710 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_17 : List (List ℕ) := [
  case4MRow_669, case4MRow_670, case4MRow_671, case4MRow_672, case4MRow_673, case4MRow_674, case4MRow_675, case4MRow_676,
  case4MRow_677, case4MRow_678, case4MRow_679, case4MRow_680, case4MRow_681, case4MRow_682, case4MRow_683, case4MRow_684,
  case4MRow_685, case4MRow_686, case4MRow_687, case4MRow_688, case4MRow_689, case4MRow_690, case4MRow_691, case4MRow_692,
  case4MRow_693, case4MRow_694, case4MRow_695, case4MRow_696, case4MRow_697, case4MRow_698, case4MRow_699, case4MRow_700,
  case4MRow_701, case4MRow_702, case4MRow_703, case4MRow_704, case4MRow_705, case4MRow_706, case4MRow_707, case4MRow_708,
  case4MRow_709, case4MRow_710
]
theorem case4MRows_17_len : case4MRows_17.length = 42 := by simp only [case4MRows_17, List.length_cons, List.length_nil]

theorem case4NBound_c17 (i : ℕ) (h1 : 669 ≤ i) (h2 : i < 711) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 690
    (Packed53.rangeSplit 679
      (Packed53.rangeSplit 674
        (Packed53.rangeSplit 671
          (Packed53.rangeSplit 670
            (Packed53.rangeOne case4NBound_669_ok)
            (Packed53.rangeOne case4NBound_670_ok))
          (Packed53.rangeSplit 672
            (Packed53.rangeOne case4NBound_671_ok)
            (Packed53.rangeSplit 673
              (Packed53.rangeOne case4NBound_672_ok)
              (Packed53.rangeOne case4NBound_673_ok))))
        (Packed53.rangeSplit 676
          (Packed53.rangeSplit 675
            (Packed53.rangeOne case4NBound_674_ok)
            (Packed53.rangeOne case4NBound_675_ok))
          (Packed53.rangeSplit 677
            (Packed53.rangeOne case4NBound_676_ok)
            (Packed53.rangeSplit 678
              (Packed53.rangeOne case4NBound_677_ok)
              (Packed53.rangeOne case4NBound_678_ok)))))
      (Packed53.rangeSplit 684
        (Packed53.rangeSplit 681
          (Packed53.rangeSplit 680
            (Packed53.rangeOne case4NBound_679_ok)
            (Packed53.rangeOne case4NBound_680_ok))
          (Packed53.rangeSplit 682
            (Packed53.rangeOne case4NBound_681_ok)
            (Packed53.rangeSplit 683
              (Packed53.rangeOne case4NBound_682_ok)
              (Packed53.rangeOne case4NBound_683_ok))))
        (Packed53.rangeSplit 687
          (Packed53.rangeSplit 685
            (Packed53.rangeOne case4NBound_684_ok)
            (Packed53.rangeSplit 686
              (Packed53.rangeOne case4NBound_685_ok)
              (Packed53.rangeOne case4NBound_686_ok)))
          (Packed53.rangeSplit 688
            (Packed53.rangeOne case4NBound_687_ok)
            (Packed53.rangeSplit 689
              (Packed53.rangeOne case4NBound_688_ok)
              (Packed53.rangeOne case4NBound_689_ok))))))
    (Packed53.rangeSplit 700
      (Packed53.rangeSplit 695
        (Packed53.rangeSplit 692
          (Packed53.rangeSplit 691
            (Packed53.rangeOne case4NBound_690_ok)
            (Packed53.rangeOne case4NBound_691_ok))
          (Packed53.rangeSplit 693
            (Packed53.rangeOne case4NBound_692_ok)
            (Packed53.rangeSplit 694
              (Packed53.rangeOne case4NBound_693_ok)
              (Packed53.rangeOne case4NBound_694_ok))))
        (Packed53.rangeSplit 697
          (Packed53.rangeSplit 696
            (Packed53.rangeOne case4NBound_695_ok)
            (Packed53.rangeOne case4NBound_696_ok))
          (Packed53.rangeSplit 698
            (Packed53.rangeOne case4NBound_697_ok)
            (Packed53.rangeSplit 699
              (Packed53.rangeOne case4NBound_698_ok)
              (Packed53.rangeOne case4NBound_699_ok)))))
      (Packed53.rangeSplit 705
        (Packed53.rangeSplit 702
          (Packed53.rangeSplit 701
            (Packed53.rangeOne case4NBound_700_ok)
            (Packed53.rangeOne case4NBound_701_ok))
          (Packed53.rangeSplit 703
            (Packed53.rangeOne case4NBound_702_ok)
            (Packed53.rangeSplit 704
              (Packed53.rangeOne case4NBound_703_ok)
              (Packed53.rangeOne case4NBound_704_ok))))
        (Packed53.rangeSplit 708
          (Packed53.rangeSplit 706
            (Packed53.rangeOne case4NBound_705_ok)
            (Packed53.rangeSplit 707
              (Packed53.rangeOne case4NBound_706_ok)
              (Packed53.rangeOne case4NBound_707_ok)))
          (Packed53.rangeSplit 709
            (Packed53.rangeOne case4NBound_708_ok)
            (Packed53.rangeSplit 710
              (Packed53.rangeOne case4NBound_709_ok)
              (Packed53.rangeOne case4NBound_710_ok)))))))

theorem case4MRow_bind_c17 (i : ℕ) (h1 : 669 ≤ i) (h2 : i < 711) :
    case4MRows_17.getD (i - 669) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 690
    (Packed53.rangeSplit 679
      (Packed53.rangeSplit 674
        (Packed53.rangeSplit 671
          (Packed53.rangeSplit 670
            (Packed53.rangeOne case4MRow_669_bind)
            (Packed53.rangeOne case4MRow_670_bind))
          (Packed53.rangeSplit 672
            (Packed53.rangeOne case4MRow_671_bind)
            (Packed53.rangeSplit 673
              (Packed53.rangeOne case4MRow_672_bind)
              (Packed53.rangeOne case4MRow_673_bind))))
        (Packed53.rangeSplit 676
          (Packed53.rangeSplit 675
            (Packed53.rangeOne case4MRow_674_bind)
            (Packed53.rangeOne case4MRow_675_bind))
          (Packed53.rangeSplit 677
            (Packed53.rangeOne case4MRow_676_bind)
            (Packed53.rangeSplit 678
              (Packed53.rangeOne case4MRow_677_bind)
              (Packed53.rangeOne case4MRow_678_bind)))))
      (Packed53.rangeSplit 684
        (Packed53.rangeSplit 681
          (Packed53.rangeSplit 680
            (Packed53.rangeOne case4MRow_679_bind)
            (Packed53.rangeOne case4MRow_680_bind))
          (Packed53.rangeSplit 682
            (Packed53.rangeOne case4MRow_681_bind)
            (Packed53.rangeSplit 683
              (Packed53.rangeOne case4MRow_682_bind)
              (Packed53.rangeOne case4MRow_683_bind))))
        (Packed53.rangeSplit 687
          (Packed53.rangeSplit 685
            (Packed53.rangeOne case4MRow_684_bind)
            (Packed53.rangeSplit 686
              (Packed53.rangeOne case4MRow_685_bind)
              (Packed53.rangeOne case4MRow_686_bind)))
          (Packed53.rangeSplit 688
            (Packed53.rangeOne case4MRow_687_bind)
            (Packed53.rangeSplit 689
              (Packed53.rangeOne case4MRow_688_bind)
              (Packed53.rangeOne case4MRow_689_bind))))))
    (Packed53.rangeSplit 700
      (Packed53.rangeSplit 695
        (Packed53.rangeSplit 692
          (Packed53.rangeSplit 691
            (Packed53.rangeOne case4MRow_690_bind)
            (Packed53.rangeOne case4MRow_691_bind))
          (Packed53.rangeSplit 693
            (Packed53.rangeOne case4MRow_692_bind)
            (Packed53.rangeSplit 694
              (Packed53.rangeOne case4MRow_693_bind)
              (Packed53.rangeOne case4MRow_694_bind))))
        (Packed53.rangeSplit 697
          (Packed53.rangeSplit 696
            (Packed53.rangeOne case4MRow_695_bind)
            (Packed53.rangeOne case4MRow_696_bind))
          (Packed53.rangeSplit 698
            (Packed53.rangeOne case4MRow_697_bind)
            (Packed53.rangeSplit 699
              (Packed53.rangeOne case4MRow_698_bind)
              (Packed53.rangeOne case4MRow_699_bind)))))
      (Packed53.rangeSplit 705
        (Packed53.rangeSplit 702
          (Packed53.rangeSplit 701
            (Packed53.rangeOne case4MRow_700_bind)
            (Packed53.rangeOne case4MRow_701_bind))
          (Packed53.rangeSplit 703
            (Packed53.rangeOne case4MRow_702_bind)
            (Packed53.rangeSplit 704
              (Packed53.rangeOne case4MRow_703_bind)
              (Packed53.rangeOne case4MRow_704_bind))))
        (Packed53.rangeSplit 708
          (Packed53.rangeSplit 706
            (Packed53.rangeOne case4MRow_705_bind)
            (Packed53.rangeSplit 707
              (Packed53.rangeOne case4MRow_706_bind)
              (Packed53.rangeOne case4MRow_707_bind)))
          (Packed53.rangeSplit 709
            (Packed53.rangeOne case4MRow_708_bind)
            (Packed53.rangeSplit 710
              (Packed53.rangeOne case4MRow_709_bind)
              (Packed53.rangeOne case4MRow_710_bind)))))))

theorem case4Row_ok_c17 (i : ℕ) (h1 : 669 ≤ i) (h2 : i < 711) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_17.getD (i - 669) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 690
    (Packed53.rangeSplit 679
      (Packed53.rangeSplit 674
        (Packed53.rangeSplit 671
          (Packed53.rangeSplit 670
            (Packed53.rangeOne case4Row_669_ok)
            (Packed53.rangeOne case4Row_670_ok))
          (Packed53.rangeSplit 672
            (Packed53.rangeOne case4Row_671_ok)
            (Packed53.rangeSplit 673
              (Packed53.rangeOne case4Row_672_ok)
              (Packed53.rangeOne case4Row_673_ok))))
        (Packed53.rangeSplit 676
          (Packed53.rangeSplit 675
            (Packed53.rangeOne case4Row_674_ok)
            (Packed53.rangeOne case4Row_675_ok))
          (Packed53.rangeSplit 677
            (Packed53.rangeOne case4Row_676_ok)
            (Packed53.rangeSplit 678
              (Packed53.rangeOne case4Row_677_ok)
              (Packed53.rangeOne case4Row_678_ok)))))
      (Packed53.rangeSplit 684
        (Packed53.rangeSplit 681
          (Packed53.rangeSplit 680
            (Packed53.rangeOne case4Row_679_ok)
            (Packed53.rangeOne case4Row_680_ok))
          (Packed53.rangeSplit 682
            (Packed53.rangeOne case4Row_681_ok)
            (Packed53.rangeSplit 683
              (Packed53.rangeOne case4Row_682_ok)
              (Packed53.rangeOne case4Row_683_ok))))
        (Packed53.rangeSplit 687
          (Packed53.rangeSplit 685
            (Packed53.rangeOne case4Row_684_ok)
            (Packed53.rangeSplit 686
              (Packed53.rangeOne case4Row_685_ok)
              (Packed53.rangeOne case4Row_686_ok)))
          (Packed53.rangeSplit 688
            (Packed53.rangeOne case4Row_687_ok)
            (Packed53.rangeSplit 689
              (Packed53.rangeOne case4Row_688_ok)
              (Packed53.rangeOne case4Row_689_ok))))))
    (Packed53.rangeSplit 700
      (Packed53.rangeSplit 695
        (Packed53.rangeSplit 692
          (Packed53.rangeSplit 691
            (Packed53.rangeOne case4Row_690_ok)
            (Packed53.rangeOne case4Row_691_ok))
          (Packed53.rangeSplit 693
            (Packed53.rangeOne case4Row_692_ok)
            (Packed53.rangeSplit 694
              (Packed53.rangeOne case4Row_693_ok)
              (Packed53.rangeOne case4Row_694_ok))))
        (Packed53.rangeSplit 697
          (Packed53.rangeSplit 696
            (Packed53.rangeOne case4Row_695_ok)
            (Packed53.rangeOne case4Row_696_ok))
          (Packed53.rangeSplit 698
            (Packed53.rangeOne case4Row_697_ok)
            (Packed53.rangeSplit 699
              (Packed53.rangeOne case4Row_698_ok)
              (Packed53.rangeOne case4Row_699_ok)))))
      (Packed53.rangeSplit 705
        (Packed53.rangeSplit 702
          (Packed53.rangeSplit 701
            (Packed53.rangeOne case4Row_700_ok)
            (Packed53.rangeOne case4Row_701_ok))
          (Packed53.rangeSplit 703
            (Packed53.rangeOne case4Row_702_ok)
            (Packed53.rangeSplit 704
              (Packed53.rangeOne case4Row_703_ok)
              (Packed53.rangeOne case4Row_704_ok))))
        (Packed53.rangeSplit 708
          (Packed53.rangeSplit 706
            (Packed53.rangeOne case4Row_705_ok)
            (Packed53.rangeSplit 707
              (Packed53.rangeOne case4Row_706_ok)
              (Packed53.rangeOne case4Row_707_ok)))
          (Packed53.rangeSplit 709
            (Packed53.rangeOne case4Row_708_ok)
            (Packed53.rangeSplit 710
              (Packed53.rangeOne case4Row_709_ok)
              (Packed53.rangeOne case4Row_710_ok)))))))

end Conjectures.Erdos.P931
