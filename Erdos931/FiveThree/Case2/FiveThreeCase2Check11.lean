module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case2.FiveThreeCase2NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case2MRow_640 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_640_bind : case2MRow_640 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_640_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 640 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_640_ok : checkLimbsB 32 4294967296 1009 1050 640 0 (spComb 0 case2MRow_640 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_641 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_641_bind : case2MRow_641 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_641_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 641 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_641_ok : checkLimbsB 32 4294967296 1009 1050 641 0 (spComb 0 case2MRow_641 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_642 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_642_bind : case2MRow_642 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_642_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 642 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_642_ok : checkLimbsB 32 4294967296 1009 1050 642 0 (spComb 0 case2MRow_642 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_643 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_643_bind : case2MRow_643 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_643_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 643 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_643_ok : checkLimbsB 32 4294967296 1009 1050 643 0 (spComb 0 case2MRow_643 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_644 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_644_bind : case2MRow_644 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_644_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 644 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_644_ok : checkLimbsB 32 4294967296 1009 1050 644 0 (spComb 0 case2MRow_644 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_645 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_645_bind : case2MRow_645 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_645_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 645 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_645_ok : checkLimbsB 32 4294967296 1009 1050 645 0 (spComb 0 case2MRow_645 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_646 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_646_bind : case2MRow_646 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_646_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 646 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_646_ok : checkLimbsB 32 4294967296 1009 1050 646 0 (spComb 0 case2MRow_646 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_647 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_647_bind : case2MRow_647 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_647_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 647 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_647_ok : checkLimbsB 32 4294967296 1009 1050 647 0 (spComb 0 case2MRow_647 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_648 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_648_bind : case2MRow_648 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_648_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 648 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_648_ok : checkLimbsB 32 4294967296 1009 1050 648 0 (spComb 0 case2MRow_648 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_649 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 649 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_649_bind : case2MRow_649 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 649 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_649_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 649 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_649_ok : checkLimbsB 32 4294967296 1009 1050 649 0 (spComb 0 case2MRow_649 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_650 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 650 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_650_bind : case2MRow_650 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 650 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_650_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 650 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_650_ok : checkLimbsB 32 4294967296 1009 1050 650 0 (spComb 0 case2MRow_650 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_651 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 651 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_651_bind : case2MRow_651 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 651 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_651_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 651 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_651_ok : checkLimbsB 32 4294967296 1009 1050 651 0 (spComb 0 case2MRow_651 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_652 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 652 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_652_bind : case2MRow_652 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 652 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_652_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 652 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_652_ok : checkLimbsB 32 4294967296 1009 1050 652 0 (spComb 0 case2MRow_652 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_653 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 653 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_653_bind : case2MRow_653 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 653 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_653_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 653 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_653_ok : checkLimbsB 32 4294967296 1009 1050 653 0 (spComb 0 case2MRow_653 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_654 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 654 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_654_bind : case2MRow_654 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 654 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_654_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 654 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_654_ok : checkLimbsB 32 4294967296 1009 1050 654 0 (spComb 0 case2MRow_654 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_655 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 655 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_655_bind : case2MRow_655 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 655 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_655_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 655 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_655_ok : checkLimbsB 32 4294967296 1009 1050 655 0 (spComb 0 case2MRow_655 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_656 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 656 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_656_bind : case2MRow_656 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 656 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_656_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 656 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_656_ok : checkLimbsB 32 4294967296 1009 1050 656 0 (spComb 0 case2MRow_656 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_657 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 657 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_657_bind : case2MRow_657 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 657 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_657_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 657 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_657_ok : checkLimbsB 32 4294967296 1009 1050 657 0 (spComb 0 case2MRow_657 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_658 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 658 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_658_bind : case2MRow_658 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 658 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_658_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 658 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_658_ok : checkLimbsB 32 4294967296 1009 1050 658 0 (spComb 0 case2MRow_658 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_659 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 659 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_659_bind : case2MRow_659 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 659 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_659_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 659 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_659_ok : checkLimbsB 32 4294967296 1009 1050 659 0 (spComb 0 case2MRow_659 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_660 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 660 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_660_bind : case2MRow_660 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 660 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_660_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 660 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_660_ok : checkLimbsB 32 4294967296 1009 1050 660 0 (spComb 0 case2MRow_660 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_661 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 661 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_661_bind : case2MRow_661 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 661 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_661_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 661 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_661_ok : checkLimbsB 32 4294967296 1009 1050 661 0 (spComb 0 case2MRow_661 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_662 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_662_bind : case2MRow_662 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_662_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 662 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_662_ok : checkLimbsB 32 4294967296 1009 1050 662 0 (spComb 0 case2MRow_662 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_663 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_663_bind : case2MRow_663 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_663_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 663 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_663_ok : checkLimbsB 32 4294967296 1009 1050 663 0 (spComb 0 case2MRow_663 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_664 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 664 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_664_bind : case2MRow_664 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 664 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_664_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 664 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_664_ok : checkLimbsB 32 4294967296 1009 1050 664 0 (spComb 0 case2MRow_664 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_665 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 665 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_665_bind : case2MRow_665 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 665 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_665_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 665 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_665_ok : checkLimbsB 32 4294967296 1009 1050 665 0 (spComb 0 case2MRow_665 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_666 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 666 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_666_bind : case2MRow_666 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 666 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_666_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 666 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_666_ok : checkLimbsB 32 4294967296 1009 1050 666 0 (spComb 0 case2MRow_666 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_667 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 667 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_667_bind : case2MRow_667 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 667 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_667_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 667 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_667_ok : checkLimbsB 32 4294967296 1009 1050 667 0 (spComb 0 case2MRow_667 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_668 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 668 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_668_bind : case2MRow_668 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 668 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_668_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 668 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_668_ok : checkLimbsB 32 4294967296 1009 1050 668 0 (spComb 0 case2MRow_668 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_669 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 669 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_669_bind : case2MRow_669 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 669 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_669_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 669 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_669_ok : checkLimbsB 32 4294967296 1009 1050 669 0 (spComb 0 case2MRow_669 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_670 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 670 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_670_bind : case2MRow_670 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 670 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_670_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 670 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_670_ok : checkLimbsB 32 4294967296 1009 1050 670 0 (spComb 0 case2MRow_670 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_671 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 671 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_671_bind : case2MRow_671 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 671 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_671_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 671 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_671_ok : checkLimbsB 32 4294967296 1009 1050 671 0 (spComb 0 case2MRow_671 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_672 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 672 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_672_bind : case2MRow_672 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 672 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_672_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 672 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_672_ok : checkLimbsB 32 4294967296 1009 1050 672 0 (spComb 0 case2MRow_672 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_673 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 673 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_673_bind : case2MRow_673 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 673 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_673_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 673 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_673_ok : checkLimbsB 32 4294967296 1009 1050 673 0 (spComb 0 case2MRow_673 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_674 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 674 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_674_bind : case2MRow_674 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 674 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_674_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 674 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_674_ok : checkLimbsB 32 4294967296 1009 1050 674 0 (spComb 0 case2MRow_674 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_675 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 675 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_675_bind : case2MRow_675 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 675 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_675_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 675 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_675_ok : checkLimbsB 32 4294967296 1009 1050 675 0 (spComb 0 case2MRow_675 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_676 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 676 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_676_bind : case2MRow_676 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 676 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_676_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 676 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_676_ok : checkLimbsB 32 4294967296 1009 1050 676 0 (spComb 0 case2MRow_676 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_677 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 677 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_677_bind : case2MRow_677 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 677 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_677_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 677 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_677_ok : checkLimbsB 32 4294967296 1009 1050 677 0 (spComb 0 case2MRow_677 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_678 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 678 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_678_bind : case2MRow_678 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 678 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_678_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 678 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_678_ok : checkLimbsB 32 4294967296 1009 1050 678 0 (spComb 0 case2MRow_678 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_679 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 679 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_679_bind : case2MRow_679 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 679 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_679_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 679 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_679_ok : checkLimbsB 32 4294967296 1009 1050 679 0 (spComb 0 case2MRow_679 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_680 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 680 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_680_bind : case2MRow_680 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 680 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_680_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 680 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_680_ok : checkLimbsB 32 4294967296 1009 1050 680 0 (spComb 0 case2MRow_680 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_681 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 681 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_681_bind : case2MRow_681 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 681 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_681_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 681 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_681_ok : checkLimbsB 32 4294967296 1009 1050 681 0 (spComb 0 case2MRow_681 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_682 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 682 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_682_bind : case2MRow_682 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 682 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_682_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 682 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_682_ok : checkLimbsB 32 4294967296 1009 1050 682 0 (spComb 0 case2MRow_682 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_683 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 683 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_683_bind : case2MRow_683 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 683 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_683_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 683 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_683_ok : checkLimbsB 32 4294967296 1009 1050 683 0 (spComb 0 case2MRow_683 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_684 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 684 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_684_bind : case2MRow_684 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 684 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_684_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 684 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_684_ok : checkLimbsB 32 4294967296 1009 1050 684 0 (spComb 0 case2MRow_684 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_685 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 685 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_685_bind : case2MRow_685 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 685 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_685_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 685 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_685_ok : checkLimbsB 32 4294967296 1009 1050 685 0 (spComb 0 case2MRow_685 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_686 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 686 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_686_bind : case2MRow_686 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 686 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_686_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 686 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_686_ok : checkLimbsB 32 4294967296 1009 1050 686 0 (spComb 0 case2MRow_686 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_687 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 687 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_687_bind : case2MRow_687 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 687 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_687_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 687 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_687_ok : checkLimbsB 32 4294967296 1009 1050 687 0 (spComb 0 case2MRow_687 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_688 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 688 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_688_bind : case2MRow_688 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 688 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_688_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 688 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_688_ok : checkLimbsB 32 4294967296 1009 1050 688 0 (spComb 0 case2MRow_688 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_689 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 689 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_689_bind : case2MRow_689 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 689 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_689_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 689 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_689_ok : checkLimbsB 32 4294967296 1009 1050 689 0 (spComb 0 case2MRow_689 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_690 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 690 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_690_bind : case2MRow_690 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 690 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_690_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 690 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_690_ok : checkLimbsB 32 4294967296 1009 1050 690 0 (spComb 0 case2MRow_690 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_691 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 691 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_691_bind : case2MRow_691 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 691 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_691_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 691 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_691_ok : checkLimbsB 32 4294967296 1009 1050 691 0 (spComb 0 case2MRow_691 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_692 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 692 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_692_bind : case2MRow_692 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 692 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_692_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 692 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_692_ok : checkLimbsB 32 4294967296 1009 1050 692 0 (spComb 0 case2MRow_692 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_693 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 693 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_693_bind : case2MRow_693 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 693 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_693_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 693 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_693_ok : checkLimbsB 32 4294967296 1009 1050 693 0 (spComb 0 case2MRow_693 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_694 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 694 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_694_bind : case2MRow_694 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 694 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_694_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 694 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_694_ok : checkLimbsB 32 4294967296 1009 1050 694 0 (spComb 0 case2MRow_694 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_695 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 695 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_695_bind : case2MRow_695 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 695 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_695_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 695 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_695_ok : checkLimbsB 32 4294967296 1009 1050 695 0 (spComb 0 case2MRow_695 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_696 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 696 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_696_bind : case2MRow_696 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 696 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_696_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 696 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_696_ok : checkLimbsB 32 4294967296 1009 1050 696 0 (spComb 0 case2MRow_696 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_697 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 697 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_697_bind : case2MRow_697 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 697 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_697_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 697 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_697_ok : checkLimbsB 32 4294967296 1009 1050 697 0 (spComb 0 case2MRow_697 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_698 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 698 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_698_bind : case2MRow_698 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 698 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_698_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 698 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_698_ok : checkLimbsB 32 4294967296 1009 1050 698 0 (spComb 0 case2MRow_698 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_699 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 699 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_699_bind : case2MRow_699 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 699 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_699_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 699 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_699_ok : checkLimbsB 32 4294967296 1009 1050 699 0 (spComb 0 case2MRow_699 case2NPacked) = true := case2Product (by decide +kernel)

end Conjectures.Erdos.P931
