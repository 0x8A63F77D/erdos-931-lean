module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_635 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_635_bind : case5MRow_635 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_635_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 635 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_635_ok : checkLimbsB 32 4294967296 1009 1397 635 0 (spComb 0 case5MRow_635 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_636 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_636_bind : case5MRow_636 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_636_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 636 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_636_ok : checkLimbsB 32 4294967296 1009 1397 636 0 (spComb 0 case5MRow_636 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_637 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_637_bind : case5MRow_637 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_637_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 637 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_637_ok : checkLimbsB 32 4294967296 1009 1397 637 0 (spComb 0 case5MRow_637 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_638 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_638_bind : case5MRow_638 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_638_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 638 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_638_ok : checkLimbsB 32 4294967296 1009 1397 638 0 (spComb 0 case5MRow_638 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_639 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_639_bind : case5MRow_639 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_639_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 639 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_639_ok : checkLimbsB 32 4294967296 1009 1397 639 0 (spComb 0 case5MRow_639 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_640 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_640_bind : case5MRow_640 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_640_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 640 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_640_ok : checkLimbsB 32 4294967296 1009 1397 640 0 (spComb 0 case5MRow_640 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_641 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_641_bind : case5MRow_641 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_641_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 641 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_641_ok : checkLimbsB 32 4294967296 1009 1397 641 0 (spComb 0 case5MRow_641 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_642 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_642_bind : case5MRow_642 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_642_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 642 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_642_ok : checkLimbsB 32 4294967296 1009 1397 642 0 (spComb 0 case5MRow_642 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_643 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_643_bind : case5MRow_643 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_643_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 643 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_643_ok : checkLimbsB 32 4294967296 1009 1397 643 0 (spComb 0 case5MRow_643 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_644 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_644_bind : case5MRow_644 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_644_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 644 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_644_ok : checkLimbsB 32 4294967296 1009 1397 644 0 (spComb 0 case5MRow_644 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_645 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_645_bind : case5MRow_645 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_645_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 645 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_645_ok : checkLimbsB 32 4294967296 1009 1397 645 0 (spComb 0 case5MRow_645 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_646 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_646_bind : case5MRow_646 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_646_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 646 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_646_ok : checkLimbsB 32 4294967296 1009 1397 646 0 (spComb 0 case5MRow_646 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_647 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_647_bind : case5MRow_647 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_647_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 647 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_647_ok : checkLimbsB 32 4294967296 1009 1397 647 0 (spComb 0 case5MRow_647 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_648 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_648_bind : case5MRow_648 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_648_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 648 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_648_ok : checkLimbsB 32 4294967296 1009 1397 648 0 (spComb 0 case5MRow_648 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_649 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 649 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_649_bind : case5MRow_649 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 649 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_649_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 649 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_649_ok : checkLimbsB 32 4294967296 1009 1397 649 0 (spComb 0 case5MRow_649 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_650 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 650 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_650_bind : case5MRow_650 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 650 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_650_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 650 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_650_ok : checkLimbsB 32 4294967296 1009 1397 650 0 (spComb 0 case5MRow_650 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_651 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 651 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_651_bind : case5MRow_651 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 651 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_651_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 651 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_651_ok : checkLimbsB 32 4294967296 1009 1397 651 0 (spComb 0 case5MRow_651 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_652 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 652 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_652_bind : case5MRow_652 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 652 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_652_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 652 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_652_ok : checkLimbsB 32 4294967296 1009 1397 652 0 (spComb 0 case5MRow_652 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_653 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 653 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_653_bind : case5MRow_653 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 653 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_653_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 653 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_653_ok : checkLimbsB 32 4294967296 1009 1397 653 0 (spComb 0 case5MRow_653 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_654 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 654 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_654_bind : case5MRow_654 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 654 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_654_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 654 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_654_ok : checkLimbsB 32 4294967296 1009 1397 654 0 (spComb 0 case5MRow_654 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_655 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 655 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_655_bind : case5MRow_655 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 655 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_655_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 655 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_655_ok : checkLimbsB 32 4294967296 1009 1397 655 0 (spComb 0 case5MRow_655 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_656 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 656 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_656_bind : case5MRow_656 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 656 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_656_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 656 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_656_ok : checkLimbsB 32 4294967296 1009 1397 656 0 (spComb 0 case5MRow_656 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_657 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 657 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_657_bind : case5MRow_657 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 657 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_657_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 657 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_657_ok : checkLimbsB 32 4294967296 1009 1397 657 0 (spComb 0 case5MRow_657 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_658 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 658 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_658_bind : case5MRow_658 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 658 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_658_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 658 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_658_ok : checkLimbsB 32 4294967296 1009 1397 658 0 (spComb 0 case5MRow_658 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_659 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 659 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_659_bind : case5MRow_659 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 659 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_659_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 659 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_659_ok : checkLimbsB 32 4294967296 1009 1397 659 0 (spComb 0 case5MRow_659 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_660 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 660 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_660_bind : case5MRow_660 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 660 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_660_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 660 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_660_ok : checkLimbsB 32 4294967296 1009 1397 660 0 (spComb 0 case5MRow_660 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_661 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 661 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_661_bind : case5MRow_661 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 661 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_661_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 661 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_661_ok : checkLimbsB 32 4294967296 1009 1397 661 0 (spComb 0 case5MRow_661 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_662 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_662_bind : case5MRow_662 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_662_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 662 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_662_ok : checkLimbsB 32 4294967296 1009 1397 662 0 (spComb 0 case5MRow_662 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_663 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_663_bind : case5MRow_663 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_663_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 663 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_663_ok : checkLimbsB 32 4294967296 1009 1397 663 0 (spComb 0 case5MRow_663 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_664 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 664 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_664_bind : case5MRow_664 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 664 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_664_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 664 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_664_ok : checkLimbsB 32 4294967296 1009 1397 664 0 (spComb 0 case5MRow_664 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_665 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 665 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_665_bind : case5MRow_665 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 665 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_665_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 665 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_665_ok : checkLimbsB 32 4294967296 1009 1397 665 0 (spComb 0 case5MRow_665 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_666 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 666 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_666_bind : case5MRow_666 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 666 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_666_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 666 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_666_ok : checkLimbsB 32 4294967296 1009 1397 666 0 (spComb 0 case5MRow_666 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_667 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 667 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_667_bind : case5MRow_667 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 667 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_667_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 667 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_667_ok : checkLimbsB 32 4294967296 1009 1397 667 0 (spComb 0 case5MRow_667 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_668 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 668 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_668_bind : case5MRow_668 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 668 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_668_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 668 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_668_ok : checkLimbsB 32 4294967296 1009 1397 668 0 (spComb 0 case5MRow_668 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_669 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 669 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_669_bind : case5MRow_669 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 669 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_669_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 669 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_669_ok : checkLimbsB 32 4294967296 1009 1397 669 0 (spComb 0 case5MRow_669 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_670 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 670 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_670_bind : case5MRow_670 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 670 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_670_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 670 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_670_ok : checkLimbsB 32 4294967296 1009 1397 670 0 (spComb 0 case5MRow_670 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_671 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 671 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_671_bind : case5MRow_671 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 671 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_671_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 671 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_671_ok : checkLimbsB 32 4294967296 1009 1397 671 0 (spComb 0 case5MRow_671 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_672 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 672 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_672_bind : case5MRow_672 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 672 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_672_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 672 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_672_ok : checkLimbsB 32 4294967296 1009 1397 672 0 (spComb 0 case5MRow_672 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_673 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 673 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_673_bind : case5MRow_673 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 673 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_673_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 673 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_673_ok : checkLimbsB 32 4294967296 1009 1397 673 0 (spComb 0 case5MRow_673 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_674 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 674 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_674_bind : case5MRow_674 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 674 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_674_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 674 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_674_ok : checkLimbsB 32 4294967296 1009 1397 674 0 (spComb 0 case5MRow_674 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_675 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 675 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_675_bind : case5MRow_675 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 675 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_675_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 675 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_675_ok : checkLimbsB 32 4294967296 1009 1397 675 0 (spComb 0 case5MRow_675 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_676 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 676 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_676_bind : case5MRow_676 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 676 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_676_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 676 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_676_ok : checkLimbsB 32 4294967296 1009 1397 676 0 (spComb 0 case5MRow_676 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_677 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 677 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_677_bind : case5MRow_677 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 677 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_677_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 677 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_677_ok : checkLimbsB 32 4294967296 1009 1397 677 0 (spComb 0 case5MRow_677 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_678 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 678 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_678_bind : case5MRow_678 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 678 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_678_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 678 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_678_ok : checkLimbsB 32 4294967296 1009 1397 678 0 (spComb 0 case5MRow_678 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_679 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 679 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_679_bind : case5MRow_679 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 679 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_679_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 679 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_679_ok : checkLimbsB 32 4294967296 1009 1397 679 0 (spComb 0 case5MRow_679 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_680 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 680 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_680_bind : case5MRow_680 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 680 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_680_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 680 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_680_ok : checkLimbsB 32 4294967296 1009 1397 680 0 (spComb 0 case5MRow_680 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_681 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 681 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_681_bind : case5MRow_681 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 681 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_681_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 681 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_681_ok : checkLimbsB 32 4294967296 1009 1397 681 0 (spComb 0 case5MRow_681 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_682 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 682 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_682_bind : case5MRow_682 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 682 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_682_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 682 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_682_ok : checkLimbsB 32 4294967296 1009 1397 682 0 (spComb 0 case5MRow_682 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_683 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 683 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_683_bind : case5MRow_683 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 683 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_683_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 683 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_683_ok : checkLimbsB 32 4294967296 1009 1397 683 0 (spComb 0 case5MRow_683 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_14 : List (List ℕ) := [
  case5MRow_635, case5MRow_636, case5MRow_637, case5MRow_638, case5MRow_639, case5MRow_640, case5MRow_641, case5MRow_642,
  case5MRow_643, case5MRow_644, case5MRow_645, case5MRow_646, case5MRow_647, case5MRow_648, case5MRow_649, case5MRow_650,
  case5MRow_651, case5MRow_652, case5MRow_653, case5MRow_654, case5MRow_655, case5MRow_656, case5MRow_657, case5MRow_658,
  case5MRow_659, case5MRow_660, case5MRow_661, case5MRow_662, case5MRow_663, case5MRow_664, case5MRow_665, case5MRow_666,
  case5MRow_667, case5MRow_668, case5MRow_669, case5MRow_670, case5MRow_671, case5MRow_672, case5MRow_673, case5MRow_674,
  case5MRow_675, case5MRow_676, case5MRow_677, case5MRow_678, case5MRow_679, case5MRow_680, case5MRow_681, case5MRow_682,
  case5MRow_683
]
theorem case5MRows_14_len : case5MRows_14.length = 49 := by simp only [case5MRows_14, List.length_cons, List.length_nil]

theorem case5NBound_c14 (i : ℕ) (h1 : 635 ≤ i) (h2 : i < 684) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 659
    (Packed53.rangeSplit 647
      (Packed53.rangeSplit 641
        (Packed53.rangeSplit 638
          (Packed53.rangeSplit 636
            (Packed53.rangeOne case5NBound_635_ok)
            (Packed53.rangeSplit 637
              (Packed53.rangeOne case5NBound_636_ok)
              (Packed53.rangeOne case5NBound_637_ok)))
          (Packed53.rangeSplit 639
            (Packed53.rangeOne case5NBound_638_ok)
            (Packed53.rangeSplit 640
              (Packed53.rangeOne case5NBound_639_ok)
              (Packed53.rangeOne case5NBound_640_ok))))
        (Packed53.rangeSplit 644
          (Packed53.rangeSplit 642
            (Packed53.rangeOne case5NBound_641_ok)
            (Packed53.rangeSplit 643
              (Packed53.rangeOne case5NBound_642_ok)
              (Packed53.rangeOne case5NBound_643_ok)))
          (Packed53.rangeSplit 645
            (Packed53.rangeOne case5NBound_644_ok)
            (Packed53.rangeSplit 646
              (Packed53.rangeOne case5NBound_645_ok)
              (Packed53.rangeOne case5NBound_646_ok)))))
      (Packed53.rangeSplit 653
        (Packed53.rangeSplit 650
          (Packed53.rangeSplit 648
            (Packed53.rangeOne case5NBound_647_ok)
            (Packed53.rangeSplit 649
              (Packed53.rangeOne case5NBound_648_ok)
              (Packed53.rangeOne case5NBound_649_ok)))
          (Packed53.rangeSplit 651
            (Packed53.rangeOne case5NBound_650_ok)
            (Packed53.rangeSplit 652
              (Packed53.rangeOne case5NBound_651_ok)
              (Packed53.rangeOne case5NBound_652_ok))))
        (Packed53.rangeSplit 656
          (Packed53.rangeSplit 654
            (Packed53.rangeOne case5NBound_653_ok)
            (Packed53.rangeSplit 655
              (Packed53.rangeOne case5NBound_654_ok)
              (Packed53.rangeOne case5NBound_655_ok)))
          (Packed53.rangeSplit 657
            (Packed53.rangeOne case5NBound_656_ok)
            (Packed53.rangeSplit 658
              (Packed53.rangeOne case5NBound_657_ok)
              (Packed53.rangeOne case5NBound_658_ok))))))
    (Packed53.rangeSplit 671
      (Packed53.rangeSplit 665
        (Packed53.rangeSplit 662
          (Packed53.rangeSplit 660
            (Packed53.rangeOne case5NBound_659_ok)
            (Packed53.rangeSplit 661
              (Packed53.rangeOne case5NBound_660_ok)
              (Packed53.rangeOne case5NBound_661_ok)))
          (Packed53.rangeSplit 663
            (Packed53.rangeOne case5NBound_662_ok)
            (Packed53.rangeSplit 664
              (Packed53.rangeOne case5NBound_663_ok)
              (Packed53.rangeOne case5NBound_664_ok))))
        (Packed53.rangeSplit 668
          (Packed53.rangeSplit 666
            (Packed53.rangeOne case5NBound_665_ok)
            (Packed53.rangeSplit 667
              (Packed53.rangeOne case5NBound_666_ok)
              (Packed53.rangeOne case5NBound_667_ok)))
          (Packed53.rangeSplit 669
            (Packed53.rangeOne case5NBound_668_ok)
            (Packed53.rangeSplit 670
              (Packed53.rangeOne case5NBound_669_ok)
              (Packed53.rangeOne case5NBound_670_ok)))))
      (Packed53.rangeSplit 677
        (Packed53.rangeSplit 674
          (Packed53.rangeSplit 672
            (Packed53.rangeOne case5NBound_671_ok)
            (Packed53.rangeSplit 673
              (Packed53.rangeOne case5NBound_672_ok)
              (Packed53.rangeOne case5NBound_673_ok)))
          (Packed53.rangeSplit 675
            (Packed53.rangeOne case5NBound_674_ok)
            (Packed53.rangeSplit 676
              (Packed53.rangeOne case5NBound_675_ok)
              (Packed53.rangeOne case5NBound_676_ok))))
        (Packed53.rangeSplit 680
          (Packed53.rangeSplit 678
            (Packed53.rangeOne case5NBound_677_ok)
            (Packed53.rangeSplit 679
              (Packed53.rangeOne case5NBound_678_ok)
              (Packed53.rangeOne case5NBound_679_ok)))
          (Packed53.rangeSplit 682
            (Packed53.rangeSplit 681
              (Packed53.rangeOne case5NBound_680_ok)
              (Packed53.rangeOne case5NBound_681_ok))
            (Packed53.rangeSplit 683
              (Packed53.rangeOne case5NBound_682_ok)
              (Packed53.rangeOne case5NBound_683_ok)))))))

theorem case5MRow_bind_c14 (i : ℕ) (h1 : 635 ≤ i) (h2 : i < 684) :
    case5MRows_14.getD (i - 635) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 659
    (Packed53.rangeSplit 647
      (Packed53.rangeSplit 641
        (Packed53.rangeSplit 638
          (Packed53.rangeSplit 636
            (Packed53.rangeOne case5MRow_635_bind)
            (Packed53.rangeSplit 637
              (Packed53.rangeOne case5MRow_636_bind)
              (Packed53.rangeOne case5MRow_637_bind)))
          (Packed53.rangeSplit 639
            (Packed53.rangeOne case5MRow_638_bind)
            (Packed53.rangeSplit 640
              (Packed53.rangeOne case5MRow_639_bind)
              (Packed53.rangeOne case5MRow_640_bind))))
        (Packed53.rangeSplit 644
          (Packed53.rangeSplit 642
            (Packed53.rangeOne case5MRow_641_bind)
            (Packed53.rangeSplit 643
              (Packed53.rangeOne case5MRow_642_bind)
              (Packed53.rangeOne case5MRow_643_bind)))
          (Packed53.rangeSplit 645
            (Packed53.rangeOne case5MRow_644_bind)
            (Packed53.rangeSplit 646
              (Packed53.rangeOne case5MRow_645_bind)
              (Packed53.rangeOne case5MRow_646_bind)))))
      (Packed53.rangeSplit 653
        (Packed53.rangeSplit 650
          (Packed53.rangeSplit 648
            (Packed53.rangeOne case5MRow_647_bind)
            (Packed53.rangeSplit 649
              (Packed53.rangeOne case5MRow_648_bind)
              (Packed53.rangeOne case5MRow_649_bind)))
          (Packed53.rangeSplit 651
            (Packed53.rangeOne case5MRow_650_bind)
            (Packed53.rangeSplit 652
              (Packed53.rangeOne case5MRow_651_bind)
              (Packed53.rangeOne case5MRow_652_bind))))
        (Packed53.rangeSplit 656
          (Packed53.rangeSplit 654
            (Packed53.rangeOne case5MRow_653_bind)
            (Packed53.rangeSplit 655
              (Packed53.rangeOne case5MRow_654_bind)
              (Packed53.rangeOne case5MRow_655_bind)))
          (Packed53.rangeSplit 657
            (Packed53.rangeOne case5MRow_656_bind)
            (Packed53.rangeSplit 658
              (Packed53.rangeOne case5MRow_657_bind)
              (Packed53.rangeOne case5MRow_658_bind))))))
    (Packed53.rangeSplit 671
      (Packed53.rangeSplit 665
        (Packed53.rangeSplit 662
          (Packed53.rangeSplit 660
            (Packed53.rangeOne case5MRow_659_bind)
            (Packed53.rangeSplit 661
              (Packed53.rangeOne case5MRow_660_bind)
              (Packed53.rangeOne case5MRow_661_bind)))
          (Packed53.rangeSplit 663
            (Packed53.rangeOne case5MRow_662_bind)
            (Packed53.rangeSplit 664
              (Packed53.rangeOne case5MRow_663_bind)
              (Packed53.rangeOne case5MRow_664_bind))))
        (Packed53.rangeSplit 668
          (Packed53.rangeSplit 666
            (Packed53.rangeOne case5MRow_665_bind)
            (Packed53.rangeSplit 667
              (Packed53.rangeOne case5MRow_666_bind)
              (Packed53.rangeOne case5MRow_667_bind)))
          (Packed53.rangeSplit 669
            (Packed53.rangeOne case5MRow_668_bind)
            (Packed53.rangeSplit 670
              (Packed53.rangeOne case5MRow_669_bind)
              (Packed53.rangeOne case5MRow_670_bind)))))
      (Packed53.rangeSplit 677
        (Packed53.rangeSplit 674
          (Packed53.rangeSplit 672
            (Packed53.rangeOne case5MRow_671_bind)
            (Packed53.rangeSplit 673
              (Packed53.rangeOne case5MRow_672_bind)
              (Packed53.rangeOne case5MRow_673_bind)))
          (Packed53.rangeSplit 675
            (Packed53.rangeOne case5MRow_674_bind)
            (Packed53.rangeSplit 676
              (Packed53.rangeOne case5MRow_675_bind)
              (Packed53.rangeOne case5MRow_676_bind))))
        (Packed53.rangeSplit 680
          (Packed53.rangeSplit 678
            (Packed53.rangeOne case5MRow_677_bind)
            (Packed53.rangeSplit 679
              (Packed53.rangeOne case5MRow_678_bind)
              (Packed53.rangeOne case5MRow_679_bind)))
          (Packed53.rangeSplit 682
            (Packed53.rangeSplit 681
              (Packed53.rangeOne case5MRow_680_bind)
              (Packed53.rangeOne case5MRow_681_bind))
            (Packed53.rangeSplit 683
              (Packed53.rangeOne case5MRow_682_bind)
              (Packed53.rangeOne case5MRow_683_bind)))))))

theorem case5Row_ok_c14 (i : ℕ) (h1 : 635 ≤ i) (h2 : i < 684) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_14.getD (i - 635) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 659
    (Packed53.rangeSplit 647
      (Packed53.rangeSplit 641
        (Packed53.rangeSplit 638
          (Packed53.rangeSplit 636
            (Packed53.rangeOne case5Row_635_ok)
            (Packed53.rangeSplit 637
              (Packed53.rangeOne case5Row_636_ok)
              (Packed53.rangeOne case5Row_637_ok)))
          (Packed53.rangeSplit 639
            (Packed53.rangeOne case5Row_638_ok)
            (Packed53.rangeSplit 640
              (Packed53.rangeOne case5Row_639_ok)
              (Packed53.rangeOne case5Row_640_ok))))
        (Packed53.rangeSplit 644
          (Packed53.rangeSplit 642
            (Packed53.rangeOne case5Row_641_ok)
            (Packed53.rangeSplit 643
              (Packed53.rangeOne case5Row_642_ok)
              (Packed53.rangeOne case5Row_643_ok)))
          (Packed53.rangeSplit 645
            (Packed53.rangeOne case5Row_644_ok)
            (Packed53.rangeSplit 646
              (Packed53.rangeOne case5Row_645_ok)
              (Packed53.rangeOne case5Row_646_ok)))))
      (Packed53.rangeSplit 653
        (Packed53.rangeSplit 650
          (Packed53.rangeSplit 648
            (Packed53.rangeOne case5Row_647_ok)
            (Packed53.rangeSplit 649
              (Packed53.rangeOne case5Row_648_ok)
              (Packed53.rangeOne case5Row_649_ok)))
          (Packed53.rangeSplit 651
            (Packed53.rangeOne case5Row_650_ok)
            (Packed53.rangeSplit 652
              (Packed53.rangeOne case5Row_651_ok)
              (Packed53.rangeOne case5Row_652_ok))))
        (Packed53.rangeSplit 656
          (Packed53.rangeSplit 654
            (Packed53.rangeOne case5Row_653_ok)
            (Packed53.rangeSplit 655
              (Packed53.rangeOne case5Row_654_ok)
              (Packed53.rangeOne case5Row_655_ok)))
          (Packed53.rangeSplit 657
            (Packed53.rangeOne case5Row_656_ok)
            (Packed53.rangeSplit 658
              (Packed53.rangeOne case5Row_657_ok)
              (Packed53.rangeOne case5Row_658_ok))))))
    (Packed53.rangeSplit 671
      (Packed53.rangeSplit 665
        (Packed53.rangeSplit 662
          (Packed53.rangeSplit 660
            (Packed53.rangeOne case5Row_659_ok)
            (Packed53.rangeSplit 661
              (Packed53.rangeOne case5Row_660_ok)
              (Packed53.rangeOne case5Row_661_ok)))
          (Packed53.rangeSplit 663
            (Packed53.rangeOne case5Row_662_ok)
            (Packed53.rangeSplit 664
              (Packed53.rangeOne case5Row_663_ok)
              (Packed53.rangeOne case5Row_664_ok))))
        (Packed53.rangeSplit 668
          (Packed53.rangeSplit 666
            (Packed53.rangeOne case5Row_665_ok)
            (Packed53.rangeSplit 667
              (Packed53.rangeOne case5Row_666_ok)
              (Packed53.rangeOne case5Row_667_ok)))
          (Packed53.rangeSplit 669
            (Packed53.rangeOne case5Row_668_ok)
            (Packed53.rangeSplit 670
              (Packed53.rangeOne case5Row_669_ok)
              (Packed53.rangeOne case5Row_670_ok)))))
      (Packed53.rangeSplit 677
        (Packed53.rangeSplit 674
          (Packed53.rangeSplit 672
            (Packed53.rangeOne case5Row_671_ok)
            (Packed53.rangeSplit 673
              (Packed53.rangeOne case5Row_672_ok)
              (Packed53.rangeOne case5Row_673_ok)))
          (Packed53.rangeSplit 675
            (Packed53.rangeOne case5Row_674_ok)
            (Packed53.rangeSplit 676
              (Packed53.rangeOne case5Row_675_ok)
              (Packed53.rangeOne case5Row_676_ok))))
        (Packed53.rangeSplit 680
          (Packed53.rangeSplit 678
            (Packed53.rangeOne case5Row_677_ok)
            (Packed53.rangeSplit 679
              (Packed53.rangeOne case5Row_678_ok)
              (Packed53.rangeOne case5Row_679_ok)))
          (Packed53.rangeSplit 682
            (Packed53.rangeSplit 681
              (Packed53.rangeOne case5Row_680_ok)
              (Packed53.rangeOne case5Row_681_ok))
            (Packed53.rangeSplit 683
              (Packed53.rangeOne case5Row_682_ok)
              (Packed53.rangeOne case5Row_683_ok)))))))

end Conjectures.Erdos.P931
