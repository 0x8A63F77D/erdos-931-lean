module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_647 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_647_bind : case9MRow_647 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_647_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 647 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_647_ok : checkLimbsB 32 4294967296 1009 1919 647 0 (spComb 0 case9MRow_647 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_648 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_648_bind : case9MRow_648 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_648_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 648 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_648_ok : checkLimbsB 32 4294967296 1009 1919 648 0 (spComb 0 case9MRow_648 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_649 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 649 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_649_bind : case9MRow_649 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 649 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_649_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 649 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_649_ok : checkLimbsB 32 4294967296 1009 1919 649 0 (spComb 0 case9MRow_649 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_650 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 650 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_650_bind : case9MRow_650 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 650 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_650_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 650 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_650_ok : checkLimbsB 32 4294967296 1009 1919 650 0 (spComb 0 case9MRow_650 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_651 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 651 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_651_bind : case9MRow_651 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 651 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_651_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 651 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_651_ok : checkLimbsB 32 4294967296 1009 1919 651 0 (spComb 0 case9MRow_651 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_652 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 652 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_652_bind : case9MRow_652 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 652 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_652_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 652 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_652_ok : checkLimbsB 32 4294967296 1009 1919 652 0 (spComb 0 case9MRow_652 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_653 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 653 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_653_bind : case9MRow_653 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 653 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_653_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 653 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_653_ok : checkLimbsB 32 4294967296 1009 1919 653 0 (spComb 0 case9MRow_653 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_654 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 654 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_654_bind : case9MRow_654 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 654 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_654_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 654 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_654_ok : checkLimbsB 32 4294967296 1009 1919 654 0 (spComb 0 case9MRow_654 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_655 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 655 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_655_bind : case9MRow_655 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 655 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_655_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 655 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_655_ok : checkLimbsB 32 4294967296 1009 1919 655 0 (spComb 0 case9MRow_655 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_656 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 656 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_656_bind : case9MRow_656 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 656 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_656_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 656 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_656_ok : checkLimbsB 32 4294967296 1009 1919 656 0 (spComb 0 case9MRow_656 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_657 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 657 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_657_bind : case9MRow_657 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 657 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_657_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 657 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_657_ok : checkLimbsB 32 4294967296 1009 1919 657 0 (spComb 0 case9MRow_657 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_658 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 658 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_658_bind : case9MRow_658 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 658 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_658_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 658 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_658_ok : checkLimbsB 32 4294967296 1009 1919 658 0 (spComb 0 case9MRow_658 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_659 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 659 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_659_bind : case9MRow_659 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 659 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_659_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 659 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_659_ok : checkLimbsB 32 4294967296 1009 1919 659 0 (spComb 0 case9MRow_659 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_660 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 660 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_660_bind : case9MRow_660 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 660 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_660_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 660 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_660_ok : checkLimbsB 32 4294967296 1009 1919 660 0 (spComb 0 case9MRow_660 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_661 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 661 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_661_bind : case9MRow_661 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 661 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_661_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 661 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_661_ok : checkLimbsB 32 4294967296 1009 1919 661 0 (spComb 0 case9MRow_661 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_662 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_662_bind : case9MRow_662 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_662_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 662 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_662_ok : checkLimbsB 32 4294967296 1009 1919 662 0 (spComb 0 case9MRow_662 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_663 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_663_bind : case9MRow_663 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_663_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 663 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_663_ok : checkLimbsB 32 4294967296 1009 1919 663 0 (spComb 0 case9MRow_663 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_664 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 664 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_664_bind : case9MRow_664 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 664 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_664_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 664 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_664_ok : checkLimbsB 32 4294967296 1009 1919 664 0 (spComb 0 case9MRow_664 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_665 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 665 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_665_bind : case9MRow_665 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 665 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_665_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 665 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_665_ok : checkLimbsB 32 4294967296 1009 1919 665 0 (spComb 0 case9MRow_665 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_666 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 666 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_666_bind : case9MRow_666 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 666 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_666_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 666 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_666_ok : checkLimbsB 32 4294967296 1009 1919 666 0 (spComb 0 case9MRow_666 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
