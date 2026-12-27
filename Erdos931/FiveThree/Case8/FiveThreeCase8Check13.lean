module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case8.FiveThreeCase8NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case8MRow_628 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_628_bind : case8MRow_628 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_628_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 628 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_628_ok : checkLimbsB 32 4294967296 1009 1286 628 0 (spComb 0 case8MRow_628 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_629 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_629_bind : case8MRow_629 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_629_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 629 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_629_ok : checkLimbsB 32 4294967296 1009 1286 629 0 (spComb 0 case8MRow_629 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_630 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_630_bind : case8MRow_630 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_630_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 630 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_630_ok : checkLimbsB 32 4294967296 1009 1286 630 0 (spComb 0 case8MRow_630 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_631 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_631_bind : case8MRow_631 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_631_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 631 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_631_ok : checkLimbsB 32 4294967296 1009 1286 631 0 (spComb 0 case8MRow_631 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_632 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_632_bind : case8MRow_632 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_632_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 632 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_632_ok : checkLimbsB 32 4294967296 1009 1286 632 0 (spComb 0 case8MRow_632 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_633 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_633_bind : case8MRow_633 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_633_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 633 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_633_ok : checkLimbsB 32 4294967296 1009 1286 633 0 (spComb 0 case8MRow_633 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_634 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_634_bind : case8MRow_634 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_634_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 634 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_634_ok : checkLimbsB 32 4294967296 1009 1286 634 0 (spComb 0 case8MRow_634 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_635 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_635_bind : case8MRow_635 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_635_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 635 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_635_ok : checkLimbsB 32 4294967296 1009 1286 635 0 (spComb 0 case8MRow_635 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_636 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_636_bind : case8MRow_636 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_636_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 636 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_636_ok : checkLimbsB 32 4294967296 1009 1286 636 0 (spComb 0 case8MRow_636 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_637 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_637_bind : case8MRow_637 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_637_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 637 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_637_ok : checkLimbsB 32 4294967296 1009 1286 637 0 (spComb 0 case8MRow_637 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_638 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_638_bind : case8MRow_638 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_638_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 638 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_638_ok : checkLimbsB 32 4294967296 1009 1286 638 0 (spComb 0 case8MRow_638 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_639 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_639_bind : case8MRow_639 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_639_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 639 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_639_ok : checkLimbsB 32 4294967296 1009 1286 639 0 (spComb 0 case8MRow_639 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_640 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_640_bind : case8MRow_640 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_640_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 640 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_640_ok : checkLimbsB 32 4294967296 1009 1286 640 0 (spComb 0 case8MRow_640 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_641 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_641_bind : case8MRow_641 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_641_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 641 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_641_ok : checkLimbsB 32 4294967296 1009 1286 641 0 (spComb 0 case8MRow_641 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_642 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_642_bind : case8MRow_642 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_642_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 642 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_642_ok : checkLimbsB 32 4294967296 1009 1286 642 0 (spComb 0 case8MRow_642 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_643 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_643_bind : case8MRow_643 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_643_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 643 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_643_ok : checkLimbsB 32 4294967296 1009 1286 643 0 (spComb 0 case8MRow_643 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_644 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_644_bind : case8MRow_644 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_644_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 644 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_644_ok : checkLimbsB 32 4294967296 1009 1286 644 0 (spComb 0 case8MRow_644 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_645 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_645_bind : case8MRow_645 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_645_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 645 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_645_ok : checkLimbsB 32 4294967296 1009 1286 645 0 (spComb 0 case8MRow_645 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_646 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_646_bind : case8MRow_646 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_646_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 646 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_646_ok : checkLimbsB 32 4294967296 1009 1286 646 0 (spComb 0 case8MRow_646 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_647 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_647_bind : case8MRow_647 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_647_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 647 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_647_ok : checkLimbsB 32 4294967296 1009 1286 647 0 (spComb 0 case8MRow_647 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_648 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_648_bind : case8MRow_648 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_648_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 648 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_648_ok : checkLimbsB 32 4294967296 1009 1286 648 0 (spComb 0 case8MRow_648 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_649 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 649 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_649_bind : case8MRow_649 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 649 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_649_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 649 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_649_ok : checkLimbsB 32 4294967296 1009 1286 649 0 (spComb 0 case8MRow_649 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_650 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 650 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_650_bind : case8MRow_650 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 650 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_650_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 650 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_650_ok : checkLimbsB 32 4294967296 1009 1286 650 0 (spComb 0 case8MRow_650 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_651 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 651 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_651_bind : case8MRow_651 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 651 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_651_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 651 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_651_ok : checkLimbsB 32 4294967296 1009 1286 651 0 (spComb 0 case8MRow_651 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_652 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 652 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_652_bind : case8MRow_652 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 652 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_652_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 652 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_652_ok : checkLimbsB 32 4294967296 1009 1286 652 0 (spComb 0 case8MRow_652 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_653 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 653 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_653_bind : case8MRow_653 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 653 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_653_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 653 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_653_ok : checkLimbsB 32 4294967296 1009 1286 653 0 (spComb 0 case8MRow_653 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_654 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 654 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_654_bind : case8MRow_654 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 654 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_654_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 654 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_654_ok : checkLimbsB 32 4294967296 1009 1286 654 0 (spComb 0 case8MRow_654 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_655 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 655 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_655_bind : case8MRow_655 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 655 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_655_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 655 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_655_ok : checkLimbsB 32 4294967296 1009 1286 655 0 (spComb 0 case8MRow_655 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_656 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 656 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_656_bind : case8MRow_656 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 656 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_656_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 656 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_656_ok : checkLimbsB 32 4294967296 1009 1286 656 0 (spComb 0 case8MRow_656 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_657 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 657 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_657_bind : case8MRow_657 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 657 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_657_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 657 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_657_ok : checkLimbsB 32 4294967296 1009 1286 657 0 (spComb 0 case8MRow_657 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_658 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 658 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_658_bind : case8MRow_658 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 658 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_658_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 658 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_658_ok : checkLimbsB 32 4294967296 1009 1286 658 0 (spComb 0 case8MRow_658 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_659 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 659 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_659_bind : case8MRow_659 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 659 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_659_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 659 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_659_ok : checkLimbsB 32 4294967296 1009 1286 659 0 (spComb 0 case8MRow_659 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_660 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 660 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_660_bind : case8MRow_660 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 660 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_660_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 660 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_660_ok : checkLimbsB 32 4294967296 1009 1286 660 0 (spComb 0 case8MRow_660 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_661 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 661 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_661_bind : case8MRow_661 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 661 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_661_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 661 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_661_ok : checkLimbsB 32 4294967296 1009 1286 661 0 (spComb 0 case8MRow_661 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_662 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_662_bind : case8MRow_662 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_662_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 662 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_662_ok : checkLimbsB 32 4294967296 1009 1286 662 0 (spComb 0 case8MRow_662 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_663 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_663_bind : case8MRow_663 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_663_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 663 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_663_ok : checkLimbsB 32 4294967296 1009 1286 663 0 (spComb 0 case8MRow_663 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_664 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 664 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_664_bind : case8MRow_664 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 664 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_664_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 664 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_664_ok : checkLimbsB 32 4294967296 1009 1286 664 0 (spComb 0 case8MRow_664 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_665 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 665 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_665_bind : case8MRow_665 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 665 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_665_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 665 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_665_ok : checkLimbsB 32 4294967296 1009 1286 665 0 (spComb 0 case8MRow_665 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_666 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 666 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_666_bind : case8MRow_666 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 666 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_666_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 666 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_666_ok : checkLimbsB 32 4294967296 1009 1286 666 0 (spComb 0 case8MRow_666 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_667 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 667 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_667_bind : case8MRow_667 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 667 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_667_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 667 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_667_ok : checkLimbsB 32 4294967296 1009 1286 667 0 (spComb 0 case8MRow_667 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_668 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 668 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_668_bind : case8MRow_668 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 668 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_668_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 668 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_668_ok : checkLimbsB 32 4294967296 1009 1286 668 0 (spComb 0 case8MRow_668 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_669 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 669 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_669_bind : case8MRow_669 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 669 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_669_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 669 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_669_ok : checkLimbsB 32 4294967296 1009 1286 669 0 (spComb 0 case8MRow_669 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_670 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 670 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_670_bind : case8MRow_670 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 670 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_670_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 670 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_670_ok : checkLimbsB 32 4294967296 1009 1286 670 0 (spComb 0 case8MRow_670 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_671 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 671 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_671_bind : case8MRow_671 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 671 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_671_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 671 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_671_ok : checkLimbsB 32 4294967296 1009 1286 671 0 (spComb 0 case8MRow_671 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_672 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 672 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_672_bind : case8MRow_672 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 672 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_672_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 672 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_672_ok : checkLimbsB 32 4294967296 1009 1286 672 0 (spComb 0 case8MRow_672 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_673 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 673 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_673_bind : case8MRow_673 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 673 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_673_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 673 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_673_ok : checkLimbsB 32 4294967296 1009 1286 673 0 (spComb 0 case8MRow_673 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_674 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 674 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_674_bind : case8MRow_674 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 674 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_674_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 674 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_674_ok : checkLimbsB 32 4294967296 1009 1286 674 0 (spComb 0 case8MRow_674 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_675 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 675 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_675_bind : case8MRow_675 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 675 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_675_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 675 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_675_ok : checkLimbsB 32 4294967296 1009 1286 675 0 (spComb 0 case8MRow_675 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRows_13 : List (List ℕ) := [
  case8MRow_628, case8MRow_629, case8MRow_630, case8MRow_631, case8MRow_632, case8MRow_633, case8MRow_634, case8MRow_635,
  case8MRow_636, case8MRow_637, case8MRow_638, case8MRow_639, case8MRow_640, case8MRow_641, case8MRow_642, case8MRow_643,
  case8MRow_644, case8MRow_645, case8MRow_646, case8MRow_647, case8MRow_648, case8MRow_649, case8MRow_650, case8MRow_651,
  case8MRow_652, case8MRow_653, case8MRow_654, case8MRow_655, case8MRow_656, case8MRow_657, case8MRow_658, case8MRow_659,
  case8MRow_660, case8MRow_661, case8MRow_662, case8MRow_663, case8MRow_664, case8MRow_665, case8MRow_666, case8MRow_667,
  case8MRow_668, case8MRow_669, case8MRow_670, case8MRow_671, case8MRow_672, case8MRow_673, case8MRow_674, case8MRow_675
]
theorem case8MRows_13_len : case8MRows_13.length = 48 := by simp only [case8MRows_13, List.length_cons, List.length_nil]

theorem case8NBound_c13 (i : ℕ) (h1 : 628 ≤ i) (h2 : i < 676) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 652
    (Packed53.rangeSplit 640
      (Packed53.rangeSplit 634
        (Packed53.rangeSplit 631
          (Packed53.rangeSplit 629
            (Packed53.rangeOne case8NBound_628_ok)
            (Packed53.rangeSplit 630
              (Packed53.rangeOne case8NBound_629_ok)
              (Packed53.rangeOne case8NBound_630_ok)))
          (Packed53.rangeSplit 632
            (Packed53.rangeOne case8NBound_631_ok)
            (Packed53.rangeSplit 633
              (Packed53.rangeOne case8NBound_632_ok)
              (Packed53.rangeOne case8NBound_633_ok))))
        (Packed53.rangeSplit 637
          (Packed53.rangeSplit 635
            (Packed53.rangeOne case8NBound_634_ok)
            (Packed53.rangeSplit 636
              (Packed53.rangeOne case8NBound_635_ok)
              (Packed53.rangeOne case8NBound_636_ok)))
          (Packed53.rangeSplit 638
            (Packed53.rangeOne case8NBound_637_ok)
            (Packed53.rangeSplit 639
              (Packed53.rangeOne case8NBound_638_ok)
              (Packed53.rangeOne case8NBound_639_ok)))))
      (Packed53.rangeSplit 646
        (Packed53.rangeSplit 643
          (Packed53.rangeSplit 641
            (Packed53.rangeOne case8NBound_640_ok)
            (Packed53.rangeSplit 642
              (Packed53.rangeOne case8NBound_641_ok)
              (Packed53.rangeOne case8NBound_642_ok)))
          (Packed53.rangeSplit 644
            (Packed53.rangeOne case8NBound_643_ok)
            (Packed53.rangeSplit 645
              (Packed53.rangeOne case8NBound_644_ok)
              (Packed53.rangeOne case8NBound_645_ok))))
        (Packed53.rangeSplit 649
          (Packed53.rangeSplit 647
            (Packed53.rangeOne case8NBound_646_ok)
            (Packed53.rangeSplit 648
              (Packed53.rangeOne case8NBound_647_ok)
              (Packed53.rangeOne case8NBound_648_ok)))
          (Packed53.rangeSplit 650
            (Packed53.rangeOne case8NBound_649_ok)
            (Packed53.rangeSplit 651
              (Packed53.rangeOne case8NBound_650_ok)
              (Packed53.rangeOne case8NBound_651_ok))))))
    (Packed53.rangeSplit 664
      (Packed53.rangeSplit 658
        (Packed53.rangeSplit 655
          (Packed53.rangeSplit 653
            (Packed53.rangeOne case8NBound_652_ok)
            (Packed53.rangeSplit 654
              (Packed53.rangeOne case8NBound_653_ok)
              (Packed53.rangeOne case8NBound_654_ok)))
          (Packed53.rangeSplit 656
            (Packed53.rangeOne case8NBound_655_ok)
            (Packed53.rangeSplit 657
              (Packed53.rangeOne case8NBound_656_ok)
              (Packed53.rangeOne case8NBound_657_ok))))
        (Packed53.rangeSplit 661
          (Packed53.rangeSplit 659
            (Packed53.rangeOne case8NBound_658_ok)
            (Packed53.rangeSplit 660
              (Packed53.rangeOne case8NBound_659_ok)
              (Packed53.rangeOne case8NBound_660_ok)))
          (Packed53.rangeSplit 662
            (Packed53.rangeOne case8NBound_661_ok)
            (Packed53.rangeSplit 663
              (Packed53.rangeOne case8NBound_662_ok)
              (Packed53.rangeOne case8NBound_663_ok)))))
      (Packed53.rangeSplit 670
        (Packed53.rangeSplit 667
          (Packed53.rangeSplit 665
            (Packed53.rangeOne case8NBound_664_ok)
            (Packed53.rangeSplit 666
              (Packed53.rangeOne case8NBound_665_ok)
              (Packed53.rangeOne case8NBound_666_ok)))
          (Packed53.rangeSplit 668
            (Packed53.rangeOne case8NBound_667_ok)
            (Packed53.rangeSplit 669
              (Packed53.rangeOne case8NBound_668_ok)
              (Packed53.rangeOne case8NBound_669_ok))))
        (Packed53.rangeSplit 673
          (Packed53.rangeSplit 671
            (Packed53.rangeOne case8NBound_670_ok)
            (Packed53.rangeSplit 672
              (Packed53.rangeOne case8NBound_671_ok)
              (Packed53.rangeOne case8NBound_672_ok)))
          (Packed53.rangeSplit 674
            (Packed53.rangeOne case8NBound_673_ok)
            (Packed53.rangeSplit 675
              (Packed53.rangeOne case8NBound_674_ok)
              (Packed53.rangeOne case8NBound_675_ok)))))))

theorem case8MRow_bind_c13 (i : ℕ) (h1 : 628 ≤ i) (h2 : i < 676) :
    case8MRows_13.getD (i - 628) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 652
    (Packed53.rangeSplit 640
      (Packed53.rangeSplit 634
        (Packed53.rangeSplit 631
          (Packed53.rangeSplit 629
            (Packed53.rangeOne case8MRow_628_bind)
            (Packed53.rangeSplit 630
              (Packed53.rangeOne case8MRow_629_bind)
              (Packed53.rangeOne case8MRow_630_bind)))
          (Packed53.rangeSplit 632
            (Packed53.rangeOne case8MRow_631_bind)
            (Packed53.rangeSplit 633
              (Packed53.rangeOne case8MRow_632_bind)
              (Packed53.rangeOne case8MRow_633_bind))))
        (Packed53.rangeSplit 637
          (Packed53.rangeSplit 635
            (Packed53.rangeOne case8MRow_634_bind)
            (Packed53.rangeSplit 636
              (Packed53.rangeOne case8MRow_635_bind)
              (Packed53.rangeOne case8MRow_636_bind)))
          (Packed53.rangeSplit 638
            (Packed53.rangeOne case8MRow_637_bind)
            (Packed53.rangeSplit 639
              (Packed53.rangeOne case8MRow_638_bind)
              (Packed53.rangeOne case8MRow_639_bind)))))
      (Packed53.rangeSplit 646
        (Packed53.rangeSplit 643
          (Packed53.rangeSplit 641
            (Packed53.rangeOne case8MRow_640_bind)
            (Packed53.rangeSplit 642
              (Packed53.rangeOne case8MRow_641_bind)
              (Packed53.rangeOne case8MRow_642_bind)))
          (Packed53.rangeSplit 644
            (Packed53.rangeOne case8MRow_643_bind)
            (Packed53.rangeSplit 645
              (Packed53.rangeOne case8MRow_644_bind)
              (Packed53.rangeOne case8MRow_645_bind))))
        (Packed53.rangeSplit 649
          (Packed53.rangeSplit 647
            (Packed53.rangeOne case8MRow_646_bind)
            (Packed53.rangeSplit 648
              (Packed53.rangeOne case8MRow_647_bind)
              (Packed53.rangeOne case8MRow_648_bind)))
          (Packed53.rangeSplit 650
            (Packed53.rangeOne case8MRow_649_bind)
            (Packed53.rangeSplit 651
              (Packed53.rangeOne case8MRow_650_bind)
              (Packed53.rangeOne case8MRow_651_bind))))))
    (Packed53.rangeSplit 664
      (Packed53.rangeSplit 658
        (Packed53.rangeSplit 655
          (Packed53.rangeSplit 653
            (Packed53.rangeOne case8MRow_652_bind)
            (Packed53.rangeSplit 654
              (Packed53.rangeOne case8MRow_653_bind)
              (Packed53.rangeOne case8MRow_654_bind)))
          (Packed53.rangeSplit 656
            (Packed53.rangeOne case8MRow_655_bind)
            (Packed53.rangeSplit 657
              (Packed53.rangeOne case8MRow_656_bind)
              (Packed53.rangeOne case8MRow_657_bind))))
        (Packed53.rangeSplit 661
          (Packed53.rangeSplit 659
            (Packed53.rangeOne case8MRow_658_bind)
            (Packed53.rangeSplit 660
              (Packed53.rangeOne case8MRow_659_bind)
              (Packed53.rangeOne case8MRow_660_bind)))
          (Packed53.rangeSplit 662
            (Packed53.rangeOne case8MRow_661_bind)
            (Packed53.rangeSplit 663
              (Packed53.rangeOne case8MRow_662_bind)
              (Packed53.rangeOne case8MRow_663_bind)))))
      (Packed53.rangeSplit 670
        (Packed53.rangeSplit 667
          (Packed53.rangeSplit 665
            (Packed53.rangeOne case8MRow_664_bind)
            (Packed53.rangeSplit 666
              (Packed53.rangeOne case8MRow_665_bind)
              (Packed53.rangeOne case8MRow_666_bind)))
          (Packed53.rangeSplit 668
            (Packed53.rangeOne case8MRow_667_bind)
            (Packed53.rangeSplit 669
              (Packed53.rangeOne case8MRow_668_bind)
              (Packed53.rangeOne case8MRow_669_bind))))
        (Packed53.rangeSplit 673
          (Packed53.rangeSplit 671
            (Packed53.rangeOne case8MRow_670_bind)
            (Packed53.rangeSplit 672
              (Packed53.rangeOne case8MRow_671_bind)
              (Packed53.rangeOne case8MRow_672_bind)))
          (Packed53.rangeSplit 674
            (Packed53.rangeOne case8MRow_673_bind)
            (Packed53.rangeSplit 675
              (Packed53.rangeOne case8MRow_674_bind)
              (Packed53.rangeOne case8MRow_675_bind)))))))

theorem case8Row_ok_c13 (i : ℕ) (h1 : 628 ≤ i) (h2 : i < 676) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MRows_13.getD (i - 628) []) case8NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 652
    (Packed53.rangeSplit 640
      (Packed53.rangeSplit 634
        (Packed53.rangeSplit 631
          (Packed53.rangeSplit 629
            (Packed53.rangeOne case8Row_628_ok)
            (Packed53.rangeSplit 630
              (Packed53.rangeOne case8Row_629_ok)
              (Packed53.rangeOne case8Row_630_ok)))
          (Packed53.rangeSplit 632
            (Packed53.rangeOne case8Row_631_ok)
            (Packed53.rangeSplit 633
              (Packed53.rangeOne case8Row_632_ok)
              (Packed53.rangeOne case8Row_633_ok))))
        (Packed53.rangeSplit 637
          (Packed53.rangeSplit 635
            (Packed53.rangeOne case8Row_634_ok)
            (Packed53.rangeSplit 636
              (Packed53.rangeOne case8Row_635_ok)
              (Packed53.rangeOne case8Row_636_ok)))
          (Packed53.rangeSplit 638
            (Packed53.rangeOne case8Row_637_ok)
            (Packed53.rangeSplit 639
              (Packed53.rangeOne case8Row_638_ok)
              (Packed53.rangeOne case8Row_639_ok)))))
      (Packed53.rangeSplit 646
        (Packed53.rangeSplit 643
          (Packed53.rangeSplit 641
            (Packed53.rangeOne case8Row_640_ok)
            (Packed53.rangeSplit 642
              (Packed53.rangeOne case8Row_641_ok)
              (Packed53.rangeOne case8Row_642_ok)))
          (Packed53.rangeSplit 644
            (Packed53.rangeOne case8Row_643_ok)
            (Packed53.rangeSplit 645
              (Packed53.rangeOne case8Row_644_ok)
              (Packed53.rangeOne case8Row_645_ok))))
        (Packed53.rangeSplit 649
          (Packed53.rangeSplit 647
            (Packed53.rangeOne case8Row_646_ok)
            (Packed53.rangeSplit 648
              (Packed53.rangeOne case8Row_647_ok)
              (Packed53.rangeOne case8Row_648_ok)))
          (Packed53.rangeSplit 650
            (Packed53.rangeOne case8Row_649_ok)
            (Packed53.rangeSplit 651
              (Packed53.rangeOne case8Row_650_ok)
              (Packed53.rangeOne case8Row_651_ok))))))
    (Packed53.rangeSplit 664
      (Packed53.rangeSplit 658
        (Packed53.rangeSplit 655
          (Packed53.rangeSplit 653
            (Packed53.rangeOne case8Row_652_ok)
            (Packed53.rangeSplit 654
              (Packed53.rangeOne case8Row_653_ok)
              (Packed53.rangeOne case8Row_654_ok)))
          (Packed53.rangeSplit 656
            (Packed53.rangeOne case8Row_655_ok)
            (Packed53.rangeSplit 657
              (Packed53.rangeOne case8Row_656_ok)
              (Packed53.rangeOne case8Row_657_ok))))
        (Packed53.rangeSplit 661
          (Packed53.rangeSplit 659
            (Packed53.rangeOne case8Row_658_ok)
            (Packed53.rangeSplit 660
              (Packed53.rangeOne case8Row_659_ok)
              (Packed53.rangeOne case8Row_660_ok)))
          (Packed53.rangeSplit 662
            (Packed53.rangeOne case8Row_661_ok)
            (Packed53.rangeSplit 663
              (Packed53.rangeOne case8Row_662_ok)
              (Packed53.rangeOne case8Row_663_ok)))))
      (Packed53.rangeSplit 670
        (Packed53.rangeSplit 667
          (Packed53.rangeSplit 665
            (Packed53.rangeOne case8Row_664_ok)
            (Packed53.rangeSplit 666
              (Packed53.rangeOne case8Row_665_ok)
              (Packed53.rangeOne case8Row_666_ok)))
          (Packed53.rangeSplit 668
            (Packed53.rangeOne case8Row_667_ok)
            (Packed53.rangeSplit 669
              (Packed53.rangeOne case8Row_668_ok)
              (Packed53.rangeOne case8Row_669_ok))))
        (Packed53.rangeSplit 673
          (Packed53.rangeSplit 671
            (Packed53.rangeOne case8Row_670_ok)
            (Packed53.rangeSplit 672
              (Packed53.rangeOne case8Row_671_ok)
              (Packed53.rangeOne case8Row_672_ok)))
          (Packed53.rangeSplit 674
            (Packed53.rangeOne case8Row_673_ok)
            (Packed53.rangeSplit 675
              (Packed53.rangeOne case8Row_674_ok)
              (Packed53.rangeOne case8Row_675_ok)))))))

end Conjectures.Erdos.P931
