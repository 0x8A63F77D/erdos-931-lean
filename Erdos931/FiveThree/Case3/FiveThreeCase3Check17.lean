module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_619 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_619_bind : case3MRow_619 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_619_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 619 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_619_ok : checkLimbsB 32 4294967296 1009 1649 619 0 (spComb 0 case3MRow_619 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_620 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_620_bind : case3MRow_620 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_620_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 620 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_620_ok : checkLimbsB 32 4294967296 1009 1649 620 0 (spComb 0 case3MRow_620 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_621 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_621_bind : case3MRow_621 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_621_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 621 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_621_ok : checkLimbsB 32 4294967296 1009 1649 621 0 (spComb 0 case3MRow_621 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_622 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_622_bind : case3MRow_622 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_622_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 622 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_622_ok : checkLimbsB 32 4294967296 1009 1649 622 0 (spComb 0 case3MRow_622 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_623 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_623_bind : case3MRow_623 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_623_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 623 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_623_ok : checkLimbsB 32 4294967296 1009 1649 623 0 (spComb 0 case3MRow_623 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_624 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 624 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_624_bind : case3MRow_624 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 624 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_624_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 624 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_624_ok : checkLimbsB 32 4294967296 1009 1649 624 0 (spComb 0 case3MRow_624 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_625 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 625 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_625_bind : case3MRow_625 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 625 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_625_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 625 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_625_ok : checkLimbsB 32 4294967296 1009 1649 625 0 (spComb 0 case3MRow_625 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_626 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 626 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_626_bind : case3MRow_626 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 626 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_626_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 626 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_626_ok : checkLimbsB 32 4294967296 1009 1649 626 0 (spComb 0 case3MRow_626 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_627 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_627_bind : case3MRow_627 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_627_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 627 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_627_ok : checkLimbsB 32 4294967296 1009 1649 627 0 (spComb 0 case3MRow_627 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_628 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_628_bind : case3MRow_628 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_628_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 628 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_628_ok : checkLimbsB 32 4294967296 1009 1649 628 0 (spComb 0 case3MRow_628 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_629 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_629_bind : case3MRow_629 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_629_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 629 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_629_ok : checkLimbsB 32 4294967296 1009 1649 629 0 (spComb 0 case3MRow_629 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_630 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_630_bind : case3MRow_630 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_630_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 630 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_630_ok : checkLimbsB 32 4294967296 1009 1649 630 0 (spComb 0 case3MRow_630 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_631 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_631_bind : case3MRow_631 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_631_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 631 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_631_ok : checkLimbsB 32 4294967296 1009 1649 631 0 (spComb 0 case3MRow_631 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_632 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_632_bind : case3MRow_632 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_632_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 632 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_632_ok : checkLimbsB 32 4294967296 1009 1649 632 0 (spComb 0 case3MRow_632 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_633 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_633_bind : case3MRow_633 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_633_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 633 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_633_ok : checkLimbsB 32 4294967296 1009 1649 633 0 (spComb 0 case3MRow_633 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_634 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_634_bind : case3MRow_634 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_634_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 634 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_634_ok : checkLimbsB 32 4294967296 1009 1649 634 0 (spComb 0 case3MRow_634 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_635 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_635_bind : case3MRow_635 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_635_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 635 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_635_ok : checkLimbsB 32 4294967296 1009 1649 635 0 (spComb 0 case3MRow_635 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_636 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_636_bind : case3MRow_636 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_636_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 636 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_636_ok : checkLimbsB 32 4294967296 1009 1649 636 0 (spComb 0 case3MRow_636 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_637 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_637_bind : case3MRow_637 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_637_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 637 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_637_ok : checkLimbsB 32 4294967296 1009 1649 637 0 (spComb 0 case3MRow_637 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_638 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_638_bind : case3MRow_638 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_638_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 638 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_638_ok : checkLimbsB 32 4294967296 1009 1649 638 0 (spComb 0 case3MRow_638 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_639 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_639_bind : case3MRow_639 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_639_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 639 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_639_ok : checkLimbsB 32 4294967296 1009 1649 639 0 (spComb 0 case3MRow_639 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_640 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_640_bind : case3MRow_640 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_640_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 640 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_640_ok : checkLimbsB 32 4294967296 1009 1649 640 0 (spComb 0 case3MRow_640 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_641 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_641_bind : case3MRow_641 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_641_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 641 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_641_ok : checkLimbsB 32 4294967296 1009 1649 641 0 (spComb 0 case3MRow_641 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_642 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_642_bind : case3MRow_642 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_642_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 642 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_642_ok : checkLimbsB 32 4294967296 1009 1649 642 0 (spComb 0 case3MRow_642 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_643 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_643_bind : case3MRow_643 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_643_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 643 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_643_ok : checkLimbsB 32 4294967296 1009 1649 643 0 (spComb 0 case3MRow_643 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_644 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_644_bind : case3MRow_644 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_644_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 644 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_644_ok : checkLimbsB 32 4294967296 1009 1649 644 0 (spComb 0 case3MRow_644 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_645 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_645_bind : case3MRow_645 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_645_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 645 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_645_ok : checkLimbsB 32 4294967296 1009 1649 645 0 (spComb 0 case3MRow_645 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_646 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_646_bind : case3MRow_646 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_646_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 646 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_646_ok : checkLimbsB 32 4294967296 1009 1649 646 0 (spComb 0 case3MRow_646 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_647 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_647_bind : case3MRow_647 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_647_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 647 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_647_ok : checkLimbsB 32 4294967296 1009 1649 647 0 (spComb 0 case3MRow_647 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_648 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_648_bind : case3MRow_648 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_648_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 648 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_648_ok : checkLimbsB 32 4294967296 1009 1649 648 0 (spComb 0 case3MRow_648 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_649 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 649 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_649_bind : case3MRow_649 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 649 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_649_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 649 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_649_ok : checkLimbsB 32 4294967296 1009 1649 649 0 (spComb 0 case3MRow_649 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_650 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 650 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_650_bind : case3MRow_650 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 650 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_650_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 650 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_650_ok : checkLimbsB 32 4294967296 1009 1649 650 0 (spComb 0 case3MRow_650 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_651 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 651 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_651_bind : case3MRow_651 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 651 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_651_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 651 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_651_ok : checkLimbsB 32 4294967296 1009 1649 651 0 (spComb 0 case3MRow_651 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_652 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 652 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_652_bind : case3MRow_652 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 652 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_652_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 652 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_652_ok : checkLimbsB 32 4294967296 1009 1649 652 0 (spComb 0 case3MRow_652 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_653 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 653 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_653_bind : case3MRow_653 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 653 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_653_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 653 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_653_ok : checkLimbsB 32 4294967296 1009 1649 653 0 (spComb 0 case3MRow_653 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_654 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 654 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_654_bind : case3MRow_654 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 654 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_654_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 654 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_654_ok : checkLimbsB 32 4294967296 1009 1649 654 0 (spComb 0 case3MRow_654 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_655 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 655 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_655_bind : case3MRow_655 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 655 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_655_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 655 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_655_ok : checkLimbsB 32 4294967296 1009 1649 655 0 (spComb 0 case3MRow_655 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_17 : List (List ℕ) := [
  case3MRow_619, case3MRow_620, case3MRow_621, case3MRow_622, case3MRow_623, case3MRow_624, case3MRow_625, case3MRow_626,
  case3MRow_627, case3MRow_628, case3MRow_629, case3MRow_630, case3MRow_631, case3MRow_632, case3MRow_633, case3MRow_634,
  case3MRow_635, case3MRow_636, case3MRow_637, case3MRow_638, case3MRow_639, case3MRow_640, case3MRow_641, case3MRow_642,
  case3MRow_643, case3MRow_644, case3MRow_645, case3MRow_646, case3MRow_647, case3MRow_648, case3MRow_649, case3MRow_650,
  case3MRow_651, case3MRow_652, case3MRow_653, case3MRow_654, case3MRow_655
]
theorem case3MRows_17_len : case3MRows_17.length = 37 := by simp only [case3MRows_17, List.length_cons, List.length_nil]

theorem case3NBound_c17 (i : ℕ) (h1 : 619 ≤ i) (h2 : i < 656) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 637
    (Packed53.rangeSplit 628
      (Packed53.rangeSplit 623
        (Packed53.rangeSplit 621
          (Packed53.rangeSplit 620
            (Packed53.rangeOne case3NBound_619_ok)
            (Packed53.rangeOne case3NBound_620_ok))
          (Packed53.rangeSplit 622
            (Packed53.rangeOne case3NBound_621_ok)
            (Packed53.rangeOne case3NBound_622_ok)))
        (Packed53.rangeSplit 625
          (Packed53.rangeSplit 624
            (Packed53.rangeOne case3NBound_623_ok)
            (Packed53.rangeOne case3NBound_624_ok))
          (Packed53.rangeSplit 626
            (Packed53.rangeOne case3NBound_625_ok)
            (Packed53.rangeSplit 627
              (Packed53.rangeOne case3NBound_626_ok)
              (Packed53.rangeOne case3NBound_627_ok)))))
      (Packed53.rangeSplit 632
        (Packed53.rangeSplit 630
          (Packed53.rangeSplit 629
            (Packed53.rangeOne case3NBound_628_ok)
            (Packed53.rangeOne case3NBound_629_ok))
          (Packed53.rangeSplit 631
            (Packed53.rangeOne case3NBound_630_ok)
            (Packed53.rangeOne case3NBound_631_ok)))
        (Packed53.rangeSplit 634
          (Packed53.rangeSplit 633
            (Packed53.rangeOne case3NBound_632_ok)
            (Packed53.rangeOne case3NBound_633_ok))
          (Packed53.rangeSplit 635
            (Packed53.rangeOne case3NBound_634_ok)
            (Packed53.rangeSplit 636
              (Packed53.rangeOne case3NBound_635_ok)
              (Packed53.rangeOne case3NBound_636_ok))))))
    (Packed53.rangeSplit 646
      (Packed53.rangeSplit 641
        (Packed53.rangeSplit 639
          (Packed53.rangeSplit 638
            (Packed53.rangeOne case3NBound_637_ok)
            (Packed53.rangeOne case3NBound_638_ok))
          (Packed53.rangeSplit 640
            (Packed53.rangeOne case3NBound_639_ok)
            (Packed53.rangeOne case3NBound_640_ok)))
        (Packed53.rangeSplit 643
          (Packed53.rangeSplit 642
            (Packed53.rangeOne case3NBound_641_ok)
            (Packed53.rangeOne case3NBound_642_ok))
          (Packed53.rangeSplit 644
            (Packed53.rangeOne case3NBound_643_ok)
            (Packed53.rangeSplit 645
              (Packed53.rangeOne case3NBound_644_ok)
              (Packed53.rangeOne case3NBound_645_ok)))))
      (Packed53.rangeSplit 651
        (Packed53.rangeSplit 648
          (Packed53.rangeSplit 647
            (Packed53.rangeOne case3NBound_646_ok)
            (Packed53.rangeOne case3NBound_647_ok))
          (Packed53.rangeSplit 649
            (Packed53.rangeOne case3NBound_648_ok)
            (Packed53.rangeSplit 650
              (Packed53.rangeOne case3NBound_649_ok)
              (Packed53.rangeOne case3NBound_650_ok))))
        (Packed53.rangeSplit 653
          (Packed53.rangeSplit 652
            (Packed53.rangeOne case3NBound_651_ok)
            (Packed53.rangeOne case3NBound_652_ok))
          (Packed53.rangeSplit 654
            (Packed53.rangeOne case3NBound_653_ok)
            (Packed53.rangeSplit 655
              (Packed53.rangeOne case3NBound_654_ok)
              (Packed53.rangeOne case3NBound_655_ok)))))))

theorem case3MRow_bind_c17 (i : ℕ) (h1 : 619 ≤ i) (h2 : i < 656) :
    case3MRows_17.getD (i - 619) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 637
    (Packed53.rangeSplit 628
      (Packed53.rangeSplit 623
        (Packed53.rangeSplit 621
          (Packed53.rangeSplit 620
            (Packed53.rangeOne case3MRow_619_bind)
            (Packed53.rangeOne case3MRow_620_bind))
          (Packed53.rangeSplit 622
            (Packed53.rangeOne case3MRow_621_bind)
            (Packed53.rangeOne case3MRow_622_bind)))
        (Packed53.rangeSplit 625
          (Packed53.rangeSplit 624
            (Packed53.rangeOne case3MRow_623_bind)
            (Packed53.rangeOne case3MRow_624_bind))
          (Packed53.rangeSplit 626
            (Packed53.rangeOne case3MRow_625_bind)
            (Packed53.rangeSplit 627
              (Packed53.rangeOne case3MRow_626_bind)
              (Packed53.rangeOne case3MRow_627_bind)))))
      (Packed53.rangeSplit 632
        (Packed53.rangeSplit 630
          (Packed53.rangeSplit 629
            (Packed53.rangeOne case3MRow_628_bind)
            (Packed53.rangeOne case3MRow_629_bind))
          (Packed53.rangeSplit 631
            (Packed53.rangeOne case3MRow_630_bind)
            (Packed53.rangeOne case3MRow_631_bind)))
        (Packed53.rangeSplit 634
          (Packed53.rangeSplit 633
            (Packed53.rangeOne case3MRow_632_bind)
            (Packed53.rangeOne case3MRow_633_bind))
          (Packed53.rangeSplit 635
            (Packed53.rangeOne case3MRow_634_bind)
            (Packed53.rangeSplit 636
              (Packed53.rangeOne case3MRow_635_bind)
              (Packed53.rangeOne case3MRow_636_bind))))))
    (Packed53.rangeSplit 646
      (Packed53.rangeSplit 641
        (Packed53.rangeSplit 639
          (Packed53.rangeSplit 638
            (Packed53.rangeOne case3MRow_637_bind)
            (Packed53.rangeOne case3MRow_638_bind))
          (Packed53.rangeSplit 640
            (Packed53.rangeOne case3MRow_639_bind)
            (Packed53.rangeOne case3MRow_640_bind)))
        (Packed53.rangeSplit 643
          (Packed53.rangeSplit 642
            (Packed53.rangeOne case3MRow_641_bind)
            (Packed53.rangeOne case3MRow_642_bind))
          (Packed53.rangeSplit 644
            (Packed53.rangeOne case3MRow_643_bind)
            (Packed53.rangeSplit 645
              (Packed53.rangeOne case3MRow_644_bind)
              (Packed53.rangeOne case3MRow_645_bind)))))
      (Packed53.rangeSplit 651
        (Packed53.rangeSplit 648
          (Packed53.rangeSplit 647
            (Packed53.rangeOne case3MRow_646_bind)
            (Packed53.rangeOne case3MRow_647_bind))
          (Packed53.rangeSplit 649
            (Packed53.rangeOne case3MRow_648_bind)
            (Packed53.rangeSplit 650
              (Packed53.rangeOne case3MRow_649_bind)
              (Packed53.rangeOne case3MRow_650_bind))))
        (Packed53.rangeSplit 653
          (Packed53.rangeSplit 652
            (Packed53.rangeOne case3MRow_651_bind)
            (Packed53.rangeOne case3MRow_652_bind))
          (Packed53.rangeSplit 654
            (Packed53.rangeOne case3MRow_653_bind)
            (Packed53.rangeSplit 655
              (Packed53.rangeOne case3MRow_654_bind)
              (Packed53.rangeOne case3MRow_655_bind)))))))

theorem case3Row_ok_c17 (i : ℕ) (h1 : 619 ≤ i) (h2 : i < 656) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_17.getD (i - 619) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 637
    (Packed53.rangeSplit 628
      (Packed53.rangeSplit 623
        (Packed53.rangeSplit 621
          (Packed53.rangeSplit 620
            (Packed53.rangeOne case3Row_619_ok)
            (Packed53.rangeOne case3Row_620_ok))
          (Packed53.rangeSplit 622
            (Packed53.rangeOne case3Row_621_ok)
            (Packed53.rangeOne case3Row_622_ok)))
        (Packed53.rangeSplit 625
          (Packed53.rangeSplit 624
            (Packed53.rangeOne case3Row_623_ok)
            (Packed53.rangeOne case3Row_624_ok))
          (Packed53.rangeSplit 626
            (Packed53.rangeOne case3Row_625_ok)
            (Packed53.rangeSplit 627
              (Packed53.rangeOne case3Row_626_ok)
              (Packed53.rangeOne case3Row_627_ok)))))
      (Packed53.rangeSplit 632
        (Packed53.rangeSplit 630
          (Packed53.rangeSplit 629
            (Packed53.rangeOne case3Row_628_ok)
            (Packed53.rangeOne case3Row_629_ok))
          (Packed53.rangeSplit 631
            (Packed53.rangeOne case3Row_630_ok)
            (Packed53.rangeOne case3Row_631_ok)))
        (Packed53.rangeSplit 634
          (Packed53.rangeSplit 633
            (Packed53.rangeOne case3Row_632_ok)
            (Packed53.rangeOne case3Row_633_ok))
          (Packed53.rangeSplit 635
            (Packed53.rangeOne case3Row_634_ok)
            (Packed53.rangeSplit 636
              (Packed53.rangeOne case3Row_635_ok)
              (Packed53.rangeOne case3Row_636_ok))))))
    (Packed53.rangeSplit 646
      (Packed53.rangeSplit 641
        (Packed53.rangeSplit 639
          (Packed53.rangeSplit 638
            (Packed53.rangeOne case3Row_637_ok)
            (Packed53.rangeOne case3Row_638_ok))
          (Packed53.rangeSplit 640
            (Packed53.rangeOne case3Row_639_ok)
            (Packed53.rangeOne case3Row_640_ok)))
        (Packed53.rangeSplit 643
          (Packed53.rangeSplit 642
            (Packed53.rangeOne case3Row_641_ok)
            (Packed53.rangeOne case3Row_642_ok))
          (Packed53.rangeSplit 644
            (Packed53.rangeOne case3Row_643_ok)
            (Packed53.rangeSplit 645
              (Packed53.rangeOne case3Row_644_ok)
              (Packed53.rangeOne case3Row_645_ok)))))
      (Packed53.rangeSplit 651
        (Packed53.rangeSplit 648
          (Packed53.rangeSplit 647
            (Packed53.rangeOne case3Row_646_ok)
            (Packed53.rangeOne case3Row_647_ok))
          (Packed53.rangeSplit 649
            (Packed53.rangeOne case3Row_648_ok)
            (Packed53.rangeSplit 650
              (Packed53.rangeOne case3Row_649_ok)
              (Packed53.rangeOne case3Row_650_ok))))
        (Packed53.rangeSplit 653
          (Packed53.rangeSplit 652
            (Packed53.rangeOne case3Row_651_ok)
            (Packed53.rangeOne case3Row_652_ok))
          (Packed53.rangeSplit 654
            (Packed53.rangeOne case3Row_653_ok)
            (Packed53.rangeSplit 655
              (Packed53.rangeOne case3Row_654_ok)
              (Packed53.rangeOne case3Row_655_ok)))))))

end Conjectures.Erdos.P931
