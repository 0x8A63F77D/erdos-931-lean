module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_628 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_628_bind : case6MRow_628 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_628_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 628 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_628_ok : checkLimbsB 32 4294967296 1009 1601 628 0 (spComb 0 case6MRow_628 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_629 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_629_bind : case6MRow_629 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_629_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 629 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_629_ok : checkLimbsB 32 4294967296 1009 1601 629 0 (spComb 0 case6MRow_629 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_630 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_630_bind : case6MRow_630 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_630_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 630 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_630_ok : checkLimbsB 32 4294967296 1009 1601 630 0 (spComb 0 case6MRow_630 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_631 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_631_bind : case6MRow_631 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_631_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 631 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_631_ok : checkLimbsB 32 4294967296 1009 1601 631 0 (spComb 0 case6MRow_631 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_632 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_632_bind : case6MRow_632 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_632_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 632 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_632_ok : checkLimbsB 32 4294967296 1009 1601 632 0 (spComb 0 case6MRow_632 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_633 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_633_bind : case6MRow_633 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_633_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 633 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_633_ok : checkLimbsB 32 4294967296 1009 1601 633 0 (spComb 0 case6MRow_633 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_634 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_634_bind : case6MRow_634 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_634_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 634 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_634_ok : checkLimbsB 32 4294967296 1009 1601 634 0 (spComb 0 case6MRow_634 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_635 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_635_bind : case6MRow_635 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_635_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 635 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_635_ok : checkLimbsB 32 4294967296 1009 1601 635 0 (spComb 0 case6MRow_635 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_636 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_636_bind : case6MRow_636 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_636_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 636 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_636_ok : checkLimbsB 32 4294967296 1009 1601 636 0 (spComb 0 case6MRow_636 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_637 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_637_bind : case6MRow_637 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_637_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 637 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_637_ok : checkLimbsB 32 4294967296 1009 1601 637 0 (spComb 0 case6MRow_637 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_638 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_638_bind : case6MRow_638 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_638_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 638 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_638_ok : checkLimbsB 32 4294967296 1009 1601 638 0 (spComb 0 case6MRow_638 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_639 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_639_bind : case6MRow_639 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_639_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 639 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_639_ok : checkLimbsB 32 4294967296 1009 1601 639 0 (spComb 0 case6MRow_639 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_640 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_640_bind : case6MRow_640 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_640_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 640 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_640_ok : checkLimbsB 32 4294967296 1009 1601 640 0 (spComb 0 case6MRow_640 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_641 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_641_bind : case6MRow_641 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_641_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 641 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_641_ok : checkLimbsB 32 4294967296 1009 1601 641 0 (spComb 0 case6MRow_641 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_642 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_642_bind : case6MRow_642 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_642_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 642 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_642_ok : checkLimbsB 32 4294967296 1009 1601 642 0 (spComb 0 case6MRow_642 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_643 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_643_bind : case6MRow_643 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_643_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 643 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_643_ok : checkLimbsB 32 4294967296 1009 1601 643 0 (spComb 0 case6MRow_643 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_644 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_644_bind : case6MRow_644 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_644_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 644 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_644_ok : checkLimbsB 32 4294967296 1009 1601 644 0 (spComb 0 case6MRow_644 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_645 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_645_bind : case6MRow_645 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_645_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 645 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_645_ok : checkLimbsB 32 4294967296 1009 1601 645 0 (spComb 0 case6MRow_645 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_646 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_646_bind : case6MRow_646 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_646_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 646 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_646_ok : checkLimbsB 32 4294967296 1009 1601 646 0 (spComb 0 case6MRow_646 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_647 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_647_bind : case6MRow_647 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_647_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 647 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_647_ok : checkLimbsB 32 4294967296 1009 1601 647 0 (spComb 0 case6MRow_647 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_648 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_648_bind : case6MRow_648 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_648_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 648 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_648_ok : checkLimbsB 32 4294967296 1009 1601 648 0 (spComb 0 case6MRow_648 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_649 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 649 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_649_bind : case6MRow_649 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 649 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_649_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 649 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_649_ok : checkLimbsB 32 4294967296 1009 1601 649 0 (spComb 0 case6MRow_649 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_650 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 650 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_650_bind : case6MRow_650 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 650 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_650_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 650 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_650_ok : checkLimbsB 32 4294967296 1009 1601 650 0 (spComb 0 case6MRow_650 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_651 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 651 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_651_bind : case6MRow_651 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 651 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_651_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 651 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_651_ok : checkLimbsB 32 4294967296 1009 1601 651 0 (spComb 0 case6MRow_651 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_16 : List (List ℕ) := [
  case6MRow_628, case6MRow_629, case6MRow_630, case6MRow_631, case6MRow_632, case6MRow_633, case6MRow_634, case6MRow_635,
  case6MRow_636, case6MRow_637, case6MRow_638, case6MRow_639, case6MRow_640, case6MRow_641, case6MRow_642, case6MRow_643,
  case6MRow_644, case6MRow_645, case6MRow_646, case6MRow_647, case6MRow_648, case6MRow_649, case6MRow_650, case6MRow_651
]
theorem case6MRows_16_len : case6MRows_16.length = 24 := by simp only [case6MRows_16, List.length_cons, List.length_nil]

theorem case6NBound_c16 (i : ℕ) (h1 : 628 ≤ i) (h2 : i < 652) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 640
    (Packed53.rangeSplit 634
      (Packed53.rangeSplit 631
        (Packed53.rangeSplit 629
          (Packed53.rangeOne case6NBound_628_ok)
          (Packed53.rangeSplit 630
            (Packed53.rangeOne case6NBound_629_ok)
            (Packed53.rangeOne case6NBound_630_ok)))
        (Packed53.rangeSplit 632
          (Packed53.rangeOne case6NBound_631_ok)
          (Packed53.rangeSplit 633
            (Packed53.rangeOne case6NBound_632_ok)
            (Packed53.rangeOne case6NBound_633_ok))))
      (Packed53.rangeSplit 637
        (Packed53.rangeSplit 635
          (Packed53.rangeOne case6NBound_634_ok)
          (Packed53.rangeSplit 636
            (Packed53.rangeOne case6NBound_635_ok)
            (Packed53.rangeOne case6NBound_636_ok)))
        (Packed53.rangeSplit 638
          (Packed53.rangeOne case6NBound_637_ok)
          (Packed53.rangeSplit 639
            (Packed53.rangeOne case6NBound_638_ok)
            (Packed53.rangeOne case6NBound_639_ok)))))
    (Packed53.rangeSplit 646
      (Packed53.rangeSplit 643
        (Packed53.rangeSplit 641
          (Packed53.rangeOne case6NBound_640_ok)
          (Packed53.rangeSplit 642
            (Packed53.rangeOne case6NBound_641_ok)
            (Packed53.rangeOne case6NBound_642_ok)))
        (Packed53.rangeSplit 644
          (Packed53.rangeOne case6NBound_643_ok)
          (Packed53.rangeSplit 645
            (Packed53.rangeOne case6NBound_644_ok)
            (Packed53.rangeOne case6NBound_645_ok))))
      (Packed53.rangeSplit 649
        (Packed53.rangeSplit 647
          (Packed53.rangeOne case6NBound_646_ok)
          (Packed53.rangeSplit 648
            (Packed53.rangeOne case6NBound_647_ok)
            (Packed53.rangeOne case6NBound_648_ok)))
        (Packed53.rangeSplit 650
          (Packed53.rangeOne case6NBound_649_ok)
          (Packed53.rangeSplit 651
            (Packed53.rangeOne case6NBound_650_ok)
            (Packed53.rangeOne case6NBound_651_ok))))))

theorem case6MRow_bind_c16 (i : ℕ) (h1 : 628 ≤ i) (h2 : i < 652) :
    case6MRows_16.getD (i - 628) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 640
    (Packed53.rangeSplit 634
      (Packed53.rangeSplit 631
        (Packed53.rangeSplit 629
          (Packed53.rangeOne case6MRow_628_bind)
          (Packed53.rangeSplit 630
            (Packed53.rangeOne case6MRow_629_bind)
            (Packed53.rangeOne case6MRow_630_bind)))
        (Packed53.rangeSplit 632
          (Packed53.rangeOne case6MRow_631_bind)
          (Packed53.rangeSplit 633
            (Packed53.rangeOne case6MRow_632_bind)
            (Packed53.rangeOne case6MRow_633_bind))))
      (Packed53.rangeSplit 637
        (Packed53.rangeSplit 635
          (Packed53.rangeOne case6MRow_634_bind)
          (Packed53.rangeSplit 636
            (Packed53.rangeOne case6MRow_635_bind)
            (Packed53.rangeOne case6MRow_636_bind)))
        (Packed53.rangeSplit 638
          (Packed53.rangeOne case6MRow_637_bind)
          (Packed53.rangeSplit 639
            (Packed53.rangeOne case6MRow_638_bind)
            (Packed53.rangeOne case6MRow_639_bind)))))
    (Packed53.rangeSplit 646
      (Packed53.rangeSplit 643
        (Packed53.rangeSplit 641
          (Packed53.rangeOne case6MRow_640_bind)
          (Packed53.rangeSplit 642
            (Packed53.rangeOne case6MRow_641_bind)
            (Packed53.rangeOne case6MRow_642_bind)))
        (Packed53.rangeSplit 644
          (Packed53.rangeOne case6MRow_643_bind)
          (Packed53.rangeSplit 645
            (Packed53.rangeOne case6MRow_644_bind)
            (Packed53.rangeOne case6MRow_645_bind))))
      (Packed53.rangeSplit 649
        (Packed53.rangeSplit 647
          (Packed53.rangeOne case6MRow_646_bind)
          (Packed53.rangeSplit 648
            (Packed53.rangeOne case6MRow_647_bind)
            (Packed53.rangeOne case6MRow_648_bind)))
        (Packed53.rangeSplit 650
          (Packed53.rangeOne case6MRow_649_bind)
          (Packed53.rangeSplit 651
            (Packed53.rangeOne case6MRow_650_bind)
            (Packed53.rangeOne case6MRow_651_bind))))))

theorem case6Row_ok_c16 (i : ℕ) (h1 : 628 ≤ i) (h2 : i < 652) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_16.getD (i - 628) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 640
    (Packed53.rangeSplit 634
      (Packed53.rangeSplit 631
        (Packed53.rangeSplit 629
          (Packed53.rangeOne case6Row_628_ok)
          (Packed53.rangeSplit 630
            (Packed53.rangeOne case6Row_629_ok)
            (Packed53.rangeOne case6Row_630_ok)))
        (Packed53.rangeSplit 632
          (Packed53.rangeOne case6Row_631_ok)
          (Packed53.rangeSplit 633
            (Packed53.rangeOne case6Row_632_ok)
            (Packed53.rangeOne case6Row_633_ok))))
      (Packed53.rangeSplit 637
        (Packed53.rangeSplit 635
          (Packed53.rangeOne case6Row_634_ok)
          (Packed53.rangeSplit 636
            (Packed53.rangeOne case6Row_635_ok)
            (Packed53.rangeOne case6Row_636_ok)))
        (Packed53.rangeSplit 638
          (Packed53.rangeOne case6Row_637_ok)
          (Packed53.rangeSplit 639
            (Packed53.rangeOne case6Row_638_ok)
            (Packed53.rangeOne case6Row_639_ok)))))
    (Packed53.rangeSplit 646
      (Packed53.rangeSplit 643
        (Packed53.rangeSplit 641
          (Packed53.rangeOne case6Row_640_ok)
          (Packed53.rangeSplit 642
            (Packed53.rangeOne case6Row_641_ok)
            (Packed53.rangeOne case6Row_642_ok)))
        (Packed53.rangeSplit 644
          (Packed53.rangeOne case6Row_643_ok)
          (Packed53.rangeSplit 645
            (Packed53.rangeOne case6Row_644_ok)
            (Packed53.rangeOne case6Row_645_ok))))
      (Packed53.rangeSplit 649
        (Packed53.rangeSplit 647
          (Packed53.rangeOne case6Row_646_ok)
          (Packed53.rangeSplit 648
            (Packed53.rangeOne case6Row_647_ok)
            (Packed53.rangeOne case6Row_648_ok)))
        (Packed53.rangeSplit 650
          (Packed53.rangeOne case6Row_649_ok)
          (Packed53.rangeSplit 651
            (Packed53.rangeOne case6Row_650_ok)
            (Packed53.rangeOne case6Row_651_ok))))))

end Conjectures.Erdos.P931
