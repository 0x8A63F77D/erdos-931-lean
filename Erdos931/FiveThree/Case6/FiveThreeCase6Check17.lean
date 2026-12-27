module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_652 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 652 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_652_bind : case6MRow_652 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 652 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_652_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 652 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_652_ok : checkLimbsB 32 4294967296 1009 1601 652 0 (spComb 0 case6MRow_652 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_653 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 653 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_653_bind : case6MRow_653 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 653 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_653_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 653 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_653_ok : checkLimbsB 32 4294967296 1009 1601 653 0 (spComb 0 case6MRow_653 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_654 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 654 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_654_bind : case6MRow_654 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 654 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_654_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 654 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_654_ok : checkLimbsB 32 4294967296 1009 1601 654 0 (spComb 0 case6MRow_654 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_655 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 655 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_655_bind : case6MRow_655 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 655 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_655_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 655 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_655_ok : checkLimbsB 32 4294967296 1009 1601 655 0 (spComb 0 case6MRow_655 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_656 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 656 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_656_bind : case6MRow_656 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 656 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_656_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 656 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_656_ok : checkLimbsB 32 4294967296 1009 1601 656 0 (spComb 0 case6MRow_656 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_657 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 657 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_657_bind : case6MRow_657 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 657 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_657_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 657 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_657_ok : checkLimbsB 32 4294967296 1009 1601 657 0 (spComb 0 case6MRow_657 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_658 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 658 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_658_bind : case6MRow_658 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 658 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_658_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 658 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_658_ok : checkLimbsB 32 4294967296 1009 1601 658 0 (spComb 0 case6MRow_658 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_659 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 659 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_659_bind : case6MRow_659 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 659 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_659_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 659 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_659_ok : checkLimbsB 32 4294967296 1009 1601 659 0 (spComb 0 case6MRow_659 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_660 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 660 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_660_bind : case6MRow_660 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 660 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_660_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 660 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_660_ok : checkLimbsB 32 4294967296 1009 1601 660 0 (spComb 0 case6MRow_660 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_661 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 661 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_661_bind : case6MRow_661 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 661 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_661_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 661 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_661_ok : checkLimbsB 32 4294967296 1009 1601 661 0 (spComb 0 case6MRow_661 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_662 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_662_bind : case6MRow_662 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_662_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 662 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_662_ok : checkLimbsB 32 4294967296 1009 1601 662 0 (spComb 0 case6MRow_662 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_663 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_663_bind : case6MRow_663 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_663_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 663 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_663_ok : checkLimbsB 32 4294967296 1009 1601 663 0 (spComb 0 case6MRow_663 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_664 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 664 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_664_bind : case6MRow_664 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 664 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_664_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 664 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_664_ok : checkLimbsB 32 4294967296 1009 1601 664 0 (spComb 0 case6MRow_664 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_665 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 665 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_665_bind : case6MRow_665 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 665 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_665_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 665 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_665_ok : checkLimbsB 32 4294967296 1009 1601 665 0 (spComb 0 case6MRow_665 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_666 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 666 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_666_bind : case6MRow_666 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 666 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_666_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 666 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_666_ok : checkLimbsB 32 4294967296 1009 1601 666 0 (spComb 0 case6MRow_666 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_667 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 667 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_667_bind : case6MRow_667 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 667 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_667_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 667 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_667_ok : checkLimbsB 32 4294967296 1009 1601 667 0 (spComb 0 case6MRow_667 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_668 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 668 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_668_bind : case6MRow_668 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 668 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_668_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 668 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_668_ok : checkLimbsB 32 4294967296 1009 1601 668 0 (spComb 0 case6MRow_668 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_669 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 669 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_669_bind : case6MRow_669 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 669 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_669_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 669 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_669_ok : checkLimbsB 32 4294967296 1009 1601 669 0 (spComb 0 case6MRow_669 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_670 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 670 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_670_bind : case6MRow_670 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 670 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_670_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 670 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_670_ok : checkLimbsB 32 4294967296 1009 1601 670 0 (spComb 0 case6MRow_670 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_671 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 671 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_671_bind : case6MRow_671 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 671 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_671_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 671 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_671_ok : checkLimbsB 32 4294967296 1009 1601 671 0 (spComb 0 case6MRow_671 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_672 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 672 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_672_bind : case6MRow_672 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 672 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_672_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 672 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_672_ok : checkLimbsB 32 4294967296 1009 1601 672 0 (spComb 0 case6MRow_672 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_673 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 673 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_673_bind : case6MRow_673 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 673 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_673_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 673 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_673_ok : checkLimbsB 32 4294967296 1009 1601 673 0 (spComb 0 case6MRow_673 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_17 : List (List ℕ) := [
  case6MRow_652, case6MRow_653, case6MRow_654, case6MRow_655, case6MRow_656, case6MRow_657, case6MRow_658, case6MRow_659,
  case6MRow_660, case6MRow_661, case6MRow_662, case6MRow_663, case6MRow_664, case6MRow_665, case6MRow_666, case6MRow_667,
  case6MRow_668, case6MRow_669, case6MRow_670, case6MRow_671, case6MRow_672, case6MRow_673
]
theorem case6MRows_17_len : case6MRows_17.length = 22 := by simp only [case6MRows_17, List.length_cons, List.length_nil]

theorem case6NBound_c17 (i : ℕ) (h1 : 652 ≤ i) (h2 : i < 674) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 663
    (Packed53.rangeSplit 657
      (Packed53.rangeSplit 654
        (Packed53.rangeSplit 653
          (Packed53.rangeOne case6NBound_652_ok)
          (Packed53.rangeOne case6NBound_653_ok))
        (Packed53.rangeSplit 655
          (Packed53.rangeOne case6NBound_654_ok)
          (Packed53.rangeSplit 656
            (Packed53.rangeOne case6NBound_655_ok)
            (Packed53.rangeOne case6NBound_656_ok))))
      (Packed53.rangeSplit 660
        (Packed53.rangeSplit 658
          (Packed53.rangeOne case6NBound_657_ok)
          (Packed53.rangeSplit 659
            (Packed53.rangeOne case6NBound_658_ok)
            (Packed53.rangeOne case6NBound_659_ok)))
        (Packed53.rangeSplit 661
          (Packed53.rangeOne case6NBound_660_ok)
          (Packed53.rangeSplit 662
            (Packed53.rangeOne case6NBound_661_ok)
            (Packed53.rangeOne case6NBound_662_ok)))))
    (Packed53.rangeSplit 668
      (Packed53.rangeSplit 665
        (Packed53.rangeSplit 664
          (Packed53.rangeOne case6NBound_663_ok)
          (Packed53.rangeOne case6NBound_664_ok))
        (Packed53.rangeSplit 666
          (Packed53.rangeOne case6NBound_665_ok)
          (Packed53.rangeSplit 667
            (Packed53.rangeOne case6NBound_666_ok)
            (Packed53.rangeOne case6NBound_667_ok))))
      (Packed53.rangeSplit 671
        (Packed53.rangeSplit 669
          (Packed53.rangeOne case6NBound_668_ok)
          (Packed53.rangeSplit 670
            (Packed53.rangeOne case6NBound_669_ok)
            (Packed53.rangeOne case6NBound_670_ok)))
        (Packed53.rangeSplit 672
          (Packed53.rangeOne case6NBound_671_ok)
          (Packed53.rangeSplit 673
            (Packed53.rangeOne case6NBound_672_ok)
            (Packed53.rangeOne case6NBound_673_ok))))))

theorem case6MRow_bind_c17 (i : ℕ) (h1 : 652 ≤ i) (h2 : i < 674) :
    case6MRows_17.getD (i - 652) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 663
    (Packed53.rangeSplit 657
      (Packed53.rangeSplit 654
        (Packed53.rangeSplit 653
          (Packed53.rangeOne case6MRow_652_bind)
          (Packed53.rangeOne case6MRow_653_bind))
        (Packed53.rangeSplit 655
          (Packed53.rangeOne case6MRow_654_bind)
          (Packed53.rangeSplit 656
            (Packed53.rangeOne case6MRow_655_bind)
            (Packed53.rangeOne case6MRow_656_bind))))
      (Packed53.rangeSplit 660
        (Packed53.rangeSplit 658
          (Packed53.rangeOne case6MRow_657_bind)
          (Packed53.rangeSplit 659
            (Packed53.rangeOne case6MRow_658_bind)
            (Packed53.rangeOne case6MRow_659_bind)))
        (Packed53.rangeSplit 661
          (Packed53.rangeOne case6MRow_660_bind)
          (Packed53.rangeSplit 662
            (Packed53.rangeOne case6MRow_661_bind)
            (Packed53.rangeOne case6MRow_662_bind)))))
    (Packed53.rangeSplit 668
      (Packed53.rangeSplit 665
        (Packed53.rangeSplit 664
          (Packed53.rangeOne case6MRow_663_bind)
          (Packed53.rangeOne case6MRow_664_bind))
        (Packed53.rangeSplit 666
          (Packed53.rangeOne case6MRow_665_bind)
          (Packed53.rangeSplit 667
            (Packed53.rangeOne case6MRow_666_bind)
            (Packed53.rangeOne case6MRow_667_bind))))
      (Packed53.rangeSplit 671
        (Packed53.rangeSplit 669
          (Packed53.rangeOne case6MRow_668_bind)
          (Packed53.rangeSplit 670
            (Packed53.rangeOne case6MRow_669_bind)
            (Packed53.rangeOne case6MRow_670_bind)))
        (Packed53.rangeSplit 672
          (Packed53.rangeOne case6MRow_671_bind)
          (Packed53.rangeSplit 673
            (Packed53.rangeOne case6MRow_672_bind)
            (Packed53.rangeOne case6MRow_673_bind))))))

theorem case6Row_ok_c17 (i : ℕ) (h1 : 652 ≤ i) (h2 : i < 674) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_17.getD (i - 652) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 663
    (Packed53.rangeSplit 657
      (Packed53.rangeSplit 654
        (Packed53.rangeSplit 653
          (Packed53.rangeOne case6Row_652_ok)
          (Packed53.rangeOne case6Row_653_ok))
        (Packed53.rangeSplit 655
          (Packed53.rangeOne case6Row_654_ok)
          (Packed53.rangeSplit 656
            (Packed53.rangeOne case6Row_655_ok)
            (Packed53.rangeOne case6Row_656_ok))))
      (Packed53.rangeSplit 660
        (Packed53.rangeSplit 658
          (Packed53.rangeOne case6Row_657_ok)
          (Packed53.rangeSplit 659
            (Packed53.rangeOne case6Row_658_ok)
            (Packed53.rangeOne case6Row_659_ok)))
        (Packed53.rangeSplit 661
          (Packed53.rangeOne case6Row_660_ok)
          (Packed53.rangeSplit 662
            (Packed53.rangeOne case6Row_661_ok)
            (Packed53.rangeOne case6Row_662_ok)))))
    (Packed53.rangeSplit 668
      (Packed53.rangeSplit 665
        (Packed53.rangeSplit 664
          (Packed53.rangeOne case6Row_663_ok)
          (Packed53.rangeOne case6Row_664_ok))
        (Packed53.rangeSplit 666
          (Packed53.rangeOne case6Row_665_ok)
          (Packed53.rangeSplit 667
            (Packed53.rangeOne case6Row_666_ok)
            (Packed53.rangeOne case6Row_667_ok))))
      (Packed53.rangeSplit 671
        (Packed53.rangeSplit 669
          (Packed53.rangeOne case6Row_668_ok)
          (Packed53.rangeSplit 670
            (Packed53.rangeOne case6Row_669_ok)
            (Packed53.rangeOne case6Row_670_ok)))
        (Packed53.rangeSplit 672
          (Packed53.rangeOne case6Row_671_ok)
          (Packed53.rangeSplit 673
            (Packed53.rangeOne case6Row_672_ok)
            (Packed53.rangeOne case6Row_673_ok))))))

end Conjectures.Erdos.P931
