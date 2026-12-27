module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_656 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 656 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_656_bind : case3MRow_656 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 656 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_656_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 656 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_656_ok : checkLimbsB 32 4294967296 1009 1649 656 0 (spComb 0 case3MRow_656 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_657 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 657 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_657_bind : case3MRow_657 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 657 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_657_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 657 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_657_ok : checkLimbsB 32 4294967296 1009 1649 657 0 (spComb 0 case3MRow_657 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_658 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 658 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_658_bind : case3MRow_658 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 658 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_658_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 658 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_658_ok : checkLimbsB 32 4294967296 1009 1649 658 0 (spComb 0 case3MRow_658 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_659 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 659 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_659_bind : case3MRow_659 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 659 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_659_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 659 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_659_ok : checkLimbsB 32 4294967296 1009 1649 659 0 (spComb 0 case3MRow_659 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_660 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 660 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_660_bind : case3MRow_660 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 660 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_660_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 660 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_660_ok : checkLimbsB 32 4294967296 1009 1649 660 0 (spComb 0 case3MRow_660 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_661 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 661 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_661_bind : case3MRow_661 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 661 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_661_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 661 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_661_ok : checkLimbsB 32 4294967296 1009 1649 661 0 (spComb 0 case3MRow_661 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_662 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_662_bind : case3MRow_662 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_662_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 662 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_662_ok : checkLimbsB 32 4294967296 1009 1649 662 0 (spComb 0 case3MRow_662 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_663 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_663_bind : case3MRow_663 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_663_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 663 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_663_ok : checkLimbsB 32 4294967296 1009 1649 663 0 (spComb 0 case3MRow_663 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_664 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 664 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_664_bind : case3MRow_664 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 664 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_664_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 664 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_664_ok : checkLimbsB 32 4294967296 1009 1649 664 0 (spComb 0 case3MRow_664 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_665 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 665 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_665_bind : case3MRow_665 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 665 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_665_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 665 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_665_ok : checkLimbsB 32 4294967296 1009 1649 665 0 (spComb 0 case3MRow_665 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_666 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 666 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_666_bind : case3MRow_666 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 666 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_666_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 666 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_666_ok : checkLimbsB 32 4294967296 1009 1649 666 0 (spComb 0 case3MRow_666 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_667 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 667 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_667_bind : case3MRow_667 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 667 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_667_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 667 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_667_ok : checkLimbsB 32 4294967296 1009 1649 667 0 (spComb 0 case3MRow_667 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_668 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 668 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_668_bind : case3MRow_668 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 668 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_668_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 668 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_668_ok : checkLimbsB 32 4294967296 1009 1649 668 0 (spComb 0 case3MRow_668 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_669 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 669 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_669_bind : case3MRow_669 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 669 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_669_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 669 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_669_ok : checkLimbsB 32 4294967296 1009 1649 669 0 (spComb 0 case3MRow_669 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_670 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 670 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_670_bind : case3MRow_670 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 670 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_670_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 670 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_670_ok : checkLimbsB 32 4294967296 1009 1649 670 0 (spComb 0 case3MRow_670 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_671 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 671 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_671_bind : case3MRow_671 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 671 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_671_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 671 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_671_ok : checkLimbsB 32 4294967296 1009 1649 671 0 (spComb 0 case3MRow_671 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_672 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 672 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_672_bind : case3MRow_672 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 672 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_672_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 672 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_672_ok : checkLimbsB 32 4294967296 1009 1649 672 0 (spComb 0 case3MRow_672 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_673 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 673 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_673_bind : case3MRow_673 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 673 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_673_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 673 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_673_ok : checkLimbsB 32 4294967296 1009 1649 673 0 (spComb 0 case3MRow_673 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_674 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 674 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_674_bind : case3MRow_674 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 674 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_674_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 674 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_674_ok : checkLimbsB 32 4294967296 1009 1649 674 0 (spComb 0 case3MRow_674 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_675 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 675 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_675_bind : case3MRow_675 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 675 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_675_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 675 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_675_ok : checkLimbsB 32 4294967296 1009 1649 675 0 (spComb 0 case3MRow_675 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_676 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 676 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_676_bind : case3MRow_676 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 676 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_676_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 676 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_676_ok : checkLimbsB 32 4294967296 1009 1649 676 0 (spComb 0 case3MRow_676 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_677 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 677 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_677_bind : case3MRow_677 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 677 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_677_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 677 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_677_ok : checkLimbsB 32 4294967296 1009 1649 677 0 (spComb 0 case3MRow_677 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_678 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 678 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_678_bind : case3MRow_678 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 678 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_678_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 678 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_678_ok : checkLimbsB 32 4294967296 1009 1649 678 0 (spComb 0 case3MRow_678 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_18 : List (List ℕ) := [
  case3MRow_656, case3MRow_657, case3MRow_658, case3MRow_659, case3MRow_660, case3MRow_661, case3MRow_662, case3MRow_663,
  case3MRow_664, case3MRow_665, case3MRow_666, case3MRow_667, case3MRow_668, case3MRow_669, case3MRow_670, case3MRow_671,
  case3MRow_672, case3MRow_673, case3MRow_674, case3MRow_675, case3MRow_676, case3MRow_677, case3MRow_678
]
theorem case3MRows_18_len : case3MRows_18.length = 23 := by simp only [case3MRows_18, List.length_cons, List.length_nil]

theorem case3NBound_c18 (i : ℕ) (h1 : 656 ≤ i) (h2 : i < 679) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 667
    (Packed53.rangeSplit 661
      (Packed53.rangeSplit 658
        (Packed53.rangeSplit 657
          (Packed53.rangeOne case3NBound_656_ok)
          (Packed53.rangeOne case3NBound_657_ok))
        (Packed53.rangeSplit 659
          (Packed53.rangeOne case3NBound_658_ok)
          (Packed53.rangeSplit 660
            (Packed53.rangeOne case3NBound_659_ok)
            (Packed53.rangeOne case3NBound_660_ok))))
      (Packed53.rangeSplit 664
        (Packed53.rangeSplit 662
          (Packed53.rangeOne case3NBound_661_ok)
          (Packed53.rangeSplit 663
            (Packed53.rangeOne case3NBound_662_ok)
            (Packed53.rangeOne case3NBound_663_ok)))
        (Packed53.rangeSplit 665
          (Packed53.rangeOne case3NBound_664_ok)
          (Packed53.rangeSplit 666
            (Packed53.rangeOne case3NBound_665_ok)
            (Packed53.rangeOne case3NBound_666_ok)))))
    (Packed53.rangeSplit 673
      (Packed53.rangeSplit 670
        (Packed53.rangeSplit 668
          (Packed53.rangeOne case3NBound_667_ok)
          (Packed53.rangeSplit 669
            (Packed53.rangeOne case3NBound_668_ok)
            (Packed53.rangeOne case3NBound_669_ok)))
        (Packed53.rangeSplit 671
          (Packed53.rangeOne case3NBound_670_ok)
          (Packed53.rangeSplit 672
            (Packed53.rangeOne case3NBound_671_ok)
            (Packed53.rangeOne case3NBound_672_ok))))
      (Packed53.rangeSplit 676
        (Packed53.rangeSplit 674
          (Packed53.rangeOne case3NBound_673_ok)
          (Packed53.rangeSplit 675
            (Packed53.rangeOne case3NBound_674_ok)
            (Packed53.rangeOne case3NBound_675_ok)))
        (Packed53.rangeSplit 677
          (Packed53.rangeOne case3NBound_676_ok)
          (Packed53.rangeSplit 678
            (Packed53.rangeOne case3NBound_677_ok)
            (Packed53.rangeOne case3NBound_678_ok))))))

theorem case3MRow_bind_c18 (i : ℕ) (h1 : 656 ≤ i) (h2 : i < 679) :
    case3MRows_18.getD (i - 656) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 667
    (Packed53.rangeSplit 661
      (Packed53.rangeSplit 658
        (Packed53.rangeSplit 657
          (Packed53.rangeOne case3MRow_656_bind)
          (Packed53.rangeOne case3MRow_657_bind))
        (Packed53.rangeSplit 659
          (Packed53.rangeOne case3MRow_658_bind)
          (Packed53.rangeSplit 660
            (Packed53.rangeOne case3MRow_659_bind)
            (Packed53.rangeOne case3MRow_660_bind))))
      (Packed53.rangeSplit 664
        (Packed53.rangeSplit 662
          (Packed53.rangeOne case3MRow_661_bind)
          (Packed53.rangeSplit 663
            (Packed53.rangeOne case3MRow_662_bind)
            (Packed53.rangeOne case3MRow_663_bind)))
        (Packed53.rangeSplit 665
          (Packed53.rangeOne case3MRow_664_bind)
          (Packed53.rangeSplit 666
            (Packed53.rangeOne case3MRow_665_bind)
            (Packed53.rangeOne case3MRow_666_bind)))))
    (Packed53.rangeSplit 673
      (Packed53.rangeSplit 670
        (Packed53.rangeSplit 668
          (Packed53.rangeOne case3MRow_667_bind)
          (Packed53.rangeSplit 669
            (Packed53.rangeOne case3MRow_668_bind)
            (Packed53.rangeOne case3MRow_669_bind)))
        (Packed53.rangeSplit 671
          (Packed53.rangeOne case3MRow_670_bind)
          (Packed53.rangeSplit 672
            (Packed53.rangeOne case3MRow_671_bind)
            (Packed53.rangeOne case3MRow_672_bind))))
      (Packed53.rangeSplit 676
        (Packed53.rangeSplit 674
          (Packed53.rangeOne case3MRow_673_bind)
          (Packed53.rangeSplit 675
            (Packed53.rangeOne case3MRow_674_bind)
            (Packed53.rangeOne case3MRow_675_bind)))
        (Packed53.rangeSplit 677
          (Packed53.rangeOne case3MRow_676_bind)
          (Packed53.rangeSplit 678
            (Packed53.rangeOne case3MRow_677_bind)
            (Packed53.rangeOne case3MRow_678_bind))))))

theorem case3Row_ok_c18 (i : ℕ) (h1 : 656 ≤ i) (h2 : i < 679) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_18.getD (i - 656) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 667
    (Packed53.rangeSplit 661
      (Packed53.rangeSplit 658
        (Packed53.rangeSplit 657
          (Packed53.rangeOne case3Row_656_ok)
          (Packed53.rangeOne case3Row_657_ok))
        (Packed53.rangeSplit 659
          (Packed53.rangeOne case3Row_658_ok)
          (Packed53.rangeSplit 660
            (Packed53.rangeOne case3Row_659_ok)
            (Packed53.rangeOne case3Row_660_ok))))
      (Packed53.rangeSplit 664
        (Packed53.rangeSplit 662
          (Packed53.rangeOne case3Row_661_ok)
          (Packed53.rangeSplit 663
            (Packed53.rangeOne case3Row_662_ok)
            (Packed53.rangeOne case3Row_663_ok)))
        (Packed53.rangeSplit 665
          (Packed53.rangeOne case3Row_664_ok)
          (Packed53.rangeSplit 666
            (Packed53.rangeOne case3Row_665_ok)
            (Packed53.rangeOne case3Row_666_ok)))))
    (Packed53.rangeSplit 673
      (Packed53.rangeSplit 670
        (Packed53.rangeSplit 668
          (Packed53.rangeOne case3Row_667_ok)
          (Packed53.rangeSplit 669
            (Packed53.rangeOne case3Row_668_ok)
            (Packed53.rangeOne case3Row_669_ok)))
        (Packed53.rangeSplit 671
          (Packed53.rangeOne case3Row_670_ok)
          (Packed53.rangeSplit 672
            (Packed53.rangeOne case3Row_671_ok)
            (Packed53.rangeOne case3Row_672_ok))))
      (Packed53.rangeSplit 676
        (Packed53.rangeSplit 674
          (Packed53.rangeOne case3Row_673_ok)
          (Packed53.rangeSplit 675
            (Packed53.rangeOne case3Row_674_ok)
            (Packed53.rangeOne case3Row_675_ok)))
        (Packed53.rangeSplit 677
          (Packed53.rangeOne case3Row_676_ok)
          (Packed53.rangeSplit 678
            (Packed53.rangeOne case3Row_677_ok)
            (Packed53.rangeOne case3Row_678_ok))))))

end Conjectures.Erdos.P931
