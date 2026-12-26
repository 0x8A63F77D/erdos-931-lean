module
public import Erdos931.FourThree.Case5.Row.FourThreeCase5RowAll
public import Erdos931.FourThree.Case5.Core.FourThreeCase5Value
public import Erdos931.FourThree.Case5.Core.FourThreeCase5Conditional

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5RowValue_eq_full_sum_sliced (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (hi : i = 1 ∨ i = 3) (hr : r < 11) (hm : m < 7)
    (hk : (⟨i, case5Branch mid, x, y, c, f⟩ : Case5RowKey) ∈
      case5BTable.map Prod.fst) :
    case5RowValue (case5BlockIndex i r m, ⟨i, case5Branch mid, x, y, c, f⟩) =
      (∑ a : Fin case5LowList.length, case5LowCoeff a *
        case5RowEntryTmp i r m mid x y c f (case5LowCol a)) +
        case5TopCoeff * case5RowEntryTmp i r m mid x y c f case5Top := by
  rw [case5RowValue_eq_sum_fin i r m mid x y c f hi hr hm hk]
  let F : Col 18 × ℤ → ℤ := fun e => e.2 * case5RowEntryTmp i r m mid x y c f e.1
  let X : ℤ := case5TopCoeff * case5RowEntryTmp i r m mid x y c f case5Top
  exact bridgeGroupedSum case5Groups (fun g => g.entries) F
    (fun g => case5GroupBlock i r m g *
      case5BVal ⟨i, case5Branch mid, x, y, c, f⟩ g.s g.t)
    (fun g => if g.s = 6 ∧ g.t = 0 then X else 0) X
    (fun g hg => case5GroupBlock_mul_bVal i r m mid x y c f g hg hr)
    (case5TopIndicatorSum X)

theorem case5RowAt_of_isRow_sliced {i r m : ℕ} {mid : Bool} {x y c f : ℕ}
    (h : case5IsRow i r m mid x y c f) :
    (case5BlockIndex i r m, ⟨i, case5Branch mid, x, y, c, f⟩) ∈ case5RowAt := by
  have hs := case5SourceRowBounds (i:=i) (r:=r) (m:=m) (mid:=mid)
    (x:=x) (y:=y) (c:=c) (f:=f) h
  obtain ⟨hx, hy, hf, hc⟩ := hs
  rw [case5RowAtOK, case5GenRows]
  refine List.mem_flatMap.mpr ⟨case5BlockIndex i r m,
    List.mem_range.mpr (case5BlockIndex_lt i r m h.1 h.2.1 h.2.2.1), ?_⟩
  unfold case5GenRowsBlock
  rw [case5BlockParam_index i r m h.1 h.2.1 h.2.2.1]
  dsimp only
  refine List.mem_flatMap.mpr ⟨mid, by cases mid <;> simp, ?_⟩
  refine List.mem_flatMap.mpr ⟨x, List.mem_range.mpr hx, ?_⟩
  refine List.mem_flatMap.mpr ⟨y, List.mem_range.mpr hy, ?_⟩
  refine List.mem_flatMap.mpr ⟨f, List.mem_range.mpr hf, ?_⟩
  refine List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, ?_⟩
  simp [h]

theorem case5IntegerRowZero_sliced {i r m : ℕ} {mid : Bool} {x y c f : ℕ}
    (h : case5IsRow i r m mid x y c f) :
      (∑ a : Fin case5LowList.length, case5LowCoeff a *
        case5RowEntryTmp i r m mid x y c f (case5LowCol a)) +
        case5TopCoeff * case5RowEntryTmp i r m mid x y c f case5Top = 0 := by
  have hp := case5RowAt_of_isRow_sliced h
  have hk : (⟨i, case5Branch mid, x, y, c, f⟩ : Case5RowKey) ∈
      case5BTable.map Prod.fst :=
    of_decide_eq_true (List.all_eq_true.mp case5RowAtKeysOK _ hp)
  have hh : case5RowValue (case5BlockIndex i r m, ⟨i, case5Branch mid, x, y, c, f⟩) = 0 :=
    of_decide_eq_true (case5RowChecks_of_mem hp)
  rw [case5RowValue_eq_full_sum_sliced i r m mid x y c f h.1 h.2.1 h.2.2.1 hk] at hh
  exact hh

theorem case5NormalizedRows_sliced : Case5RowChecks case5Weight :=
  case5Normalization_of_integerRows (fun i r m mid x y c f h =>
    case5IntegerRowZero_sliced (i:=i) (r:=r) (m:=m) (mid:=mid) (x:=x) (y:=y) (c:=c) (f:=f) h)

#print axioms case5RowValue_eq_full_sum_sliced
#print axioms case5RowAt_of_isRow_sliced
#print axioms case5IntegerRowZero_sliced
#print axioms case5NormalizedRows_sliced

end Conjectures.Erdos.P931.FourThree
