module
public import Erdos931.FourThree.Case2.Row.FourThreeCase2RowAll
public import Erdos931.FourThree.Case2.Core.FourThreeCase2Value
public import Erdos931.FourThree.Case2.Core.FourThreeCase2Conditional

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-! Actual exact source closure for the frozen case2 representation,
generated from the pinned source and checked under the kernel. -/

theorem case2RowValue_eq_full_sum_sliced (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (hi : i = 1 ∨ i = 3) (hr : r < 9) (hm : m < 7)
    (hk : (⟨i, case2Branch mid, x, y, c, f⟩ : Case2RowKey) ∈
      case2BTable.map Prod.fst) :
    case2RowValue (case2BlockIndex i r m, ⟨i, case2Branch mid, x, y, c, f⟩) =
      (∑ a : Fin case2LowList.length, case2LowCoeff a *
        case2RowEntryTmp i r m mid x y c f (case2LowCol a)) +
        case2TopCoeff * case2RowEntryTmp i r m mid x y c f case2Top := by
  rw [case2RowValue_eq_sum_fin i r m mid x y c f hi hr hm hk]
  let F : Col 16 × ℤ → ℤ := fun e => e.2 * case2RowEntryTmp i r m mid x y c f e.1
  let X : ℤ := case2TopCoeff * case2RowEntryTmp i r m mid x y c f case2Top
  exact bridgeGroupedSum case2Groups (fun g => g.entries) F
    (fun g => case2GroupBlock i r m g *
      case2BVal ⟨i, case2Branch mid, x, y, c, f⟩ g.s g.t)
    (fun g => if g.s = 4 ∧ g.t = 0 then X else 0) X
    (fun g hg => case2GroupBlock_mul_bVal i r m mid x y c f g hg hr)
    (case2TopIndicatorSum X)

theorem case2RowValue_eq_list_sum_sliced (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (hi : i = 1 ∨ i = 3) (hr : r < 9) (hm : m < 7)
    (hk : (⟨i, case2Branch mid, x, y, c, f⟩ : Case2RowKey) ∈
      case2BTable.map Prod.fst) :
    case2RowValue (case2BlockIndex i r m, ⟨i, case2Branch mid, x, y, c, f⟩) =
      (case2LowList.map (fun e => e.2 * case2RowEntryTmp i r m mid x y c f e.1)).sum +
        case2TopCoeff * case2RowEntryTmp i r m mid x y c f case2Top := by
  rw [case2RowValue_eq_full_sum_sliced i r m mid x y c f hi hr hm hk]
  exact congrArg (fun v => v + case2TopCoeff * case2RowEntryTmp i r m mid x y c f case2Top)
    (bridgeFinSumGet case2LowList (fun e => e.2*case2RowEntryTmp i r m mid x y c f e.1))

theorem case2RowAt_of_isRow_sliced {i r m : ℕ} {mid : Bool} {x y c f : ℕ}
    (h : case2IsRow i r m mid x y c f) :
    (case2BlockIndex i r m, ⟨i, case2Branch mid, x, y, c, f⟩) ∈ case2RowAt := by
  have hs := case2SourceRowBounds (i:=i) (r:=r) (m:=m) (mid:=mid)
    (x:=x) (y:=y) (c:=c) (f:=f) h
  obtain ⟨hx,hy,hf,hc⟩ := hs
  rw [case2RowAtOK,case2GenRows]
  refine List.mem_flatMap.mpr ⟨case2BlockIndex i r m,
    List.mem_range.mpr (case2BlockIndex_lt i r m h.1 h.2.1 h.2.2.1),?_⟩
  unfold case2GenRowsBlock
  rw [case2BlockParam_index i r m h.1 h.2.1 h.2.2.1]
  dsimp only
  refine List.mem_flatMap.mpr ⟨mid, by cases mid <;> simp, ?_⟩
  refine List.mem_flatMap.mpr ⟨x,List.mem_range.mpr hx,?_⟩
  refine List.mem_flatMap.mpr ⟨y,List.mem_range.mpr hy,?_⟩
  refine List.mem_flatMap.mpr ⟨f,List.mem_range.mpr hf,?_⟩
  refine List.mem_flatMap.mpr ⟨c,List.mem_range.mpr hc,?_⟩
  simp [h]

theorem case2IntegerRowZero_sliced {i r m : ℕ} {mid : Bool} {x y c f : ℕ}
    (h : case2IsRow i r m mid x y c f) :
      (∑ a : Fin case2LowList.length, case2LowCoeff a *
        case2RowEntryTmp i r m mid x y c f (case2LowCol a)) +
        case2TopCoeff * case2RowEntryTmp i r m mid x y c f case2Top = 0 := by
  have hp := case2RowAt_of_isRow_sliced h
  have hk : (⟨i, case2Branch mid, x, y, c, f⟩ : Case2RowKey) ∈
      case2BTable.map Prod.fst :=
    of_decide_eq_true (List.all_eq_true.mp case2RowAtKeysOK _ hp)
  have hh : case2RowValue (case2BlockIndex i r m,⟨i,case2Branch mid,x,y,c,f⟩)=0 :=
    of_decide_eq_true (case2RowChecks_of_mem hp)
  rw [case2RowValue_eq_full_sum_sliced i r m mid x y c f h.1 h.2.1 h.2.2.1 hk] at hh
  exact hh

theorem case2NormalizedRows_sliced : Case2RowChecks case2Weight :=
  case2Normalization_of_integerRows (fun i r m mid x y c f h =>
    case2IntegerRowZero_sliced (i:=i) (r:=r) (m:=m) (mid:=mid) (x:=x) (y:=y) (c:=c) (f:=f) h)

#print axioms case2RowValue_eq_full_sum_sliced
#print axioms case2RowValue_eq_list_sum_sliced
#print axioms case2RowAt_of_isRow_sliced
#print axioms case2IntegerRowZero_sliced
#print axioms case2NormalizedRows_sliced

end Conjectures.Erdos.P931.FourThree
