module
public import Erdos931.FourThree.Case6.Row.FourThreeCase6RowAll
public import Erdos931.FourThree.Case6.Core.FourThreeCase6Value
public import Erdos931.FourThree.Case6.Core.FourThreeCase6Conditional

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-! Actual exact source closure for the frozen case6 representation,
generated from the pinned source and checked under the kernel. -/

theorem case6RowValue_eq_full_sum_sliced (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (hi : i = 1 ∨ i = 3) (hr : r < 10) (hm : m < 5)
    (hk : (⟨i, case6Branch mid, x, y, c, f⟩ : Case6RowKey) ∈
      case6BTable.map Prod.fst) :
    case6RowValue (case6BlockIndex i r m, ⟨i, case6Branch mid, x, y, c, f⟩) =
      (∑ a : Fin case6LowList.length, case6LowCoeff a *
        case6RowEntryTmp i r m mid x y c f (case6LowCol a)) +
        case6TopCoeff * case6RowEntryTmp i r m mid x y c f case6Top := by
  rw [case6RowValue_eq_sum_fin i r m mid x y c f hi hr hm hk]
  let F : Col 19 × ℤ → ℤ := fun e => e.2 * case6RowEntryTmp i r m mid x y c f e.1
  let X : ℤ := case6TopCoeff * case6RowEntryTmp i r m mid x y c f case6Top
  exact bridgeGroupedSum case6Groups (fun g => g.entries) F
    (fun g => case6GroupBlock i r m g *
      case6BVal ⟨i, case6Branch mid, x, y, c, f⟩ g.s g.t)
    (fun g => if g.s = 0 ∧ g.t = 0 then X else 0) X
    (fun g hg => case6GroupBlock_mul_bVal i r m mid x y c f g hg hr)
    (case6TopIndicatorSum X)

theorem case6RowValue_eq_list_sum_sliced (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (hi : i = 1 ∨ i = 3) (hr : r < 10) (hm : m < 5)
    (hk : (⟨i, case6Branch mid, x, y, c, f⟩ : Case6RowKey) ∈
      case6BTable.map Prod.fst) :
    case6RowValue (case6BlockIndex i r m, ⟨i, case6Branch mid, x, y, c, f⟩) =
      (case6LowList.map (fun e => e.2 * case6RowEntryTmp i r m mid x y c f e.1)).sum +
        case6TopCoeff * case6RowEntryTmp i r m mid x y c f case6Top := by
  rw [case6RowValue_eq_full_sum_sliced i r m mid x y c f hi hr hm hk]
  exact congrArg (fun v => v + case6TopCoeff * case6RowEntryTmp i r m mid x y c f case6Top)
    (bridgeFinSumGet case6LowList (fun e => e.2*case6RowEntryTmp i r m mid x y c f e.1))

theorem case6RowAt_of_isRow_sliced {i r m : ℕ} {mid : Bool} {x y c f : ℕ}
    (h : case6IsRow i r m mid x y c f) :
    (case6BlockIndex i r m, ⟨i, case6Branch mid, x, y, c, f⟩) ∈ case6RowAt := by
  have hs := case6SourceRowBounds (i:=i) (r:=r) (m:=m) (mid:=mid)
    (x:=x) (y:=y) (c:=c) (f:=f) h
  obtain ⟨hx,hy,hf,hc⟩ := hs
  rw [case6RowAtOK,case6GenRows]
  refine List.mem_flatMap.mpr ⟨case6BlockIndex i r m,
    List.mem_range.mpr (case6BlockIndex_lt i r m h.1 h.2.1 h.2.2.1),?_⟩
  unfold case6GenRowsBlock
  rw [case6BlockParam_index i r m h.1 h.2.1 h.2.2.1]
  dsimp only
  refine List.mem_flatMap.mpr ⟨mid, by cases mid <;> simp, ?_⟩
  refine List.mem_flatMap.mpr ⟨x,List.mem_range.mpr hx,?_⟩
  refine List.mem_flatMap.mpr ⟨y,List.mem_range.mpr hy,?_⟩
  refine List.mem_flatMap.mpr ⟨f,List.mem_range.mpr hf,?_⟩
  refine List.mem_flatMap.mpr ⟨c,List.mem_range.mpr hc,?_⟩
  simp [h]

theorem case6IntegerRowZero_sliced {i r m : ℕ} {mid : Bool} {x y c f : ℕ}
    (h : case6IsRow i r m mid x y c f) :
      (∑ a : Fin case6LowList.length, case6LowCoeff a *
        case6RowEntryTmp i r m mid x y c f (case6LowCol a)) +
        case6TopCoeff * case6RowEntryTmp i r m mid x y c f case6Top = 0 := by
  have hp := case6RowAt_of_isRow_sliced h
  have hk : (⟨i, case6Branch mid, x, y, c, f⟩ : Case6RowKey) ∈
      case6BTable.map Prod.fst :=
    of_decide_eq_true (List.all_eq_true.mp case6RowAtKeysOK _ hp)
  have hh : case6RowValue (case6BlockIndex i r m,⟨i,case6Branch mid,x,y,c,f⟩)=0 :=
    of_decide_eq_true (case6RowChecks_of_mem hp)
  rw [case6RowValue_eq_full_sum_sliced i r m mid x y c f h.1 h.2.1 h.2.2.1 hk] at hh
  exact hh

theorem case6NormalizedRows_sliced : Case6RowChecks case6Weight :=
  case6Normalization_of_integerRows (fun i r m mid x y c f h =>
    case6IntegerRowZero_sliced (i:=i) (r:=r) (m:=m) (mid:=mid) (x:=x) (y:=y) (c:=c) (f:=f) h)

#print axioms case6RowValue_eq_full_sum_sliced
#print axioms case6RowValue_eq_list_sum_sliced
#print axioms case6RowAt_of_isRow_sliced
#print axioms case6IntegerRowZero_sliced
#print axioms case6NormalizedRows_sliced

end Conjectures.Erdos.P931.FourThree
