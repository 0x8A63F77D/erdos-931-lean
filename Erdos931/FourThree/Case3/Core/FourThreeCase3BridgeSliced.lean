module
public import Erdos931.FourThree.Case3.Row.FourThreeCase3RowAll
public import Erdos931.FourThree.Case3.Core.FourThreeCase3Value
public import Erdos931.FourThree.Case3.Core.FourThreeCase3Conditional

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-! Actual exact source closure for the frozen case3 representation,
generated from the pinned source and checked under the kernel. -/

theorem case3RowValue_eq_full_sum_sliced (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (hi : i = 1 ∨ i = 3) (hr : r < 11) (hm : m < 6)
    (hk : (⟨i, case3Branch mid, x, y, c, f⟩ : Case3RowKey) ∈
      case3BTable.map Prod.fst) :
    case3RowValue (case3BlockIndex i r m, ⟨i, case3Branch mid, x, y, c, f⟩) =
      (∑ a : Fin case3LowList.length, case3LowCoeff a *
        case3RowEntryTmp i r m mid x y c f (case3LowCol a)) +
        case3TopCoeff * case3RowEntryTmp i r m mid x y c f case3Top := by
  rw [case3RowValue_eq_sum_fin i r m mid x y c f hi hr hm hk]
  let F : Col 20 × ℤ → ℤ := fun e => e.2 * case3RowEntryTmp i r m mid x y c f e.1
  let X : ℤ := case3TopCoeff * case3RowEntryTmp i r m mid x y c f case3Top
  exact bridgeGroupedSum case3Groups (fun g => g.entries) F
    (fun g => case3GroupBlock i r m g *
      case3BVal ⟨i, case3Branch mid, x, y, c, f⟩ g.s g.t)
    (fun g => if g.s = 6 ∧ g.t = 0 then X else 0) X
    (fun g hg => case3GroupBlock_mul_bVal i r m mid x y c f g hg hr)
    (case3TopIndicatorSum X)

theorem case3RowValue_eq_list_sum_sliced (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (hi : i = 1 ∨ i = 3) (hr : r < 11) (hm : m < 6)
    (hk : (⟨i, case3Branch mid, x, y, c, f⟩ : Case3RowKey) ∈
      case3BTable.map Prod.fst) :
    case3RowValue (case3BlockIndex i r m, ⟨i, case3Branch mid, x, y, c, f⟩) =
      (case3LowList.map (fun e => e.2 * case3RowEntryTmp i r m mid x y c f e.1)).sum +
        case3TopCoeff * case3RowEntryTmp i r m mid x y c f case3Top := by
  rw [case3RowValue_eq_full_sum_sliced i r m mid x y c f hi hr hm hk]
  exact congrArg (fun v => v + case3TopCoeff * case3RowEntryTmp i r m mid x y c f case3Top)
    (bridgeFinSumGet case3LowList (fun e => e.2*case3RowEntryTmp i r m mid x y c f e.1))

theorem case3RowAt_of_isRow_sliced {i r m : ℕ} {mid : Bool} {x y c f : ℕ}
    (h : case3IsRow i r m mid x y c f) :
    (case3BlockIndex i r m, ⟨i, case3Branch mid, x, y, c, f⟩) ∈ case3RowAt := by
  have hs := case3SourceRowBounds (i:=i) (r:=r) (m:=m) (mid:=mid)
    (x:=x) (y:=y) (c:=c) (f:=f) h
  obtain ⟨hx,hy,hf,hc⟩ := hs
  rw [case3RowAtOK,case3GenRows]
  refine List.mem_flatMap.mpr ⟨case3BlockIndex i r m,
    List.mem_range.mpr (case3BlockIndex_lt i r m h.1 h.2.1 h.2.2.1),?_⟩
  unfold case3GenRowsBlock
  rw [case3BlockParam_index i r m h.1 h.2.1 h.2.2.1]
  dsimp only
  refine List.mem_flatMap.mpr ⟨mid, by cases mid <;> simp, ?_⟩
  refine List.mem_flatMap.mpr ⟨x,List.mem_range.mpr hx,?_⟩
  refine List.mem_flatMap.mpr ⟨y,List.mem_range.mpr hy,?_⟩
  refine List.mem_flatMap.mpr ⟨f,List.mem_range.mpr hf,?_⟩
  refine List.mem_flatMap.mpr ⟨c,List.mem_range.mpr hc,?_⟩
  simp [h]

theorem case3IntegerRowZero_sliced {i r m : ℕ} {mid : Bool} {x y c f : ℕ}
    (h : case3IsRow i r m mid x y c f) :
      (∑ a : Fin case3LowList.length, case3LowCoeff a *
        case3RowEntryTmp i r m mid x y c f (case3LowCol a)) +
        case3TopCoeff * case3RowEntryTmp i r m mid x y c f case3Top = 0 := by
  have hp := case3RowAt_of_isRow_sliced h
  have hk : (⟨i, case3Branch mid, x, y, c, f⟩ : Case3RowKey) ∈
      case3BTable.map Prod.fst :=
    of_decide_eq_true (List.all_eq_true.mp case3RowAtKeysOK _ hp)
  have hh : case3RowValue (case3BlockIndex i r m,⟨i,case3Branch mid,x,y,c,f⟩)=0 :=
    of_decide_eq_true (case3RowChecks_of_mem hp)
  rw [case3RowValue_eq_full_sum_sliced i r m mid x y c f h.1 h.2.1 h.2.2.1 hk] at hh
  exact hh

theorem case3NormalizedRows_sliced : Case3RowChecks case3Weight :=
  case3Normalization_of_integerRows (fun i r m mid x y c f h =>
    case3IntegerRowZero_sliced (i:=i) (r:=r) (m:=m) (mid:=mid) (x:=x) (y:=y) (c:=c) (f:=f) h)

#print axioms case3RowValue_eq_full_sum_sliced
#print axioms case3RowValue_eq_list_sum_sliced
#print axioms case3RowAt_of_isRow_sliced
#print axioms case3IntegerRowZero_sliced
#print axioms case3NormalizedRows_sliced

end Conjectures.Erdos.P931.FourThree
