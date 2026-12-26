module
public import Erdos931.FourThree.Case7.Row.FourThreeCase7RowAll
public import Erdos931.FourThree.Case7.Core.FourThreeCase7Value
public import Erdos931.FourThree.Case7.Core.FourThreeCase7Conditional

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7RowValue_eq_full_sum_sliced (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (hi : i = 1 ∨ i = 3) (hr : r < 12) (hm : m < 6)
    (hk : (⟨i, case7Branch mid, x, y, c, f⟩ : Case7RowKey) ∈
      case7BTable.map Prod.fst) :
    case7RowValue (case7BlockIndex i r m, ⟨i, case7Branch mid, x, y, c, f⟩) =
      (∑ a : Fin case7LowList.length, case7LowCoeff a *
        case7RowEntryTmp i r m mid x y c f (case7LowCol a)) +
        case7TopCoeff * case7RowEntryTmp i r m mid x y c f case7Top := by
  rw [case7RowValue_eq_sum_fin i r m mid x y c f hi hr hm hk]
  let F : Col 21 × ℤ → ℤ := fun e => e.2 * case7RowEntryTmp i r m mid x y c f e.1
  let X : ℤ := case7TopCoeff * case7RowEntryTmp i r m mid x y c f case7Top
  exact bridgeGroupedSum case7Groups (fun g => g.entries) F
    (fun g => case7GroupBlock i r m g *
      case7BVal ⟨i, case7Branch mid, x, y, c, f⟩ g.s g.t)
    (fun g => if g.s = 6 ∧ g.t = 0 then X else 0) X
    (fun g hg => case7GroupBlock_mul_bVal i r m mid x y c f g hg hr)
    (case7TopIndicatorSum X)

theorem case7RowAt_of_isRow_sliced {i r m : ℕ} {mid : Bool} {x y c f : ℕ}
    (h : case7IsRow i r m mid x y c f) :
    (case7BlockIndex i r m, ⟨i, case7Branch mid, x, y, c, f⟩) ∈ case7RowAt := by
  have hs := case7SourceRowBounds (i:=i) (r:=r) (m:=m) (mid:=mid)
    (x:=x) (y:=y) (c:=c) (f:=f) h
  obtain ⟨hx, hy, hf, hc⟩ := hs
  rw [case7RowAtOK, case7GenRows]
  refine List.mem_flatMap.mpr ⟨case7BlockIndex i r m,
    List.mem_range.mpr (case7BlockIndex_lt i r m h.1 h.2.1 h.2.2.1), ?_⟩
  unfold case7GenRowsBlock
  rw [case7BlockParam_index i r m h.1 h.2.1 h.2.2.1]
  dsimp only
  refine List.mem_flatMap.mpr ⟨mid, by cases mid <;> simp, ?_⟩
  refine List.mem_flatMap.mpr ⟨x, List.mem_range.mpr hx, ?_⟩
  refine List.mem_flatMap.mpr ⟨y, List.mem_range.mpr hy, ?_⟩
  refine List.mem_flatMap.mpr ⟨f, List.mem_range.mpr hf, ?_⟩
  refine List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, ?_⟩
  simp [h]

theorem case7IntegerRowZero_sliced {i r m : ℕ} {mid : Bool} {x y c f : ℕ}
    (h : case7IsRow i r m mid x y c f) :
      (∑ a : Fin case7LowList.length, case7LowCoeff a *
        case7RowEntryTmp i r m mid x y c f (case7LowCol a)) +
        case7TopCoeff * case7RowEntryTmp i r m mid x y c f case7Top = 0 := by
  have hp := case7RowAt_of_isRow_sliced h
  have hk : (⟨i, case7Branch mid, x, y, c, f⟩ : Case7RowKey) ∈
      case7BTable.map Prod.fst :=
    of_decide_eq_true (List.all_eq_true.mp case7RowAtKeysOK _ hp)
  have hh : case7RowValue (case7BlockIndex i r m, ⟨i, case7Branch mid, x, y, c, f⟩) = 0 :=
    of_decide_eq_true (case7RowChecks_of_mem hp)
  rw [case7RowValue_eq_full_sum_sliced i r m mid x y c f h.1 h.2.1 h.2.2.1 hk] at hh
  exact hh

theorem case7NormalizedRows_sliced : Case7RowChecks case7Weight :=
  case7Normalization_of_integerRows (fun i r m mid x y c f h =>
    case7IntegerRowZero_sliced (i:=i) (r:=r) (m:=m) (mid:=mid) (x:=x) (y:=y) (c:=c) (f:=f) h)

#print axioms case7RowValue_eq_full_sum_sliced
#print axioms case7RowAt_of_isRow_sliced
#print axioms case7IntegerRowZero_sliced
#print axioms case7NormalizedRows_sliced

end Conjectures.Erdos.P931.FourThree
