module
public import Erdos931.FourThree.Case4.Row.FourThreeCase4RowAll
public import Erdos931.FourThree.Case4.Core.FourThreeCase4Value
public import Erdos931.FourThree.Case4.Core.FourThreeCase4Conditional

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case4RowValue_eq_full_sum_sliced (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (hi : i = 1 ∨ i = 3) (hr : r < 12) (hm : m < 6)
    (hk : (⟨i, case4Branch mid, x, y, c, f⟩ : Case4RowKey) ∈
      case4BTable.map Prod.fst) :
    case4RowValue (case4BlockIndex i r m, ⟨i, case4Branch mid, x, y, c, f⟩) =
      (∑ a : Fin case4LowList.length, case4LowCoeff a *
        case4RowEntryTmp i r m mid x y c f (case4LowCol a)) +
        case4TopCoeff * case4RowEntryTmp i r m mid x y c f case4Top := by
  rw [case4RowValue_eq_sum_fin i r m mid x y c f hi hr hm hk]
  let F : Col 21 × ℤ → ℤ := fun e => e.2 * case4RowEntryTmp i r m mid x y c f e.1
  let X : ℤ := case4TopCoeff * case4RowEntryTmp i r m mid x y c f case4Top
  exact bridgeGroupedSum case4Groups (fun g => g.entries) F
    (fun g => case4GroupBlock i r m g *
      case4BVal ⟨i, case4Branch mid, x, y, c, f⟩ g.s g.t)
    (fun g => if g.s = 7 ∧ g.t = 0 then X else 0) X
    (fun g hg => case4GroupBlock_mul_bVal i r m mid x y c f g hg hr)
    (case4TopIndicatorSum X)

theorem case4RowAt_of_isRow_sliced {i r m : ℕ} {mid : Bool} {x y c f : ℕ}
    (h : case4IsRow i r m mid x y c f) :
    (case4BlockIndex i r m, ⟨i, case4Branch mid, x, y, c, f⟩) ∈ case4RowAt := by
  have hs := case4SourceRowBounds (i:=i) (r:=r) (m:=m) (mid:=mid)
    (x:=x) (y:=y) (c:=c) (f:=f) h
  obtain ⟨hx, hy, hf, hc⟩ := hs
  rw [case4RowAtOK, case4GenRows]
  refine List.mem_flatMap.mpr ⟨case4BlockIndex i r m,
    List.mem_range.mpr (case4BlockIndex_lt i r m h.1 h.2.1 h.2.2.1), ?_⟩
  unfold case4GenRowsBlock
  rw [case4BlockParam_index i r m h.1 h.2.1 h.2.2.1]
  dsimp only
  refine List.mem_flatMap.mpr ⟨mid, by cases mid <;> simp, ?_⟩
  refine List.mem_flatMap.mpr ⟨x, List.mem_range.mpr hx, ?_⟩
  refine List.mem_flatMap.mpr ⟨y, List.mem_range.mpr hy, ?_⟩
  refine List.mem_flatMap.mpr ⟨f, List.mem_range.mpr hf, ?_⟩
  refine List.mem_flatMap.mpr ⟨c, List.mem_range.mpr hc, ?_⟩
  simp [h]

theorem case4IntegerRowZero_sliced {i r m : ℕ} {mid : Bool} {x y c f : ℕ}
    (h : case4IsRow i r m mid x y c f) :
      (∑ a : Fin case4LowList.length, case4LowCoeff a *
        case4RowEntryTmp i r m mid x y c f (case4LowCol a)) +
        case4TopCoeff * case4RowEntryTmp i r m mid x y c f case4Top = 0 := by
  have hp := case4RowAt_of_isRow_sliced h
  have hk : (⟨i, case4Branch mid, x, y, c, f⟩ : Case4RowKey) ∈
      case4BTable.map Prod.fst :=
    of_decide_eq_true (List.all_eq_true.mp case4RowAtKeysOK _ hp)
  have hh : case4RowValue (case4BlockIndex i r m, ⟨i, case4Branch mid, x, y, c, f⟩) = 0 :=
    of_decide_eq_true (case4RowChecks_of_mem hp)
  rw [case4RowValue_eq_full_sum_sliced i r m mid x y c f h.1 h.2.1 h.2.2.1 hk] at hh
  exact hh

theorem case4NormalizedRows_sliced : Case4RowChecks case4Weight :=
  case4Normalization_of_integerRows (fun i r m mid x y c f h =>
    case4IntegerRowZero_sliced (i:=i) (r:=r) (m:=m) (mid:=mid) (x:=x) (y:=y) (c:=c) (f:=f) h)

#print axioms case4RowValue_eq_full_sum_sliced
#print axioms case4RowAt_of_isRow_sliced
#print axioms case4IntegerRowZero_sliced
#print axioms case4NormalizedRows_sliced

end Conjectures.Erdos.P931.FourThree
