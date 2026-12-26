module
public import Erdos931.FourThree.First.Row.FourThreeFirstRowAll
public import Erdos931.FourThree.First.Core.FourThreeFirstValue
public import Erdos931.FourThree.First.Core.FourThreeFirstConditional

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-! Actual exact source closure for the sliced source representation at
a28ad5105fce1819139bf3de243cbbf3fb30fef4.
Requires the separate, previously checked data branch. -/

theorem firstRowValue_eq_full_sum_sliced (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (hi : i = 1 ∨ i = 3) (hr : r < 9) (hm : m < 7)
    (hk : (⟨i, firstBranch mid, x, y, c, f⟩ : FirstRowKey) ∈
      firstBTable.map Prod.fst) :
    firstRowValue (firstBlockIndex i r m, ⟨i, firstBranch mid, x, y, c, f⟩) =
      (∑ a : Fin firstLowList.length, firstLowCoeff a *
        rowEntryTmp i r m mid x y c f (firstLowCol a)) +
        firstTopCoeff * rowEntryTmp i r m mid x y c f firstTop := by
  rw [firstRowValue_eq_sum_fin i r m mid x y c f hi hr hm hk]
  let F : Col 15 × ℤ → ℤ := fun e => e.2 * rowEntryTmp i r m mid x y c f e.1
  let X : ℤ := firstTopCoeff * rowEntryTmp i r m mid x y c f firstTop
  exact bridgeGroupedSum firstGroups (fun g => g.entries) F
    (fun g => firstGroupBlock i r m g *
      firstBVal ⟨i, firstBranch mid, x, y, c, f⟩ g.s g.t)
    (fun g => if g.s = 7 ∧ g.t = 0 then X else 0) X
    (fun g hg => groupBlock_mul_bVal i r m mid x y c f g hg hr)
    (firstTopIndicatorSum X)

theorem firstRowValue_eq_list_sum_sliced (i r m : ℕ) (mid : Bool) (x y c f : ℕ)
    (hi : i = 1 ∨ i = 3) (hr : r < 9) (hm : m < 7)
    (hk : (⟨i, firstBranch mid, x, y, c, f⟩ : FirstRowKey) ∈
      firstBTable.map Prod.fst) :
    firstRowValue (firstBlockIndex i r m, ⟨i, firstBranch mid, x, y, c, f⟩) =
      (firstLowList.map (fun e => e.2 * rowEntryTmp i r m mid x y c f e.1)).sum +
        firstTopCoeff * rowEntryTmp i r m mid x y c f firstTop := by
  rw [firstRowValue_eq_full_sum_sliced i r m mid x y c f hi hr hm hk]
  exact congrArg (fun v => v + firstTopCoeff * rowEntryTmp i r m mid x y c f firstTop)
    (bridgeFinSumGet firstLowList (fun e => e.2*rowEntryTmp i r m mid x y c f e.1))

theorem firstRowAt_of_isRow_sliced {i r m : ℕ} {mid : Bool} {x y c f : ℕ}
    (h : firstIsRow i r m mid x y c f) :
    (firstBlockIndex i r m, ⟨i, firstBranch mid, x, y, c, f⟩) ∈ firstRowAt := by
  have hs := firstSourceRowBounds (i:=i) (r:=r) (m:=m) (mid:=mid)
    (x:=x) (y:=y) (c:=c) (f:=f) h
  obtain ⟨hx,hy,hf,hc⟩ := hs
  rw [firstRowAtOK,firstGenRows]
  refine List.mem_flatMap.mpr ⟨firstBlockIndex i r m,
    List.mem_range.mpr (firstBlockIndex_lt i r m h.1 h.2.1 h.2.2.1),?_⟩
  unfold firstGenRowsBlock
  rw [firstBlockParam_index i r m h.1 h.2.1 h.2.2.1]
  dsimp only
  refine List.mem_flatMap.mpr ⟨mid, by cases mid <;> simp, ?_⟩
  refine List.mem_flatMap.mpr ⟨x,List.mem_range.mpr hx,?_⟩
  refine List.mem_flatMap.mpr ⟨y,List.mem_range.mpr hy,?_⟩
  refine List.mem_flatMap.mpr ⟨f,List.mem_range.mpr hf,?_⟩
  refine List.mem_flatMap.mpr ⟨c,List.mem_range.mpr hc,?_⟩
  simp [h]

theorem firstIntegerRowZero_sliced {i r m : ℕ} {mid : Bool} {x y c f : ℕ}
    (h : firstIsRow i r m mid x y c f) :
      (∑ a : Fin firstLowList.length, firstLowCoeff a *
        rowEntryTmp i r m mid x y c f (firstLowCol a)) +
        firstTopCoeff * rowEntryTmp i r m mid x y c f firstTop = 0 := by
  have hp := firstRowAt_of_isRow_sliced h
  have hk : (⟨i, firstBranch mid, x, y, c, f⟩ : FirstRowKey) ∈
      firstBTable.map Prod.fst :=
    of_decide_eq_true (List.all_eq_true.mp firstRowAtKeysOK _ hp)
  have hh : firstRowValue (firstBlockIndex i r m,⟨i,firstBranch mid,x,y,c,f⟩)=0 :=
    of_decide_eq_true (firstRowChecks_of_mem hp)
  rw [firstRowValue_eq_full_sum_sliced i r m mid x y c f h.1 h.2.1 h.2.2.1 hk] at hh
  exact hh

theorem firstNormalizedRows_sliced : FirstRowChecks firstWeight :=
  firstNormalization_of_integerRows (fun i r m mid x y c f h =>
    firstIntegerRowZero_sliced (i:=i) (r:=r) (m:=m) (mid:=mid) (x:=x) (y:=y) (c:=c) (f:=f) h)

#print axioms firstRowValue_eq_full_sum_sliced
#print axioms firstRowValue_eq_list_sum_sliced
#print axioms firstRowAt_of_isRow_sliced
#print axioms firstIntegerRowZero_sliced
#print axioms firstNormalizedRows_sliced

end Conjectures.Erdos.P931.FourThree
