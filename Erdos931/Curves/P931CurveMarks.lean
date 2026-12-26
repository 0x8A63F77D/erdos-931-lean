module
public import Erdos931.Curves.P931CurveShifts
import Mathlib.Tactic.FinCases

public section
noncomputable section
namespace P931.UpstreamCurve
open OAI.NumberTheory.Vojta.Unbounded.Four

variable {F : Type} [Field F] [Algebra K F] [IsCurve F]

@[expose] def shiftedTuple (x y : F) (a b : K) : Fin 4 → F :=
  ![1,x-algebraMap K F a,y-algebraMap K F b,1]

omit [IsCurve F] in
theorem shiftedTuple_ne_zero {x y : F} (hx : Nonconstant x) (hy : Nonconstant y) (a b : K) :
    ∀ i, shiftedTuple x y a b i ≠ 0 := by
  intro i
  fin_cases i
  · simp [shiftedTuple]
  · exact sub_ne_zero.mpr (hx.ne a)
  · exact sub_ne_zero.mpr (hy.ne b)
  · simp [shiftedTuple]

theorem shiftedTuple_generate (s : Curve) (a b : K) :
    IntermediateField.adjoin K (Set.range (shiftedTuple (s.χ 0) (s.χ 1) a b)) = ⊤ := by
  apply s.eq_top
  intro i
  let A := IntermediateField.adjoin K (Set.range (shiftedTuple (s.χ 0) (s.χ 1) a b))
  have h1 : shiftedTuple (s.χ 0) (s.χ 1) a b 1 ∈ A :=
    by apply IntermediateField.subset_adjoin; exact ⟨1,rfl⟩
  have h2 : shiftedTuple (s.χ 0) (s.χ 1) a b 2 ∈ A :=
    by apply IntermediateField.subset_adjoin; exact ⟨2,rfl⟩
  change s.χ i ∈ A
  fin_cases i
  · simpa [shiftedTuple] using A.add_mem h1 (A.algebraMap_mem a)
  · simpa [shiftedTuple] using A.add_mem h2 (A.algebraMap_mem b)

theorem shiftedTuple_lineDiv (x y : F) (a b : K) :
    lineDiv (shiftedTuple x y a b) = poles x ⊔ poles y := by
  let : FunctionFieldTheory := functionFieldTheory
  let t := shiftedTuple x y a b
  have hz : 0 ≤ lineDiv t := by
    simpa [t,shiftedTuple] using neg_divs_le_lineDiv t (0:Fin 4)
  have hzero : 0 ≤ poles x ⊔ poles y := (poles_nonneg x).trans le_sup_left
  apply le_antisymm
  · apply lineDiv_le_iff.mpr
    intro i
    fin_cases i
    · simpa [shiftedTuple] using hzero
    · calc
        -divs (shiftedTuple x y a b 1) ≤ poles (shiftedTuple x y a b 1) := le_sup_left
        _ = poles x := by simp [shiftedTuple]
        _ ≤ poles x ⊔ poles y := le_sup_left
    · calc
        -divs (shiftedTuple x y a b 2) ≤ poles (shiftedTuple x y a b 2) := le_sup_left
        _ = poles y := by simp [shiftedTuple]
        _ ≤ poles x ⊔ poles y := le_sup_right
    · simpa [shiftedTuple] using hzero
  · apply sup_le
    · rw [← poles_sub_C x a]
      exact sup_le (by simpa [t,shiftedTuple] using neg_divs_le_lineDiv t (1:Fin 4)) hz
    · rw [← poles_sub_C y b]
      exact sup_le (by simpa [t,shiftedTuple] using neg_divs_le_lineDiv t (2:Fin 4)) hz

theorem shiftedTuple_marks (x y : F) (hx : Nonconstant x) (hy : Nonconstant y) (a b : K) :
    marks (shiftedTuple x y a b) =
      ((poleUnion x y : Finset (Place F)) : Set (Place F)) ∪
        fiber x (some a) ∪ fiber y (some b) := by
  classical
  let : FunctionFieldTheory := functionFieldTheory
  ext P
  have hposX : P ∈ fiber x (some a) ↔ 0 < P.ord (x-algebraMap K F a) := by
    change P.value x = some a ↔ _
    rw [P.value_eq_iff_van]
    simp [Place.Van, sub_ne_zero.mpr (hx.ne a)]
  have hposY : P ∈ fiber y (some b) ↔ 0 < P.ord (y-algebraMap K F b) := by
    change P.value y = some b ↔ _
    rw [P.value_eq_iff_van]
    simp [Place.Van, sub_ne_zero.mpr (hy.ne b)]
  have hnegX : P ∈ (poles x).support ↔ P.ord (x-algebraMap K F a) < 0 := by
    rw [← poles_sub_C x a, Finsupp.mem_support_iff, ne_eq,poles_apply_eq_zero,not_le]
  have hnegY : P ∈ (poles y).support ↔ P.ord (y-algebraMap K F b) < 0 := by
    rw [← poles_sub_C y b, Finsupp.mem_support_iff, ne_eq,poles_apply_eq_zero,not_le]
  have hmark : P ∈ marks (shiftedTuple x y a b) ↔
      P.ord (x-algebraMap K F a) ≠ 0 ∨ P.ord (y-algebraMap K F b) ≠ 0 := by
    constructor
    · rintro ⟨i,j,h⟩
      by_contra! hn
      fin_cases i <;> fin_cases j <;> simp_all [shiftedTuple]
    · rintro (h|h)
      · exact ⟨1,0,by simpa [shiftedTuple] using h⟩
      · exact ⟨2,0,by simpa [shiftedTuple] using h⟩
  rw [hmark]
  simp only [Set.mem_union, Finset.mem_coe, poleUnion, Finset.mem_union,hnegX,hnegY,hposX,hposY]
  omega

theorem shiftedTuple_generic_marks_count (x y : F) (hx : Nonconstant x) (hy : Nonconstant y) :
    ∃ a b : ℤ, (marks (shiftedTuple x y (integerK a) (integerK b))).ncard =
      (poleUnion x y).card + fdeg x + fdeg y := by
  classical
  let : FunctionFieldTheory := functionFieldTheory
  obtain ⟨a,b,ha,hb,hA,hB,hAB⟩ := integer_generic_disjoint_fibers x y hx hy
  let S : Set (Place F) := (poleUnion x y : Finset (Place F))
  let X := fiber x (some (integerK a))
  let Y := fiber y (some (integerK b))
  have hS : S.Finite := (poleUnion x y).finite_toSet
  have hX : X.Finite := hx.finite_fiber _
  have hY : Y.Finite := hy.finite_fiber _
  have hSY : Disjoint (S ∪ X) Y := disjoint_sup_left.mpr ⟨hB.symm,hAB⟩
  refine ⟨a,b,?_⟩
  rw [shiftedTuple_marks x y hx hy]
  change (S ∪ X ∪ Y).ncard = _
  rw [Set.ncard_union_eq hSY (hS.union hX) hY, Set.ncard_union_eq hA.symm hS hX]
  simp [Y,ha,hb]

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.shiftedTuple_generate
#print axioms P931.UpstreamCurve.shiftedTuple_lineDiv
#print axioms P931.UpstreamCurve.shiftedTuple_marks
#print axioms P931.UpstreamCurve.shiftedTuple_generic_marks_count
