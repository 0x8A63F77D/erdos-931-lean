module
public import Erdos931.Curves.P931CurveBase
import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice

/-! Actual generic simple fibres over integer shifts, avoiding any fixed
finite set of places, from the proved upstream FunctionFieldTheory. -/

public section
noncomputable section
namespace P931.UpstreamCurve

open OAI.NumberTheory.Vojta.Unbounded.Four
open Filter

theorem exists_integer_cofinite (p : K → Prop) (h : ∀ᶠ a in cofinite, p a) :
    ∃ n : ℤ, p (integerK n) := by
  classical
  have hb := eventually_cofinite.mp h
  by_contra! hn
  exact (Set.infinite_range_of_injective integerK_injective)
    (hb.subset (by rintro a ⟨n,rfl⟩; exact hn n))

variable {F : Type} [Field F] [Algebra K F] [IsCurve F]

theorem integer_generic_fiber_avoiding (x : F) (hx : Nonconstant x)
    (S : Finset (Place F)) :
    ∃ a : ℤ, (fiber x (some (integerK a))).ncard = fdeg x ∧
      Disjoint (fiber x (some (integerK a))) (S : Set (Place F)) := by
  classical
  let : FunctionFieldTheory := functionFieldTheory
  let bad := S.image (fun P => P.res x)
  have hav : ∀ᶠ a : K in cofinite, a ∉ (bad : Set K) :=
    bad.finite_toSet.eventually_cofinite_notMem
  obtain ⟨a,hcard,ha⟩ := exists_integer_cofinite _
    ((generic_fiber hx).and hav)
  refine ⟨a,hcard,Set.disjoint_left.mpr ?_⟩
  intro P hP hS
  have hres := (P.value_eq_some_iff.mp hP).2
  exact ha (Finset.mem_image.mpr ⟨P,hS,hres⟩)

@[expose] def poleUnion (x y : F) : Finset (Place F) := by
  classical
  exact (poles x).support ∪ (poles y).support

theorem integer_generic_disjoint_fibers (x y : F)
    (hx : Nonconstant x) (hy : Nonconstant y) :
    ∃ a b : ℤ,
      (fiber x (some (integerK a))).ncard = fdeg x ∧
      (fiber y (some (integerK b))).ncard = fdeg y ∧
      Disjoint (fiber x (some (integerK a))) (poleUnion x y : Set (Place F)) ∧
      Disjoint (fiber y (some (integerK b))) (poleUnion x y : Set (Place F)) ∧
      Disjoint (fiber x (some (integerK a))) (fiber y (some (integerK b))) := by
  classical
  let : FunctionFieldTheory := functionFieldTheory
  let S := poleUnion x y
  obtain ⟨a,ha,hA⟩ := integer_generic_fiber_avoiding x hx S
  let A := fiber x (some (integerK a))
  have hAfinite : A.Finite := hx.finite_fiber _
  let T := S ∪ hAfinite.toFinset
  obtain ⟨b,hb,hB⟩ := integer_generic_fiber_avoiding y hy T
  have hST : (S : Set (Place F)) ⊆ (T : Set (Place F)) :=
    fun P hP => Finset.mem_union_left _ hP
  have hAT : A ⊆ (T : Set (Place F)) :=
    fun P hP => Finset.mem_union_right _ (hAfinite.mem_toFinset.mpr hP)
  exact ⟨a,b,ha,hb,hA,hB.mono_right hST,(hB.mono_right hAT).symm⟩

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.exists_integer_cofinite
#print axioms P931.UpstreamCurve.integer_generic_fiber_avoiding
#print axioms P931.UpstreamCurve.integer_generic_disjoint_fibers
