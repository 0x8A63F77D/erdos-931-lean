module
public import Erdos931.Curves.P931CurveBase
public import Erdos931.Foundations.P931IrreducibleBranch
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Map the actual exceptional polynomial to the official algebraic
closure, choose a geometric irreducible component, and use the official
plane-curve normalization/lifting theorem. -/

public section
noncomputable section
namespace P931.UpstreamCurve
open P931.UpstreamRadical
open OAI.NumberTheory.Vojta.Unbounded.Four

theorem inputK_U (x : Fin 2 → ℤ) (hx : ∀ i, 1 ≤ x i) : U (inputK x) := by
  have hp0 : (0 : ℚ) < (x 0 : ℚ) := by exact_mod_cast (show (0 : ℤ) < x 0 from zero_lt_one.trans_le (hx 0))
  have hp1 : (0 : ℚ) < (x 1 : ℚ) := by exact_mod_cast (show (0 : ℤ) < x 1 from zero_lt_one.trans_le (hx 1))
  have h0 : integerK (x 0) ≠ 0 := by
    intro h
    apply hp0.ne'
    apply FaithfulSMul.algebraMap_injective ℚ K
    simpa only [integerK,map_zero] using h
  have h1 : integerK (x 1) ≠ 0 := by
    intro h
    apply hp1.ne'
    apply FaithfulSMul.algebraMap_injective ℚ K
    simpa only [integerK,map_zero] using h
  have hlast : (-1 : ℚ) - (x 0 : ℚ) - (x 1 : ℚ) ≠ 0 := by linarith
  unfold U
  intro i
  fin_cases i
  · simp [coords]
  · simpa [coords,inputK] using h0
  · simpa [coords,inputK] using h1
  · have hz : algebraMap ℚ K ((-1:ℚ)-(x 0:ℚ)-(x 1:ℚ)) ≠ 0 := by
      intro h
      apply hlast
      apply FaithfulSMul.algebraMap_injective ℚ K
      simpa only [map_zero] using h
    simpa [coords,inputK,integerK] using hz

theorem algebraic_exceptional_polynomial (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i) :
    ∃ Q : Poly, Q ≠ 0 ∧
      ∀ x : Fin 2 → ℤ, (∀ i, 1 ≤ x i) → SharedBlockSupport k x →
        MvPolynomial.eval (inputK x) Q = 0 := by
  obtain ⟨P,hP,h⟩ := arithmetic_exceptional_curve k hk
  let Q := MvPolynomial.map (algebraMap ℚ K) P
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin 2) (algebraMap ℚ K)) :=
    MvPolynomial.map_injective _ (FaithfulSMul.algebraMap_injective ℚ K)
  have hQ : Q ≠ 0 := by
    intro hn
    apply hP
    apply hinj
    rw [map_zero]
    exact hn
  refine ⟨Q,hQ,?_⟩
  intro x hx hs
  have h' := h x hx hs
  change MvPolynomial.eval ((algebraMap ℚ K) ∘ (fun i => (x i : ℚ))) Q = 0
  rw [show Q = MvPolynomial.map (algebraMap ℚ K) P from rfl,
    ← MvPolynomial.map_eval, ← MvPolynomial.aeval_eq_eval, h',map_zero]

theorem geometric_irreducible_branch (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x) :
    ∃ s : Curve, ∃ T : Set (Fin 2 → ℤ), T ⊆ S ∧ T.Infinite ∧
      (∀ x ∈ T, inputK x ∈ locus s.poly) ∧
      (∀ i, ((fun x : Fin 2 → ℤ => x i) '' T).Infinite) := by
  classical
  obtain ⟨Q,hQ,hall⟩ := algebraic_exceptional_polynomial k hk
  obtain ⟨f,hf,has⟩ := UniqueFactorizationMonoid.exists_prime_factors Q hQ
  let Z := fun p : Poly => {x ∈ S | MvPolynomial.eval (inputK x) p = 0}
  let H := f.toFinset
  have cover : S ⊆ ⋃ q ∈ (H : Set Poly), Z q := by
    intro x hx
    have hQ0 := hall x (hgood x hx).1 (hgood x hx).2
    obtain ⟨R,hR⟩ := has.symm.dvd
    have hprod : MvPolynomial.eval (inputK x) f.prod = 0 := by
      rw [hR,map_mul,hQ0,zero_mul]
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod
    obtain ⟨q,hq,hq0⟩ := Multiset.mem_map.mp hprod
    exact Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr
      ⟨by simpa [H] using hq, ⟨hx,hq0⟩⟩⟩
  have hbranch : ∃ p : Poly, Irreducible p ∧ (Z p).Infinite := by
    by_contra! hn
    have hfin : (⋃ q ∈ (H : Set Poly), Z q).Finite :=
      H.finite_toSet.biUnion fun q hq =>
        hn q (hf q (by simpa [H] using hq)).irreducible
    exact hS (hfin.subset cover)
  obtain ⟨p,hp,hT⟩ := hbranch
  obtain ⟨x,hx⟩ := hT.nonempty
  have hm : (locus p).Nonempty := ⟨inputK x, inputK_U x (hgood x hx.1).1,hx.2⟩
  obtain ⟨s,ha⟩ := exists_curve hp hm
  refine ⟨s,Z p,fun x hx => hx.1,hT,?_,?_⟩
  · intro x hx
    exact locus_subset_of_dvd ha.dvd ⟨inputK_U x (hgood x hx.1).1,hx.2⟩
  · exact fun i => true_pairs_infinite_projection k hk _ hT (fun x hx => hgood x hx.1) i

theorem actual_lift_input (s : Curve) (x : Fin 2 → ℤ) (hx : ∀ i, 1 ≤ x i)
    (h : inputK x ∈ locus s.poly) :
    ∃ P : Place s.Fn, ∀ i, P.Reg (s.χ i) ∧ P.res (s.χ i) = inputK x i := by
  let : FunctionFieldTheory := functionFieldTheory
  obtain ⟨P,hP⟩ := s.exists_lift h
  have he : ∀ i, P.res (s.χ i) = inputK x i := by
    intro i
    fin_cases i
    · simpa [Curve.f,coords,Function.comp_def] using congrFun hP (1 : Fin 4)
    · simpa [Curve.f,coords,Function.comp_def] using congrFun hP (2 : Fin 4)
  refine ⟨P,fun i => ⟨P.reg_of_res_ne ?_,he i⟩⟩
  rw [he i]
  exact fun hz => (show x i ≠ 0 from (zero_lt_one.trans_le (hx i)).ne')
    (integerK_injective (hz.trans (by simp [integerK])))

theorem actual_infinite_lift (s : Curve) (T : Set (Fin 2 → ℤ)) (hT : T.Infinite)
    (h : ∀ x ∈ T, (∀ i, 1 ≤ x i) ∧ inputK x ∈ locus s.poly) :
    {P : Place s.Fn | ∃ x ∈ T, ∀ i, P.Reg (s.χ i) ∧ P.res (s.χ i) = inputK x i}.Infinite := by
  intro hV
  apply hT
  apply Set.Finite.of_finite_image (f := inputK) ?_ inputK_injective.injOn
  apply (hV.image (fun P => fun i => P.res (s.χ i))).subset
  rintro y ⟨x,hx,rfl⟩
  obtain ⟨P,hP⟩ := actual_lift_input s x (h x hx).1 (h x hx).2
  exact ⟨P, ⟨x,hx,hP⟩,funext fun i => (hP i).2⟩

theorem actual_chi_nonconstant (s : Curve) (T : Set (Fin 2 → ℤ))
    (h : ∀ x ∈ T, (∀ i, 1 ≤ x i) ∧ inputK x ∈ locus s.poly)
    (hproj : ∀ i, ((fun x : Fin 2 → ℤ => x i) '' T).Infinite) (i : Fin 2) :
    Nonconstant (s.χ i) := by
  let : FunctionFieldTheory := functionFieldTheory
  rintro ⟨a,ha⟩
  apply hproj i
  apply Set.Finite.of_finite_image (f := integerK) ?_ integerK_injective.injOn
  apply (Set.finite_singleton a).subset
  rintro y ⟨n,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨P,hP⟩ := actual_lift_input s x (h x hx).1 (h x hx).2
  have he := (hP i).2
  rw [← ha,P.res_algebraMap] at he
  exact he.symm

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.algebraic_exceptional_polynomial
#print axioms P931.UpstreamCurve.geometric_irreducible_branch
#print axioms P931.UpstreamCurve.actual_lift_input
#print axioms P931.UpstreamCurve.actual_infinite_lift
#print axioms P931.UpstreamCurve.actual_chi_nonconstant
