module
public import Erdos931.Foundations.P931LowGenusBranch
public import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! Actual genus-zero parameter and coordinate transport on the official curve,
using the simple-pole theorem rather than a new parametrization assumption. -/

public section
noncomputable section
namespace P931.UpstreamCurve
open OAI.NumberTheory.Vojta.Unbounded.Four
open P931.UpstreamRadical
open scoped IntermediateField

theorem genus_zero_parameter (s : Curve) (hg : genus s.Fn = 0)
    (O : Place s.Fn) :
    ∃ e : RatFunc K ≃ₐ[K] s.Fn, LowGenus.Leading O 1 (e RatFunc.X) := by
  let : FunctionFieldTheory := functionFieldTheory
  obtain ⟨t, ht⟩ := LowGenus.exists_line hg O
  have hc := ht.nonconstant (by decide)
  have hgen : K⟮t⟯ = ⊤ := (fdeg_eq_one_iff hc).mp ht.degree
  let e := (RatFunc.algEquivOfTranscendental t hc.transcendental).trans
    ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)
  refine ⟨e, ?_⟩
  have he : e RatFunc.X = t := by
    simp [e, RatFunc.algEquivOfTranscendental_X]
  rw [he]
  exact ht

variable {F G : Type} [Field F] [Field G] [Algebra K F] [Algebra K G]
    [IsCurve F] [IsCurve G]

theorem simple_parameter_value_bijective {O : Place F} {t : F}
    (ht : LowGenus.Leading O 1 t) :
    Function.Bijective (fun P : Place F => P.value t) := by
  let : FunctionFieldTheory := functionFieldTheory
  constructor
  · intro P Q h
    cases hP : P.value t with
    | none =>
      have hQ : Q.value t = none := h.symm.trans hP
      exact (ht.unique_pole (P.value_eq_none_iff.mp hP)).trans
        (ht.unique_pole (Q.value_eq_none_iff.mp hQ)).symm
    | some a =>
      have hQ : Q.value t = some a := h.symm.trans hP
      have hp := P.value_eq_some_iff.mp hP
      have hq := Q.value_eq_some_iff.mp hQ
      have ho : O.ord t < 0 := by rw [ht.ord]; decide
      have p : P ≠ O := fun e => ho.not_ge (e ▸ hp.1)
      have q : Q ≠ O := fun e => ho.not_ge (e ▸ hq.1)
      exact ht.injective_one p q (hp.2.trans hq.2.symm)
  · intro a
    cases a with
    | none =>
      refine ⟨O, O.value_eq_none_iff.mpr ?_⟩
      rw [ht.ord]
      decide
    | some a =>
      obtain ⟨P, hp, hr⟩ := ht.exists_res (by decide) a
      exact ⟨P, P.value_eq_some_iff.mpr ⟨ht.reg hp, hr⟩⟩

theorem poles_equiv (e : F ≃ₐ[K] G) (x : F) :
    poles (e x) = divisorEquiv e (poles x) := by
  let : FunctionFieldTheory := functionFieldTheory
  ext P
  rw [divisorEquiv_apply, poles_apply, poles_apply, placeEquiv_ord]

theorem degree_equiv (e : F ≃ₐ[K] G) (x : F) :
    fdeg (e x) = fdeg x := by
  have := congrArg deg (poles_equiv e x)
  rw [deg_poles, deg_divisorEquiv, deg_poles] at this
  exact_mod_cast this

theorem poleUnion_card_equiv (e : F ≃ₐ[K] G) (x y : F) :
    (poleUnion (e x) (e y)).card = (poleUnion x y).card := by
  classical
  have heq : poleUnion (e x) (e y) =
      (poleUnion x y).map (placeEquiv e).symm.toEmbedding := by
    ext P
    simp only [poleUnion, Finset.mem_union, Finset.mem_map, Finsupp.mem_support_iff,
      poles_equiv, divisorEquiv_apply, Equiv.toEmbedding_apply]
    constructor
    · intro h
      exact ⟨placeEquiv e P, h, (placeEquiv e).symm_apply_apply P⟩
    · rintro ⟨Q, hQ, h⟩
      subst P
      simpa only [Equiv.apply_symm_apply] using hQ
  rw [heq, Finset.card_map]

instance rationalFunction_isCurve : IsCurve (RatFunc K) where
  exists_nonconstant_finite := by
    refine ⟨RatFunc.X, nonconstant_iff_transcendental.mpr RatFunc.transcendental_X,
      FiniteDimensional.of_finrank_pos ?_⟩
    rw [IntermediateField.finrank_eq_one_iff_eq_top.mpr RatFunc.adjoin_X]
    decide

theorem infinite_branch_rational_parameter
    (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i) (s : Curve)
    (T : Set (Fin 2 → ℤ)) (hT : T.Infinite)
    (hgood : ∀ x ∈ T, (∀ i, 1 ≤ x i) ∧ P931.UpstreamRadical.SharedBlockSupport k x)
    (hlocus : ∀ x ∈ T, inputK x ∈ locus s.poly) :
    ∃ e : s.Fn ≃ₐ[K] RatFunc K,
      (∀ i, Nonconstant (e (s.χ i))) ∧
      (poleUnion (e (s.χ 0)) (e (s.χ 1))).card ≤ 2 ∧
      (∀ i, fdeg (e (s.χ i)) = fdeg (s.χ i)) ∧
      ∀ x ∈ T, ∃ P : Place (RatFunc K),
        ∀ i, P.Reg (e (s.χ i)) ∧ P.res (e (s.χ i)) = inputK x i := by
  let : FunctionFieldTheory := functionFieldTheory
  obtain ⟨hg, hp⟩ := infinite_integral_branch_low_genus k hk s T hT hgood hlocus
  have hnc (i : Fin 2) : Nonconstant (s.χ i) :=
    actual_chi_nonconstant s T
      (fun x hx => ⟨(hgood x hx).1, hlocus x hx⟩)
      (true_pairs_infinite_projection k hk T hT hgood) i
  obtain ⟨O, _⟩ := (hnc 0).exists_pole
  obtain ⟨e, _⟩ := genus_zero_parameter s hg O
  refine ⟨e.symm, fun i => (hnc i).map e.symm.toAlgHom, ?_,
    fun i => degree_equiv e.symm (s.χ i), ?_⟩
  · rw [poleUnion_card_equiv]
    exact hp
  · intro x hx
    obtain ⟨P, hP⟩ := actual_lift_input s x (hgood x hx).1 (hlocus x hx)
    refine ⟨placeEquiv e P, ?_⟩
    intro i
    simpa only [placeEquiv_reg, placeEquiv_res, AlgEquiv.apply_symm_apply] using hP i

theorem ratFunc_degree_eq_num_denom (f : RatFunc K) (hf : Nonconstant f) :
    fdeg f = max f.num.natDegree f.denom.natDegree := by
  let : FunctionFieldTheory := functionFieldTheory
  rw [hf.fdeg_eq, RatFunc.finrank_eq_max_natDegree]

theorem ratFunc_X_simple_parameter :
    ∃ O : Place (RatFunc K), LowGenus.Leading O 1 (RatFunc.X : RatFunc K) := by
  let : FunctionFieldTheory := functionFieldTheory
  have hx : Nonconstant (RatFunc.X : RatFunc K) :=
    nonconstant_iff_transcendental.mpr RatFunc.transcendental_X
  obtain ⟨O, hO⟩ := hx.exists_pole
  have hdeg : fdeg (RatFunc.X : RatFunc K) = 1 := by
    rw [hx.fdeg_eq]
    exact IntermediateField.finrank_eq_one_iff_eq_top.mpr RatFunc.adjoin_X
  have hord : O.ord (RatFunc.X : RatFunc K) ≤ -(1 : ℤ) := by omega
  exact ⟨O, LowGenus.Leading.of_degree hord hdeg.le (by decide)⟩

theorem ratFunc_projective_place_bijective :
    Function.Bijective (fun P : Place (RatFunc K) => P.value RatFunc.X) := by
  obtain ⟨O, hO⟩ := ratFunc_X_simple_parameter
  exact simple_parameter_value_bijective hO

theorem transported_coordinates_generate (s : Curve) (e : s.Fn ≃ₐ[K] RatFunc K) :
    IntermediateField.adjoin K (Set.range fun i : Fin 2 => e (s.χ i)) = ⊤ := by
  let A := IntermediateField.adjoin K (Set.range fun i : Fin 2 => e (s.χ i))
  have htop : A.comap e.toAlgHom = ⊤ := by
    apply s.eq_top
    intro i
    change e (s.χ i) ∈ A
    apply IntermediateField.subset_adjoin
    exact ⟨i, rfl⟩
  change A = ⊤
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := e.surjective x
  change y ∈ A.comap e.toAlgHom
  rw [htop]
  trivial

theorem infinite_shared_block_rational_branch
    (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x) :
    ∃ f : Fin 2 → RatFunc K, ∃ T : Set (Fin 2 → ℤ),
      T ⊆ S ∧ T.Infinite ∧
      (∀ i, Nonconstant (f i)) ∧
      IntermediateField.adjoin K (Set.range f) = ⊤ ∧
      (poleUnion (f 0) (f 1)).card ≤ 2 ∧
      (∀ i, fdeg (f i) = max (f i).num.natDegree (f i).denom.natDegree) ∧
      ∀ x ∈ T, ∃ P : Place (RatFunc K),
        ∀ i, P.Reg (f i) ∧ P.res (f i) = inputK x i := by
  obtain ⟨s, T, hTS, hT, hlocus, _⟩ := geometric_irreducible_branch k hk S hS hgood
  obtain ⟨e, hn, hp, _, hLift⟩ :=
    infinite_branch_rational_parameter k hk s T hT
      (fun x hx => hgood x (hTS hx)) hlocus
  exact ⟨fun i => e (s.χ i), T, hTS, hT, hn,
    transported_coordinates_generate s e, hp, fun i => ratFunc_degree_eq_num_denom _ (hn i), hLift⟩

end P931.UpstreamCurve

#print axioms P931.UpstreamCurve.genus_zero_parameter
#print axioms P931.UpstreamCurve.poles_equiv
#print axioms P931.UpstreamCurve.degree_equiv
#print axioms P931.UpstreamCurve.poleUnion_card_equiv
#print axioms P931.UpstreamCurve.infinite_branch_rational_parameter
#print axioms P931.UpstreamCurve.simple_parameter_value_bijective

#print axioms P931.UpstreamCurve.ratFunc_degree_eq_num_denom
#print axioms P931.UpstreamCurve.ratFunc_X_simple_parameter
#print axioms P931.UpstreamCurve.ratFunc_projective_place_bijective
#print axioms P931.UpstreamCurve.transported_coordinates_generate
#print axioms P931.UpstreamCurve.infinite_shared_block_rational_branch
