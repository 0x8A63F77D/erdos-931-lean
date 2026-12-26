module
public import Erdos931.Foundations.P931RatFuncPlaces
public import Mathlib.FieldTheory.Galois.Infinite

/-! Rational descent of an actual infinite irreducible branch.
The density step uses the already proved finite support theorem rather
than taking a new algebraic-geometric intersection axiom. -/
public section
noncomputable section
namespace P931.UpstreamCurve
open OAI.NumberTheory.Vojta.Unbounded.Four

theorem infinite_integral_branch_equation_dvd (s : Curve)
    (T : Set (Fin 2 → ℤ)) (hT : T.Infinite)
    (hgood : ∀ x ∈ T, (∀ i, 1 ≤ x i) ∧ inputK x ∈ locus s.poly)
    (q : Poly) (hq : ∀ x ∈ T, MvPolynomial.eval (inputK x) q = 0) :
    s.poly ∣ q := by
  let : FunctionFieldTheory := functionFieldTheory
  apply (s.aeval_ker q).mp
  by_contra hn
  have hinf := actual_infinite_lift s T hT hgood
  apply hinf
  apply (FinitenessOfSupport.finite (MvPolynomial.aeval s.χ q)).subset
  intro P hP
  obtain ⟨x, hx, he⟩ := hP
  have hr := P.reg_mv (fun i => (he i).1) q
  have hres := P.res_mv (fun i => (he i).1) q
  have heq : P.res ∘ s.χ = inputK x := funext fun i => (he i).2
  rw [heq, hq x hx] at hres
  have hv := (P.res_eq_zero_iff hr).mp hres
  exact ((P.van_iff hn).mp hv).ne'

theorem polynomial_map_monic_eq (s : Curve) (σ : K ≃ₐ[ℚ] K)
    (hdvd : s.poly ∣ MvPolynomial.map σ.toRingEquiv.toRingHom s.poly) :
    MvPolynomial.map σ.toRingEquiv.toRingHom s.poly = s.poly := by
  let q := MvPolynomial.map σ.toRingEquiv.toRingHom s.poly
  have hp : s.poly ≠ 0 := s.valid.irr.ne_zero
  have hq : q ≠ 0 := by
    intro h
    apply hp
    apply MvPolynomial.map_injective σ.toRingEquiv.toRingHom σ.injective
    simpa [q] using h
  have hsupport : q.support = s.poly.support :=
    MvPolynomial.support_map_of_injective _ σ.injective
  have hdeg : q.totalDegree = s.poly.totalDegree := by
    unfold MvPolynomial.totalDegree
    rw [hsupport]
  have hmonic : MonomialOrder.lex.leadingCoeff q = 1 := by
    have hlex : MonomialOrder.lex.degree q = MonomialOrder.lex.degree s.poly := by
      unfold MonomialOrder.degree
      rw [hsupport]
    unfold MonomialOrder.leadingCoeff
    rw [hlex]
    change (MvPolynomial.map σ.toRingEquiv.toRingHom s.poly).coeff
      (MonomialOrder.lex.degree s.poly) = 1
    rw [MvPolynomial.coeff_map]
    change σ (MonomialOrder.lex.leadingCoeff s.poly) = 1
    rw [s.valid.monic, map_one]
  obtain ⟨r, hr⟩ := hdvd
  change q = s.poly * r at hr
  have hr0 : r ≠ 0 := by
    intro h
    apply hq
    simp [hr,h]
  have hrd : r.totalDegree = 0 := by
    rw [hr, MvPolynomial.totalDegree_mul_of_isDomain hp hr0] at hdeg
    omega
  have heq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hrd
  rw [hr, MonomialOrder.leadingCoeff_mul, s.valid.monic, one_mul, heq,
    MonomialOrder.leadingCoeff_C] at hmonic
  change q = s.poly
  rw [hr, heq, hmonic, MvPolynomial.C_1, mul_one]

theorem infinite_integral_branch_galois_fixed (s : Curve)
    (T : Set (Fin 2 → ℤ)) (hT : T.Infinite)
    (hgood : ∀ x ∈ T, (∀ i, 1 ≤ x i) ∧ inputK x ∈ locus s.poly)
    (σ : K ≃ₐ[ℚ] K) :
    MvPolynomial.map σ.toRingEquiv.toRingHom s.poly = s.poly := by
  apply polynomial_map_monic_eq s σ
  apply infinite_integral_branch_equation_dvd s T hT hgood
  intro x hx
  have he : σ ∘ inputK x = inputK x := by
    funext i
    exact σ.commutes (x i : ℚ)
  have hzero := (hgood x hx).2.2
  have hm := MvPolynomial.map_eval σ.toRingEquiv.toRingHom (inputK x) s.poly
  change σ (MvPolynomial.eval (inputK x) s.poly) = _ at hm
  rw [show σ.toRingEquiv.toRingHom ∘ inputK x = inputK x from he, hzero, map_zero] at hm
  exact hm.symm

theorem infinite_integral_branch_defined_over_Q (s : Curve)
    (T : Set (Fin 2 → ℤ)) (hT : T.Infinite)
    (hgood : ∀ x ∈ T, (∀ i, 1 ≤ x i) ∧ inputK x ∈ locus s.poly) :
    ∃ p : MvPolynomial (Fin 2) ℚ, MvPolynomial.map (algebraMap ℚ K) p = s.poly := by
  have h : s.poly ∈ Set.range (MvPolynomial.map (algebraMap ℚ K)) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    obtain ⟨d, _, he⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    rw [he]
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have hh := congrArg (fun p : Poly => p.coeff d) (infinite_integral_branch_galois_fixed s T hT hgood σ)
    rw [MvPolynomial.coeff_map] at hh
    exact hh
  exact h

theorem infinite_shared_block_rational_equation
    (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ P931.UpstreamRadical.SharedBlockSupport k x) :
    ∃ p : MvPolynomial (Fin 2) ℚ, ∃ s : Curve, ∃ T : Set (Fin 2 → ℤ),
      p ≠ 0 ∧ MvPolynomial.map (algebraMap ℚ K) p = s.poly ∧
      T ⊆ S ∧ T.Infinite ∧
      ∀ x ∈ T, MvPolynomial.eval (fun i => (x i : ℚ)) p = 0 := by
  obtain ⟨s, T, hTS, hT, hlocus, _⟩ := geometric_irreducible_branch k hk S hS hgood
  obtain ⟨p, hp⟩ := infinite_integral_branch_defined_over_Q s T hT
    (fun x hx => ⟨(hgood x (hTS hx)).1, hlocus x hx⟩)
  refine ⟨p, s, T, ?_, hp, hTS, hT, ?_⟩
  · intro h
    apply s.valid.irr.ne_zero
    rw [← hp, h, map_zero]
  · intro x hx
    apply (algebraMap ℚ K).injective
    rw [MvPolynomial.map_eval, hp, map_zero]
    exact (hlocus x hx).2

theorem curve_galois_lift (s : Curve) (σ : K ≃ₐ[ℚ] K)
    (hfix : MvPolynomial.map σ.toRingEquiv.toRingHom s.poly = s.poly) :
    ∃ τ : s.Fn ≃+* s.Fn,
      (∀ a : K, τ (algebraMap K s.Fn a) = algebraMap K s.Fn (σ a)) ∧
      (∀ i, τ (s.χ i) = s.χ i) := by
  let f := MvPolynomial.mapEquiv (Fin 2) σ.toRingEquiv
  have hi : s.ideal = s.ideal.map (f : Poly →+* Poly) := by
    unfold Curve.ideal
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {s.poly} = Ideal.span {MvPolynomial.map σ.toRingEquiv.toRingHom s.poly}
    rw [hfix]
  let g : s.CoordRing ≃+* s.CoordRing := Ideal.quotientEquiv s.ideal s.ideal f hi
  let τ : s.Fn ≃+* s.Fn := IsFractionRing.ringEquivOfRingEquiv g
  refine ⟨τ, ?_, ?_⟩
  · intro a
    rw [IsScalarTower.algebraMap_apply K s.CoordRing s.Fn,
      IsScalarTower.algebraMap_apply K s.CoordRing s.Fn,
      show τ = IsFractionRing.ringEquivOfRingEquiv g from rfl,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    congr 1
    change g (Ideal.Quotient.mk s.ideal (MvPolynomial.C a)) =
      Ideal.Quotient.mk s.ideal (MvPolynomial.C (σ a))
    rw [show g = Ideal.quotientEquiv s.ideal s.ideal f hi from rfl,
      Ideal.quotientEquiv_mk]
    congr 1
    change MvPolynomial.map σ.toRingEquiv.toRingHom (MvPolynomial.C a) = _
    rw [MvPolynomial.map_C]
    rfl
  · intro i
    unfold Curve.χ
    rw [show τ = IsFractionRing.ringEquivOfRingEquiv g from rfl,
      IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    congr 1
    rw [show g = Ideal.quotientEquiv s.ideal s.ideal f hi from rfl,
      Ideal.quotientEquiv_mk]
    congr 1
    exact MvPolynomial.map_X _ _

theorem curve_function_quotient (s : Curve) (t : s.Fn) :
    ∃ p q : Poly, MvPolynomial.aeval s.χ q ≠ 0 ∧
      t = MvPolynomial.aeval s.χ p / MvPolynomial.aeval s.χ q := by
  obtain ⟨a, b, hb, ht⟩ := IsFractionRing.div_surjective (A := s.CoordRing) t
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨p, q, ?_, ?_⟩
  · rw [s.aeval_apply]
    exact (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr (nonZeroDivisors.ne_zero hb)
  · rw [s.aeval_apply, s.aeval_apply]
    exact ht.symm

theorem curve_parameter_regular_value (s : Curve) (t : s.Fn) (p q : Poly)
    (hrep : t = MvPolynomial.aeval s.χ p / MvPolynomial.aeval s.χ q)
    (P : Place s.Fn) (x : Fin 2 → K)
    (hP : ∀ i, P.Reg (s.χ i) ∧ P.res (s.χ i) = x i)
    (hq : MvPolynomial.eval x q ≠ 0) :
    P.Reg t ∧ P.res t = MvPolynomial.eval x p / MvPolynomial.eval x q := by
  let : FunctionFieldTheory := functionFieldTheory
  have hr := fun i => (hP i).1
  have heq : P.res ∘ s.χ = x := funext fun i => (hP i).2
  have hresq : P.res (MvPolynomial.aeval s.χ q) = MvPolynomial.eval x q := by
    rw [P.res_mv hr, heq]
  have hqord := (P.res_ne_zero_iff.mp (hresq ▸ hq : P.res (MvPolynomial.aeval s.χ q) ≠ 0)).2
  rw [hrep]
  constructor
  · rw [div_eq_mul_inv]
    exact P.reg_mul (P.reg_mv hr p) (P.reg_inv_iff.mpr hqord.le)
  · rw [P.res_div (P.reg_mv hr p) hqord.le, P.res_mv hr, heq, hresq]

theorem curve_parameter_lift_unique (s : Curve) {O : Place s.Fn} {t : s.Fn}
    (ht : LowGenus.Leading O 1 t) (p q : Poly)
    (hrep : t = MvPolynomial.aeval s.χ p / MvPolynomial.aeval s.χ q)
    (P Q : Place s.Fn) (x : Fin 2 → K)
    (hP : ∀ i, P.Reg (s.χ i) ∧ P.res (s.χ i) = x i)
    (hQ : ∀ i, Q.Reg (s.χ i) ∧ Q.res (s.χ i) = x i)
    (hq : MvPolynomial.eval x q ≠ 0) : P = Q := by
  have hp := curve_parameter_regular_value s t p q hrep P x hP hq
  have hq' := curve_parameter_regular_value s t p q hrep Q x hQ hq
  apply (simple_parameter_value_bijective ht).1
  exact (P.value_eq_some_iff.mpr hp).trans (Q.value_eq_some_iff.mpr hq').symm

theorem infinite_integral_branch_avoids_denominator (s : Curve)
    (T : Set (Fin 2 → ℤ)) (hT : T.Infinite)
    (hgood : ∀ x ∈ T, (∀ i, 1 ≤ x i) ∧ inputK x ∈ locus s.poly)
    (q : Poly) (hq : MvPolynomial.aeval s.χ q ≠ 0) :
    {x ∈ T | MvPolynomial.eval (inputK x) q ≠ 0}.Infinite := by
  classical
  let U := {x ∈ T | MvPolynomial.eval (inputK x) q = 0}
  have hU : U.Finite := by
    by_contra hUi
    exact hq ((s.aeval_ker q).mpr
      (infinite_integral_branch_equation_dvd s U hUi
        (fun x hx => hgood x hx.1) q (fun x hx => hx.2)))
  have he : {x ∈ T | MvPolynomial.eval (inputK x) q ≠ 0} = T \ U := by
    ext x
    simp [U]
  rw [he]
  exact hT.sdiff hU

@[expose] def semilinearPlace (s : Curve) (σ : K ≃ₐ[ℚ] K) (τ : s.Fn ≃+* s.Fn)
    (hτ : ∀ a : K, τ (algebraMap K s.Fn a) = algebraMap K s.Fn (σ a))
    (P : Place s.Fn) : Place s.Fn where
  ord z := P.ord (τ z)
  ord_zero := by simp
  ord_mul hx hy := by rw [map_mul, P.ord_mul (by simpa) (by simpa)]
  min_ord_le h := by
    rw [map_add]
    exact P.min_ord_le (by rwa [← map_add, map_ne_zero_iff _ τ.injective])
  ord_algebraMap a := by rw [hτ]; simp
  exists_ord_one := by
    obtain ⟨z, hz⟩ := P.exists_ord_one
    exact ⟨τ.symm z, by simpa⟩

theorem semilinearPlace_residue (s : Curve) (σ : K ≃ₐ[ℚ] K) (τ : s.Fn ≃+* s.Fn)
    (hτ : ∀ a : K, τ (algebraMap K s.Fn a) = algebraMap K s.Fn (σ a))
    (P : Place s.Fn) (z : s.Fn) (hr : P.Reg (τ z)) :
    (semilinearPlace s σ τ hτ P).res z = σ.symm (P.res (τ z)) := by
  let : FunctionFieldTheory := functionFieldTheory
  let Q := semilinearPlace s σ τ hτ P
  apply Q.res_eq_of_van_sub
  have hv (w : s.Fn) : Q.Van w ↔ P.Van (τ w) := by
    simp only [Place.Van, Q, semilinearPlace, map_eq_zero_iff _ τ.injective]
  rw [hv, map_sub, hτ, AlgEquiv.apply_symm_apply]
  exact P.van_sub_res hr

theorem semilinearPlace_fixes_generic_integral_lift
    (s : Curve) (σ : K ≃ₐ[ℚ] K) (τ : s.Fn ≃+* s.Fn)
    (hτ : ∀ a : K, τ (algebraMap K s.Fn a) = algebraMap K s.Fn (σ a))
    (hcoord : ∀ i, τ (s.χ i) = s.χ i)
    {O : Place s.Fn} {t : s.Fn} (ht : LowGenus.Leading O 1 t)
    (p q : Poly) (hrep : t = MvPolynomial.aeval s.χ p / MvPolynomial.aeval s.χ q)
    (P : Place s.Fn) (x : Fin 2 → ℤ)
    (hP : ∀ i, P.Reg (s.χ i) ∧ P.res (s.χ i) = inputK x i)
    (hq : MvPolynomial.eval (inputK x) q ≠ 0) :
    semilinearPlace s σ τ hτ P = P := by
  apply curve_parameter_lift_unique s ht p q hrep _ P (inputK x) ?_ hP hq
  intro i
  have hr : P.Reg (τ (s.χ i)) := by rw [hcoord]; exact (hP i).1
  refine ⟨hr, ?_⟩
  rw [semilinearPlace_residue s σ τ hτ P (s.χ i) hr, hcoord, (hP i).2]
  exact σ.symm.commutes (x i : ℚ)

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.infinite_integral_branch_equation_dvd
#print axioms P931.UpstreamCurve.polynomial_map_monic_eq
#print axioms P931.UpstreamCurve.infinite_integral_branch_galois_fixed
#print axioms P931.UpstreamCurve.infinite_integral_branch_defined_over_Q
#print axioms P931.UpstreamCurve.infinite_shared_block_rational_equation
#print axioms P931.UpstreamCurve.curve_galois_lift
#print axioms P931.UpstreamCurve.curve_function_quotient
#print axioms P931.UpstreamCurve.curve_parameter_regular_value
#print axioms P931.UpstreamCurve.curve_parameter_lift_unique
#print axioms P931.UpstreamCurve.infinite_integral_branch_avoids_denominator
#print axioms P931.UpstreamCurve.semilinearPlace_residue
#print axioms P931.UpstreamCurve.semilinearPlace_fixes_generic_integral_lift
