module
public import Erdos931.Curves.P931CurveDescent

/-! Normalize the genus-zero parameter at three actual rational places.
This normalization makes its semilinear Galois descent canonical. -/
public section
noncomputable section
namespace P931.UpstreamCurve
open OAI.NumberTheory.Vojta.Unbounded.Four
open scoped IntermediateField Polynomial

theorem normalized_simple_parameter (s : Curve) (hg : genus s.Fn = 0)
    (O P Q : Place s.Fn) (hP : P ≠ O) (hQ : Q ≠ O) (hPQ : P ≠ Q) :
    ∃ t : s.Fn, LowGenus.Leading O 1 t ∧ P.res t = 0 ∧ Q.res t = 1 := by
  let : FunctionFieldTheory := functionFieldTheory
  obtain ⟨t, ht⟩ := LowGenus.exists_line hg O
  have hd : Q.res t - P.res t ≠ 0 := by
    intro h
    exact hPQ (ht.injective_one hP hQ (sub_eq_zero.mp h).symm)
  let c := (Q.res t - P.res t)⁻¹
  let u := algebraMap K s.Fn c * (t - algebraMap K s.Fn (P.res t))
  have hu : LowGenus.Leading O 1 u := (ht.shift (P.res t) (by decide)).cmul (inv_ne_zero hd)
  refine ⟨u, hu, ?_, ?_⟩
  · unfold u
    rw [P.res_mul (P.reg_algebraMap c) (P.reg_sub (ht.reg hP) (P.reg_algebraMap _)),
      P.res_algebraMap, P.res_sub (ht.reg hP) (P.reg_algebraMap _), P.res_algebraMap,
      sub_self, mul_zero]
  · unfold u
    rw [Q.res_mul (Q.reg_algebraMap c) (Q.reg_sub (ht.reg hQ) (Q.reg_algebraMap _)),
      Q.res_algebraMap, Q.res_sub (ht.reg hQ) (Q.reg_algebraMap _), Q.res_algebraMap]
    exact inv_mul_cancel₀ hd

theorem normalized_simple_parameter_unique (s : Curve)
    {O P Q : Place s.Fn} (hP : P ≠ O) (hQ : Q ≠ O) (hPQ : P ≠ Q)
    {t u : s.Fn} (ht : LowGenus.Leading O 1 t) (hu : LowGenus.Leading O 1 u)
    (hp : P.res t = P.res u) (hq : Q.res t = Q.res u) :
    t = u := by
  let : FunctionFieldTheory := functionFieldTheory
  by_contra hne
  have hz : t-u ≠ 0 := sub_ne_zero.mpr hne
  have hb := ht.toBelow.sub hu.toBelow
  have hb1 : poles (t-u) ≤ Finsupp.single O (1 : ℤ) := by
    classical
    apply (poles_le_iff (Finsupp.single_nonneg.mpr (by decide))).mpr
    intro R
    change - divs (t-u) R ≤ Finsupp.single O (1 : ℤ) R
    rw [divs_apply]
    by_cases e : R = O
    · subst R
      rw [Finsupp.single_eq_same]
      have hh := hb.bound
      omega
    · rw [Finsupp.single_eq_of_ne e]
      exact neg_nonpos.mpr (hb.reg e)
  have hd : fdeg (t-u) ≤ 1 := by
    have hh := deg_mono hb1
    rw [deg_poles, deg_single] at hh
    exact_mod_cast hh
  have hposP : 0 < P.ord (t-u) := by
    apply (P.van_iff hz).mp
    apply (P.res_eq_zero_iff (P.reg_sub (ht.reg hP) (hu.reg hP))).mp
    rw [P.res_sub (ht.reg hP) (hu.reg hP), hp, sub_self]
  have hposQ : 0 < Q.ord (t-u) := by
    apply (Q.van_iff hz).mp
    apply (Q.res_eq_zero_iff (Q.reg_sub (ht.reg hQ) (hu.reg hQ))).mp
    rw [Q.res_sub (ht.reg hQ) (hu.reg hQ), hq, sub_self]
  have hpinv : P.ord (t-u)⁻¹ ≤ -(1 : ℤ) := by rw [P.ord_inv]; omega
  have hdinv : fdeg (t-u)⁻¹ ≤ 1 := by rw [fdeg_inv]; exact hd
  have hlead := LowGenus.Leading.of_degree hpinv hdinv (by decide : 0 < 1)
  have hnegQ : Q.ord (t-u)⁻¹ < 0 := by rw [Q.ord_inv]; omega
  exact hPQ (hlead.unique_pole hnegQ).symm

theorem semilinearPlace_injective (s : Curve) (σ : K ≃ₐ[ℚ] K) (τ : s.Fn ≃+* s.Fn)
    (hτ : ∀ a : K, τ (algebraMap K s.Fn a) = algebraMap K s.Fn (σ a)) :
    Function.Injective (semilinearPlace s σ τ hτ) := by
  intro P Q he
  apply Place.ext
  intro z
  obtain ⟨w, rfl⟩ := τ.surjective z
  exact congrArg (fun R : Place s.Fn => R.ord w) he

theorem normalized_parameter_galois_fixed (s : Curve) (σ : K ≃ₐ[ℚ] K)
    (τ : s.Fn ≃+* s.Fn)
    (hτ : ∀ a : K, τ (algebraMap K s.Fn a) = algebraMap K s.Fn (σ a))
    {O P Q : Place s.Fn} (hP : P ≠ O) (hQ : Q ≠ O) (hPQ : P ≠ Q)
    (ho : semilinearPlace s σ τ hτ O = O)
    (hp : semilinearPlace s σ τ hτ P = P)
    (hq : semilinearPlace s σ τ hτ Q = Q)
    {t : s.Fn} (ht : LowGenus.Leading O 1 t) (hzero : P.res t = 0) (hone : Q.res t = 1) :
    τ t = t := by
  let : FunctionFieldTheory := functionFieldTheory
  have hi := semilinearPlace_injective s σ τ hτ
  have hlead : LowGenus.Leading O 1 (τ t) := by
    apply LowGenus.Leading.mk'
    · exact map_ne_zero_iff _ τ.injective |>.mpr ht.ne
    · change (semilinearPlace s σ τ hτ O).ord t = _
      rw [ho]
      exact ht.ord
    · intro R hR
      change (semilinearPlace s σ τ hτ R).Reg t
      apply ht.reg
      intro he
      apply hR
      apply hi
      exact he.trans ho.symm
  have hr0 := semilinearPlace_residue s σ τ hτ P t (hlead.reg hP)
  rw [hp, hzero] at hr0
  have hr1 := semilinearPlace_residue s σ τ hτ Q t (hlead.reg hQ)
  rw [hq, hone] at hr1
  have h0 : P.res (τ t) = 0 := by
    have hh := congrArg σ hr0
    simpa using hh.symm
  have h1 : Q.res (τ t) = 1 := by
    have hh := congrArg σ hr1
    simpa using hh.symm
  exact normalized_simple_parameter_unique s hP hQ hPQ hlead ht (h0.trans hzero.symm) (h1.trans hone.symm)

theorem infinite_integral_branch_fixed_parameter (s : Curve) (hg : genus s.Fn = 0)
    (T : Set (Fin 2 → ℤ)) (hT : T.Infinite)
    (hgood : ∀ x ∈ T, (∀ i, 1 ≤ x i) ∧ inputK x ∈ locus s.poly) :
    ∃ O : Place s.Fn, ∃ t : s.Fn, LowGenus.Leading O 1 t ∧
      ∀ (σ : K ≃ₐ[ℚ] K) (τ : s.Fn ≃+* s.Fn),
        (∀ a : K, τ (algebraMap K s.Fn a) = algebraMap K s.Fn (σ a)) →
        (∀ i, τ (s.χ i) = s.χ i) → τ t = t := by
  classical
  let : FunctionFieldTheory := functionFieldTheory
  obtain ⟨O₀⟩ := nonempty_place s.Fn
  obtain ⟨t₀, ht₀⟩ := LowGenus.exists_line hg O₀
  obtain ⟨p, q, hq, hrep⟩ := curve_function_quotient s t₀
  let U := {x ∈ T | MvPolynomial.eval (inputK x) q ≠ 0}
  have hU : U.Infinite := infinite_integral_branch_avoids_denominator s T hT hgood q hq
  let A := {P : Place s.Fn | ∃ x ∈ U, ∀ i, P.Reg (s.χ i) ∧ P.res (s.χ i) = inputK x i}
  have hA : A.Infinite := actual_infinite_lift s U hU (fun x hx => hgood x hx.1)
  obtain ⟨O, hO⟩ := hA.nonempty
  obtain ⟨P, hP, hPO⟩ := hA.exists_notMem_finset {O}
  obtain ⟨Q, hQ, hQOP⟩ := hA.exists_notMem_finset {O, P}
  have hPO' : P ≠ O := by simpa using hPO
  have hQO' : Q ≠ O := by
    intro e; exact hQOP (by simp [e])
  have hPQ' : P ≠ Q := by
    intro e; exact hQOP (by simp [← e])
  obtain ⟨t, ht, hzero, hone⟩ := normalized_simple_parameter s hg O P Q hPO' hQO' hPQ'
  refine ⟨O, t, ht, ?_⟩
  intro σ τ hτ hcoord
  have hfixed (R : Place s.Fn) (hR : R ∈ A) : semilinearPlace s σ τ hτ R = R := by
    obtain ⟨x, hx, hr⟩ := hR
    exact semilinearPlace_fixes_generic_integral_lift s σ τ hτ hcoord ht₀ p q hrep R x hr hx.2
  exact normalized_parameter_galois_fixed s σ τ hτ hPO' hQO' hPQ'
    (hfixed O hO) (hfixed P hP) (hfixed Q hQ) ht hzero hone

theorem parameter_equiv_of_leading (s : Curve) {O : Place s.Fn} {t : s.Fn}
    (ht : LowGenus.Leading O 1 t) :
    ∃ e : RatFunc K ≃ₐ[K] s.Fn, e RatFunc.X = t := by
  let : FunctionFieldTheory := functionFieldTheory
  have hc := ht.nonconstant (by decide)
  have htop := (fdeg_eq_one_iff hc).mp ht.degree
  let e := (RatFunc.algEquivOfTranscendental t hc.transcendental).trans
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
  exact ⟨e, by simp [e, RatFunc.algEquivOfTranscendental_X]⟩

theorem transported_fixed_coefficient_quotient (s : Curve) (σ : K ≃ₐ[ℚ] K)
    (τ : s.Fn ≃+* s.Fn)
    (hτ : ∀ a : K, τ (algebraMap K s.Fn a) = algebraMap K s.Fn (σ a))
    (e : RatFunc K ≃ₐ[K] s.Fn) (ht : τ (e RatFunc.X) = e RatFunc.X)
    (f : RatFunc K) (hf : τ (e f) = e f) :
    f = Polynomial.aeval RatFunc.X (f.num.map σ.toRingEquiv.toRingHom) /
      Polynomial.aeval RatFunc.X (f.denom.map σ.toRingEquiv.toRingHom) := by
  have hcomp : (algebraMap K s.Fn).comp σ.toRingEquiv.toRingHom =
      τ.toRingHom.comp (algebraMap K s.Fn) := by
    ext a
    exact (hτ a).symm
  have hpoly (p : K[X]) : τ (e (Polynomial.aeval RatFunc.X p)) =
      e (Polynomial.aeval RatFunc.X (p.map σ.toRingEquiv.toRingHom)) := by
    change τ.toRingHom (e.toAlgHom (Polynomial.aeval RatFunc.X p)) = e.toAlgHom _
    rw [← Polynomial.aeval_algHom_apply e.toAlgHom, Polynomial.map_aeval_eq_aeval_map hcomp]
    change Polynomial.aeval (τ (e RatFunc.X)) _ = e.toAlgHom _
    rw [ht]
    exact Polynomial.aeval_algHom_apply e.toAlgHom _ _
  apply e.injective
  calc
    e f = τ (e f) := hf.symm
    _ = e (Polynomial.aeval RatFunc.X (f.num.map σ.toRingEquiv.toRingHom) /
          Polynomial.aeval RatFunc.X (f.denom.map σ.toRingEquiv.toRingHom)) := by
      conv_lhs => rw [ratFunc_quotient_aeval f]
      simp only [map_div₀, hpoly]

theorem ratFunc_coefficients_fixed_of_quotient (σ : K ≃ₐ[ℚ] K) (f : RatFunc K)
    (h : f = Polynomial.aeval RatFunc.X (f.num.map σ.toRingEquiv.toRingHom) /
      Polynomial.aeval RatFunc.X (f.denom.map σ.toRingEquiv.toRingHom)) :
    f.num.map σ.toRingEquiv.toRingHom = f.num ∧
      f.denom.map σ.toRingEquiv.toRingHom = f.denom := by
  rw [RatFunc.aeval_X_left_eq_algebraMap, RatFunc.aeval_X_left_eq_algebraMap] at h
  have hdvd : f.denom ∣ f.denom.map σ.toRingEquiv.toRingHom := by
    conv_lhs => rw [h]
    exact RatFunc.denom_div_dvd _ _
  have hdeq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (RatFunc.monic_denom f) ((RatFunc.monic_denom f).map _) hdvd
    (by rw [Polynomial.natDegree_map])
  have hn := (RatFunc.num_mul_eq_mul_denom_iff
    (Polynomial.map_ne_zero (RatFunc.denom_ne_zero f) : f.denom.map σ.toRingEquiv.toRingHom ≠ 0)).mpr h
  rw [hdeq] at hn
  exact ⟨(mul_right_cancel₀ (RatFunc.denom_ne_zero f) hn).symm, hdeq⟩

theorem rational_polynomial_of_fixed (p : K[X])
    (hfix : ∀ σ : K ≃ₐ[ℚ] K, p.map σ.toRingEquiv.toRingHom = p) :
    ∃ q : ℚ[X], q.map (algebraMap ℚ K) = p := by
  have h : p ∈ (Polynomial.mapRingHom (algebraMap ℚ K)).range := by
    apply (Polynomial.mem_map_range _).mpr
    intro i
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have hh := congrArg (fun q : K[X] => q.coeff i) (hfix σ)
    rw [Polynomial.coeff_map] at hh
    exact hh
  exact h

theorem infinite_integral_branch_ratfunc_defined_over_Q (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (s : Curve) (T : Set (Fin 2 → ℤ)) (hT : T.Infinite)
    (hgood : ∀ x ∈ T, (∀ i, 1 ≤ x i) ∧ P931.UpstreamRadical.SharedBlockSupport k x)
    (hlocus : ∀ x ∈ T, inputK x ∈ locus s.poly) :
    ∃ e : RatFunc K ≃ₐ[K] s.Fn,
      (∃ O : Place s.Fn, LowGenus.Leading O 1 (e RatFunc.X)) ∧
      (∀ (σ : K ≃ₐ[ℚ] K) (τ : s.Fn ≃+* s.Fn),
        (∀ a : K, τ (algebraMap K s.Fn a) = algebraMap K s.Fn (σ a)) →
        (∀ i, τ (s.χ i) = s.χ i) → τ (e RatFunc.X) = e RatFunc.X) ∧
      ∀ i, ∃ p q : ℚ[X],
        p.map (algebraMap ℚ K) = (e.symm (s.χ i)).num ∧
        q.map (algebraMap ℚ K) = (e.symm (s.χ i)).denom := by
  obtain ⟨hg, _⟩ := infinite_integral_branch_low_genus k hk s T hT hgood hlocus
  have hgeom (x : Fin 2 → ℤ) (hx : x ∈ T) :
      (∀ i, 1 ≤ x i) ∧ inputK x ∈ locus s.poly := ⟨(hgood x hx).1, hlocus x hx⟩
  obtain ⟨O, t, ht, hfixed⟩ := infinite_integral_branch_fixed_parameter s hg T hT hgeom
  obtain ⟨e, hX⟩ := parameter_equiv_of_leading s ht
  refine ⟨e, ⟨O, ?_⟩, ?_, ?_⟩
  · rw [hX]; exact ht
  · intro σ τ hτ hcoord
    rw [hX]; exact hfixed σ τ hτ hcoord
  · intro i
    let f := e.symm (s.χ i)
    have hcoeff (σ : K ≃ₐ[ℚ] K) :
        f.num.map σ.toRingEquiv.toRingHom = f.num ∧
          f.denom.map σ.toRingEquiv.toRingHom = f.denom := by
      obtain ⟨τ, hτ, hcoord⟩ := curve_galois_lift s σ
        (infinite_integral_branch_galois_fixed s T hT hgeom σ)
      have htfix : τ (e RatFunc.X) = e RatFunc.X := by rw [hX]; exact hfixed σ τ hτ hcoord
      have hffix : τ (e f) = e f := by simp only [f, AlgEquiv.apply_symm_apply]; exact hcoord i
      exact ratFunc_coefficients_fixed_of_quotient σ f
        (transported_fixed_coefficient_quotient s σ τ hτ e htfix f hffix)
    obtain ⟨p, hp⟩ := rational_polynomial_of_fixed f.num fun σ => (hcoeff σ).1
    obtain ⟨q, hq⟩ := rational_polynomial_of_fixed f.denom fun σ => (hcoeff σ).2
    exact ⟨p, q, hp, hq⟩

theorem curve_integral_parameter_rational (s : Curve)
    (T : Set (Fin 2 → ℤ)) (hT : T.Infinite)
    (hgood : ∀ x ∈ T, (∀ i, 1 ≤ x i) ∧ inputK x ∈ locus s.poly)
    {O : Place s.Fn} {t : s.Fn} (ht : LowGenus.Leading O 1 t)
    (hfixed : ∀ (σ : K ≃ₐ[ℚ] K) (τ : s.Fn ≃+* s.Fn),
      (∀ a : K, τ (algebraMap K s.Fn a) = algebraMap K s.Fn (σ a)) →
      (∀ i, τ (s.χ i) = s.χ i) → τ t = t)
    (p q : Poly) (hrep : t = MvPolynomial.aeval s.χ p / MvPolynomial.aeval s.χ q)
    (P : Place s.Fn) (x : Fin 2 → ℤ)
    (hP : ∀ i, P.Reg (s.χ i) ∧ P.res (s.χ i) = inputK x i)
    (hq : MvPolynomial.eval (inputK x) q ≠ 0) :
    P.Reg t ∧ ∃ a : ℚ, algebraMap ℚ K a = P.res t := by
  have hreg := (curve_parameter_regular_value s t p q hrep P _ hP hq).1
  refine ⟨hreg, ?_⟩
  have h : P.res t ∈ Set.range (algebraMap ℚ K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    obtain ⟨τ, hτ, hcoord⟩ := curve_galois_lift s σ
      (infinite_integral_branch_galois_fixed s T hT hgood σ)
    have hfix := hfixed σ τ hτ hcoord
    have hplace := semilinearPlace_fixes_generic_integral_lift s σ τ hτ hcoord ht p q hrep P x hP hq
    have hh := semilinearPlace_residue s σ τ hτ P t (by rw [hfix]; exact hreg)
    rw [hplace, hfix] at hh
    have he := congrArg σ hh
    simpa using he
  exact h

theorem infinite_shared_block_rational_parameter_over_Q
    (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ P931.UpstreamRadical.SharedBlockSupport k x) :
    ∃ f : Fin 2 → RatFunc K, ∃ T : Set (Fin 2 → ℤ), ∃ param : T → ℚ,
      T ⊆ S ∧ T.Infinite ∧ Function.Injective param ∧
      (∀ i, Nonconstant (f i)) ∧
      IntermediateField.adjoin K (Set.range f) = ⊤ ∧
      {a : Option K | rationalPoleAt (f 0) a ∨ rationalPoleAt (f 1) a}.ncard ≤ 2 ∧
      (∀ i, ∃ p q : ℚ[X], p.map (algebraMap ℚ K) = (f i).num ∧
        q.map (algebraMap ℚ K) = (f i).denom) ∧
      ∀ (x : T) i, rationalValueAt (f i) (some (algebraMap ℚ K (param x))) (inputK x.val i) := by
  classical
  let : FunctionFieldTheory := functionFieldTheory
  obtain ⟨s, V, hVS, hV, hlocus, hproj⟩ := geometric_irreducible_branch k hk S hS hgood
  have hgeom (x : Fin 2 → ℤ) (hx : x ∈ V) :
      (∀ i, 1 ≤ x i) ∧ inputK x ∈ locus s.poly := ⟨(hgood x (hVS hx)).1, hlocus x hx⟩
  obtain ⟨e, ⟨O, ht⟩, hfixed, hcoeff⟩ :=
    infinite_integral_branch_ratfunc_defined_over_Q k hk s V hV
      (fun x hx => hgood x (hVS hx)) hlocus
  let f : Fin 2 → RatFunc K := fun i => e.symm (s.χ i)
  have hnc (i : Fin 2) : Nonconstant (s.χ i) := actual_chi_nonconstant s V hgeom hproj i
  obtain ⟨_, hpol⟩ := infinite_integral_branch_low_genus k hk s V hV
    (fun x hx => hgood x (hVS hx)) hlocus
  obtain ⟨p, q, hq, hrep⟩ := curve_function_quotient s (e RatFunc.X)
  let T := {x ∈ V | MvPolynomial.eval (inputK x) q ≠ 0}
  have hT : T.Infinite := infinite_integral_branch_avoids_denominator s V hV hgeom q hq
  have hparam (x : T) : ∃ a : ℚ,
      ∀ i, rationalValueAt (f i) (some (algebraMap ℚ K a)) (inputK x.val i) := by
    obtain ⟨P, hP⟩ := actual_lift_input s x.val (hgeom x x.property.1).1 (hlocus x x.property.1)
    obtain ⟨hReg, a, ha⟩ := curve_integral_parameter_rational s V hV hgeom ht hfixed p q hrep P x hP x.property.2
    let R := placeEquiv e P
    have hR : R.value RatFunc.X = some (algebraMap ℚ K a) := by
      apply R.value_eq_some_iff.mpr
      refine ⟨?_, ?_⟩
      · simpa only [R, placeEquiv_reg] using hReg
      · simpa only [R, placeEquiv_res] using ha.symm
    refine ⟨a, ?_⟩
    intro i
    rw [← hR]
    apply (rationalValueAt_iff_place_value R (f i) _).mpr
    apply R.value_eq_some_iff.mpr
    simpa only [R, f, placeEquiv_reg, placeEquiv_res, AlgEquiv.apply_symm_apply] using hP i
  choose param hval using hparam
  refine ⟨f, T, param, fun x hx => hVS hx.1, hT, ?_, fun i => (hnc i).map e.symm.toAlgHom,
    transported_coordinates_generate s e.symm, ?_, hcoeff, hval⟩
  · intro x y he
    apply Subtype.ext
    apply inputK_injective
    funext i
    apply rationalValueAt_functional (f i) (some (algebraMap ℚ K (param x))) (hval x i)
    rw [he]
    exact hval y i
  · rw [rationalPoleUnion_ncard]
    change (poleUnion (e.symm (s.χ 0)) (e.symm (s.χ 1))).card ≤ 2
    rw [poleUnion_card_equiv]
    exact hpol

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.normalized_simple_parameter
#print axioms P931.UpstreamCurve.normalized_simple_parameter_unique
#print axioms P931.UpstreamCurve.semilinearPlace_injective
#print axioms P931.UpstreamCurve.normalized_parameter_galois_fixed
#print axioms P931.UpstreamCurve.infinite_integral_branch_fixed_parameter
#print axioms P931.UpstreamCurve.parameter_equiv_of_leading
#print axioms P931.UpstreamCurve.transported_fixed_coefficient_quotient
#print axioms P931.UpstreamCurve.ratFunc_coefficients_fixed_of_quotient
#print axioms P931.UpstreamCurve.rational_polynomial_of_fixed
#print axioms P931.UpstreamCurve.infinite_integral_branch_ratfunc_defined_over_Q
#print axioms P931.UpstreamCurve.curve_integral_parameter_rational
#print axioms P931.UpstreamCurve.infinite_shared_block_rational_parameter_over_Q
