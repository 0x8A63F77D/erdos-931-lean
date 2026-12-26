module
public import Erdos931.Geometry.Projective.P931RationalParameter

/-! Identify the actual places of the upstream rational function field
with ordinary polynomial evaluation and root multiplicities. -/
public section
noncomputable section
namespace P931.UpstreamCurve
open OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial

local notation "Xr" => (RatFunc.X : RatFunc K)

theorem ratFunc_quotient_aeval (f : RatFunc K) :
    f = aeval Xr f.num / aeval Xr f.denom := by
  rw [RatFunc.aeval_X_left_eq_algebraMap, RatFunc.aeval_X_left_eq_algebraMap,
    RatFunc.num_div_denom]

theorem ratFunc_regular_finite_iff (P : Place (RatFunc K)) (a : K)
    (h : P.value Xr = some a) (f : RatFunc K) :
    P.Reg f ↔ f.denom.eval a ≠ 0 := by
  let : FunctionFieldTheory := functionFieldTheory
  have hx := P.value_eq_some_iff.mp h
  have hn := P.reg_aeval hx.1 f.num
  have hd := P.reg_aeval hx.1 f.denom
  have hnr : P.res (aeval Xr f.num) = f.num.eval a := by rw [P.res_aeval hx.1, hx.2]
  have hdr : P.res (aeval Xr f.denom) = f.denom.eval a := by rw [P.res_aeval hx.1, hx.2]
  constructor
  · intro hf he
    have hne : f.num.eval a ≠ 0 := by
      intro hzero
      obtain ⟨u,v,hbez⟩ := f.isCoprime_num_denom
      have hh := congrArg (Polynomial.eval a) hbez
      simp [hzero,he] at hh
    have hn0 := P.res_ne_zero_iff.mp (hnr ▸ hne : P.res (aeval Xr f.num) ≠ 0)
    have hd0 : aeval Xr f.denom ≠ 0 := by
      rw [RatFunc.aeval_X_left_eq_algebraMap]
      exact RatFunc.algebraMap_ne_zero f.denom_ne_zero
    have hvan := (P.res_eq_zero_iff hd).mp (hdr.trans he)
    have hpos := (P.van_iff hd0).mp hvan
    rw [ratFunc_quotient_aeval f, P.reg_div_iff hn0.1 hd0, hn0.2] at hf
    exact (not_lt_of_ge hf) hpos
  · intro he
    have hd0 := P.res_ne_zero_iff.mp (hdr ▸ he : P.res (aeval Xr f.denom) ≠ 0)
    rw [ratFunc_quotient_aeval f, div_eq_mul_inv]
    exact P.reg_mul hn (P.reg_inv_iff.mpr hd0.2.le)

theorem ratFunc_residue_finite (P : Place (RatFunc K)) (a : K)
    (h : P.value Xr = some a) (f : RatFunc K) (hf : P.Reg f) :
    P.res f = f.num.eval a / f.denom.eval a := by
  let : FunctionFieldTheory := functionFieldTheory
  have hx := P.value_eq_some_iff.mp h
  have hne := (ratFunc_regular_finite_iff P a h f).mp hf
  have hdr : P.res (aeval Xr f.denom) = f.denom.eval a := by rw [P.res_aeval hx.1, hx.2]
  have hd0 := P.res_ne_zero_iff.mp (hdr ▸ hne : P.res (aeval Xr f.denom) ≠ 0)
  conv_lhs => rw [ratFunc_quotient_aeval f]
  rw [P.res_div (P.reg_aeval hx.1 f.num) hd0.2.le,
    P.res_aeval hx.1, hx.2, hdr]

theorem ratFunc_X_infty_ord (P : Place (RatFunc K)) (hp : P.value Xr = none) :
    P.ord Xr = -1 := by
  obtain ⟨O, hO⟩ := ratFunc_X_simple_parameter
  have e := hO.unique_pole (P.value_eq_none_iff.mp hp)
  subst P
  exact hO.ord

theorem ratFunc_ord_infty (P : Place (RatFunc K)) (hp : P.value Xr = none)
    (f : RatFunc K) (hf : f ≠ 0) :
    P.ord f = (f.denom.natDegree : ℤ) - (f.num.natDegree : ℤ) := by
  have hx := P.value_eq_none_iff.mp hp
  have hn : aeval Xr f.num ≠ 0 := by
    rw [RatFunc.aeval_X_left_eq_algebraMap]
    exact RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero hf)
  have hd : aeval Xr f.denom ≠ 0 := by
    rw [RatFunc.aeval_X_left_eq_algebraMap]
    exact RatFunc.algebraMap_ne_zero f.denom_ne_zero
  conv_lhs => rw [ratFunc_quotient_aeval f]
  rw [P.ord_div hn hd, P.ord_aeval_of_neg hx,
    P.ord_aeval_of_neg hx, ratFunc_X_infty_ord P hp]
  ring

theorem ratFunc_X_sub_ord_finite (P : Place (RatFunc K)) (a : K)
    (h : P.value Xr = some a) :
    P.ord (Xr - algebraMap K (RatFunc K) a) = 1 := by
  let : FunctionFieldTheory := functionFieldTheory
  obtain ⟨O, ht⟩ := ratFunc_X_simple_parameter
  have hp := P.value_eq_some_iff.mp h
  have ho : O.ord Xr < 0 := by rw [ht.ord]; decide
  have hPO : P ≠ O := fun e => ho.not_ge (e ▸ hp.1)
  have hpos := ht.pos_of_res (by decide) hPO hp.2
  have hge : (1 : ℤ) ≤ P.ord (Xr - algebraMap K (RatFunc K) a) := by omega
  have hinv := ((ht.shift a (by decide)).exhaust (by decide) hge).ord
  rw [P.ord_inv] at hinv
  omega

theorem ratFunc_polynomial_ord_finite (P : Place (RatFunc K)) (a : K)
    (h : P.value Xr = some a) (p : K[X]) (hp : p ≠ 0) :
    P.ord (aeval Xr p) = p.rootMultiplicity a := by
  let : FunctionFieldTheory := functionFieldTheory
  obtain ⟨q, heq, hndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  have hq : q.eval a ≠ 0 := by
    intro hz
    exact hndvd (dvd_iff_isRoot.mpr hz)
  have hr := P.value_eq_some_iff.mp h
  have hqr : P.res (aeval Xr q) = q.eval a := by rw [P.res_aeval hr.1, hr.2]
  have hqo := P.res_ne_zero_iff.mp (hqr ▸ hq : P.res (aeval Xr q) ≠ 0)
  have hXne : Xr - algebraMap K (RatFunc K) a ≠ 0 :=
    P.ne_zero_of_ord_ne (by rw [ratFunc_X_sub_ord_finite P a h]; decide)
  have hrep : aeval Xr p =
      (Xr - algebraMap K (RatFunc K) a) ^ p.rootMultiplicity a * aeval Xr q := by
    conv_lhs => rw [heq]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
  rw [hrep, P.ord_mul (pow_ne_zero _ hXne) hqo.1, P.ord_pow,
    ratFunc_X_sub_ord_finite P a h, hqo.2, mul_one, add_zero]

theorem ratFunc_ord_finite (P : Place (RatFunc K)) (a : K)
    (h : P.value Xr = some a) (f : RatFunc K) (hf : f ≠ 0) :
    P.ord f = (f.num.rootMultiplicity a : ℤ) - (f.denom.rootMultiplicity a : ℤ) := by
  have hn : aeval Xr f.num ≠ 0 := by
    rw [RatFunc.aeval_X_left_eq_algebraMap]
    exact RatFunc.algebraMap_ne_zero (RatFunc.num_ne_zero hf)
  have hd : aeval Xr f.denom ≠ 0 := by
    rw [RatFunc.aeval_X_left_eq_algebraMap]
    exact RatFunc.algebraMap_ne_zero f.denom_ne_zero
  conv_lhs => rw [ratFunc_quotient_aeval f]
  rw [P.ord_div hn hd, ratFunc_polynomial_ord_finite P a h f.num (RatFunc.num_ne_zero hf),
    ratFunc_polynomial_ord_finite P a h f.denom f.denom_ne_zero]

theorem ratFunc_finite_value_iff (P : Place (RatFunc K)) (a c : K)
    (h : P.value Xr = some a) (f : RatFunc K) :
    P.value f = some c ↔
      f.denom.eval a ≠ 0 ∧ f.num.eval a = c * f.denom.eval a := by
  rw [P.value_eq_some_iff]
  constructor
  · rintro ⟨hf, he⟩
    have hd := (ratFunc_regular_finite_iff P a h f).mp hf
    rw [ratFunc_residue_finite P a h f hf] at he
    exact ⟨hd, (div_eq_iff hd).mp he⟩
  · rintro ⟨hd, he⟩
    have hf := (ratFunc_regular_finite_iff P a h f).mpr hd
    exact ⟨hf, (ratFunc_residue_finite P a h f hf).trans ((div_eq_iff hd).mpr he)⟩

theorem ratFunc_aeval_sub_const (f : RatFunc K) (c : K) :
    f - algebraMap K (RatFunc K) c =
      aeval Xr (f.num - C c * f.denom) / aeval Xr f.denom := by
  have hd : aeval Xr f.denom ≠ 0 := by
    rw [RatFunc.aeval_X_left_eq_algebraMap]
    exact RatFunc.algebraMap_ne_zero f.denom_ne_zero
  conv_lhs => rw [ratFunc_quotient_aeval f]
  rw [map_sub, map_mul, aeval_C]
  field_simp

theorem ratFunc_finite_mark_order (P : Place (RatFunc K)) (a c : K)
    (h : P.value Xr = some a) (f : RatFunc K) (hf : Nonconstant f)
    (hr : P.Reg f) :
    P.ord (f - algebraMap K (RatFunc K) c) =
      (f.num - C c * f.denom).rootMultiplicity a := by
  let : FunctionFieldTheory := functionFieldTheory
  have hd : aeval Xr f.denom ≠ 0 := by
    rw [RatFunc.aeval_X_left_eq_algebraMap]
    exact RatFunc.algebraMap_ne_zero f.denom_ne_zero
  have hne : f.num - C c * f.denom ≠ 0 := by
    intro hz
    apply hf.ne c
    apply sub_eq_zero.mp
    rw [ratFunc_aeval_sub_const f c, hz, map_zero, zero_div]
  have hn : aeval Xr (f.num - C c * f.denom) ≠ 0 := by
    rw [RatFunc.aeval_X_left_eq_algebraMap]
    exact RatFunc.algebraMap_ne_zero hne
  have hX := P.value_eq_some_iff.mp h
  have hdres : P.res (aeval Xr f.denom) ≠ 0 := by
    rw [P.res_aeval hX.1, hX.2]
    exact (ratFunc_regular_finite_iff P a h f).mp hr
  have hdo := (P.res_ne_zero_iff.mp hdres).2
  rw [ratFunc_aeval_sub_const f c, P.ord_div hn hd, hdo, sub_zero,
    ratFunc_polynomial_ord_finite P a h _ hne]

theorem ratFunc_regular_infty_iff (P : Place (RatFunc K))
    (hp : P.value Xr = none) (f : RatFunc K) :
    P.Reg f ↔ f.num.natDegree ≤ f.denom.natDegree := by
  by_cases hf : f = 0
  · subst f
    simp
  · change 0 ≤ P.ord f ↔ _
    rw [ratFunc_ord_infty P hp f hf, sub_nonneg]
    exact Int.ofNat_le

theorem ratFunc_infty_value_iff (P : Place (RatFunc K))
    (hp : P.value Xr = none) (f : RatFunc K) (c : K) :
    P.value f = some c ↔
      f = algebraMap K (RatFunc K) c ∨
      (f - algebraMap K (RatFunc K) c).num.natDegree <
        (f - algebraMap K (RatFunc K) c).denom.natDegree := by
  let : FunctionFieldTheory := functionFieldTheory
  rw [P.value_eq_iff_van]
  by_cases hf : f - algebraMap K (RatFunc K) c = 0
  · rw [sub_eq_zero.mp hf]
    simp [Place.Van]
  · rw [P.van_iff hf, ratFunc_ord_infty P hp _ hf, sub_pos, or_iff_right (sub_ne_zero.mp hf)]
    exact Int.ofNat_lt

@[expose] def rationalPoleAt (f : RatFunc K) : Option K → Prop
  | none => f.denom.natDegree < f.num.natDegree
  | some a => f.denom.eval a = 0

theorem rationalPoleAt_iff_ord_neg (P : Place (RatFunc K)) (f : RatFunc K) :
    rationalPoleAt f (P.value Xr) ↔ P.ord f < 0 := by
  cases h : P.value Xr with
  | none =>
    have hh := ratFunc_regular_infty_iff P h f
    simpa only [h, rationalPoleAt, not_le] using not_congr hh.symm
  | some a =>
    have hh := ratFunc_regular_finite_iff P a h f
    simpa only [h, rationalPoleAt, not_ne_iff, not_le] using not_congr hh.symm

theorem rationalPoleUnion_ncard (f g : RatFunc K) :
    {a : Option K | rationalPoleAt f a ∨ rationalPoleAt g a}.ncard =
      (poleUnion f g).card := by
  classical
  let : FunctionFieldTheory := functionFieldTheory
  have hbij := ratFunc_projective_place_bijective
  have hmem (P : Place (RatFunc K)) :
      P ∈ poleUnion f g ↔ rationalPoleAt f (P.value Xr) ∨ rationalPoleAt g (P.value Xr) := by
    simp only [poleUnion, Finset.mem_union, Finsupp.mem_support_iff,
      ne_eq, poles_apply_eq_zero, not_le, rationalPoleAt_iff_ord_neg]
  have he :
      {a : Option K | rationalPoleAt f a ∨ rationalPoleAt g a} =
        (fun P : Place (RatFunc K) => P.value Xr) '' (poleUnion f g : Set (Place (RatFunc K))) := by
    ext a
    obtain ⟨P, rfl⟩ := hbij.2 a
    change (rationalPoleAt f (P.value Xr) ∨ rationalPoleAt g (P.value Xr)) ↔ _
    rw [← hmem]
    constructor
    · intro hP
      exact ⟨P, hP, rfl⟩
    · rintro ⟨Q, hQ, he⟩
      exact hbij.1 he ▸ hQ
  rw [he, Set.ncard_image_of_injective _ hbij.1]
  exact Set.ncard_coe_finset _

@[expose] def rationalValueAt (f : RatFunc K) : Option K → K → Prop
  | none, c => f = algebraMap K (RatFunc K) c ∨
      (f - algebraMap K (RatFunc K) c).num.natDegree <
        (f - algebraMap K (RatFunc K) c).denom.natDegree
  | some a, c => f.denom.eval a ≠ 0 ∧ f.num.eval a = c * f.denom.eval a

theorem rationalValueAt_iff_place_value (P : Place (RatFunc K)) (f : RatFunc K) (c : K) :
    rationalValueAt f (P.value Xr) c ↔ P.value f = some c := by
  cases h : P.value Xr with
  | none => exact (ratFunc_infty_value_iff P h f c).symm
  | some a => exact (ratFunc_finite_value_iff P a c h f).symm

theorem rationalValueAt_functional (f : RatFunc K) (a : Option K) {c d : K}
    (hc : rationalValueAt f a c) (hd : rationalValueAt f a d) : c = d := by
  obtain ⟨P, rfl⟩ := ratFunc_projective_place_bijective.2 a
  exact Option.some.inj (((rationalValueAt_iff_place_value P f c).mp hc).symm.trans
    ((rationalValueAt_iff_place_value P f d).mp hd))

theorem infinite_shared_block_projective_branch
    (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ P931.UpstreamRadical.SharedBlockSupport k x) :
    ∃ f : Fin 2 → RatFunc K, ∃ T : Set (Fin 2 → ℤ), ∃ param : T → Option K,
      T ⊆ S ∧ T.Infinite ∧ Function.Injective param ∧
      (∀ i, Nonconstant (f i)) ∧
      IntermediateField.adjoin K (Set.range f) = ⊤ ∧
      {a : Option K | rationalPoleAt (f 0) a ∨ rationalPoleAt (f 1) a}.ncard ≤ 2 ∧
      ∀ (x : T) i, rationalValueAt (f i) (param x) (inputK x.val i) := by
  classical
  obtain ⟨f, T, hTS, hT, hn, hgen, hpoles, _, hLift⟩ :=
    infinite_shared_block_rational_branch k hk S hS hgood
  have hparam (x : T) : ∃ a : Option K, ∀ i, rationalValueAt (f i) a (inputK x.val i) := by
    obtain ⟨P, hP⟩ := hLift x x.property
    refine ⟨P.value Xr, fun i => (rationalValueAt_iff_place_value P (f i) _).mpr ?_⟩
    exact P.value_eq_some_iff.mpr (hP i)
  choose param hval using hparam
  refine ⟨f, T, param, hTS, hT, ?_, hn, hgen, ?_, hval⟩
  · intro x y he
    apply Subtype.ext
    apply inputK_injective
    funext i
    apply rationalValueAt_functional (f i) (param x) (hval x i)
    rw [he]
    exact hval y i
  · rw [rationalPoleUnion_ncard]
    exact hpoles

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.ratFunc_quotient_aeval
#print axioms P931.UpstreamCurve.ratFunc_regular_finite_iff
#print axioms P931.UpstreamCurve.ratFunc_residue_finite
#print axioms P931.UpstreamCurve.ratFunc_X_infty_ord
#print axioms P931.UpstreamCurve.ratFunc_ord_infty
#print axioms P931.UpstreamCurve.ratFunc_X_sub_ord_finite
#print axioms P931.UpstreamCurve.ratFunc_polynomial_ord_finite
#print axioms P931.UpstreamCurve.ratFunc_ord_finite
#print axioms P931.UpstreamCurve.ratFunc_finite_value_iff
#print axioms P931.UpstreamCurve.ratFunc_aeval_sub_const
#print axioms P931.UpstreamCurve.ratFunc_finite_mark_order
#print axioms P931.UpstreamCurve.ratFunc_regular_infty_iff
#print axioms P931.UpstreamCurve.ratFunc_infty_value_iff
#print axioms P931.UpstreamCurve.rationalPoleAt_iff_ord_neg
#print axioms P931.UpstreamCurve.rationalPoleUnion_ncard
#print axioms P931.UpstreamCurve.rationalValueAt_iff_place_value
#print axioms P931.UpstreamCurve.rationalValueAt_functional
#print axioms P931.UpstreamCurve.infinite_shared_block_projective_branch
