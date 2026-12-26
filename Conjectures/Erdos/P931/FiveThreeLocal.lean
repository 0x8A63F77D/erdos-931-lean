module
public import Conjectures.Erdos.P931.FiveThreeWeights
public import Conjectures.Erdos.P931.SeriesMarkedResidue

@[expose] public section

/-!
# Local order estimates for first-order logarithmic-jet interpolation

Stage B (part 1): defines the finite auxiliary polynomial `P(X, Y, Z)` and
the `n`-differential coefficient `Ψ = P.evalDiff n F G ω θ`, then proves on
actual `RatFunc K` and formal Laurent series `LS K`:
1. Exact Taylor expansion at any label pair `(i, j)` and vanishing order from
   `(X - C r₀)^m ∣ P_{r,d}^{i,j}` (including zero polynomials).
2. Regularity of `ω = dF / H(F)` away from poles and marks, simple pole with
   residue from `SeriesMarkedResidue`, exact order at finite poles, and exact
   order at infinity via the Wronskian degree.
3. Local lower bounds at ordinary points (`≥ 0`), exclusive marks (`≥ -n`),
   and shared marks (`≥ -A x - B y`) after dividing `(x, y)` by `gcd(x, y)`.
4. Exact orders (and nonvanishing of `Ψ`) at finite common poles and infinity
   from strict leading-term dominance.
-/

namespace Conjectures.Erdos.P931
open Polynomial
open scoped LaurentSeries BigOperators
noncomputable section

variable {K : Type*} [Field K]

section SeriesHelpers

theorem algebraMap_LS_eq_seriesConstant (c : K) :
    algebraMap K (LS K) c = seriesConstant c := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
  rfl

theorem jetOrder_mono {m n : ℤ} {f : LS K} (h : m ≤ n) (hf : jetOrder n f) :
    jetOrder m f := fun j hj => hf j (hj.trans_le h)

theorem jetOrder_add {n : ℤ} {f g : LS K} (hf : jetOrder n f) (hg : jetOrder n g) :
    jetOrder n (f + g) := by
  intro j hj
  simp only [HahnSeries.coeff_add', Pi.add_apply, hf j hj, hg j hj, add_zero]

theorem jetOrder_one : jetOrder 0 (1 : LS K) := by
  intro j hj
  simp [HahnSeries.coeff_one, ne_of_lt hj]

theorem jetOrder_sum {ι : Type*} (S : Finset ι) (f : ι → LS K) (n : ℤ)
    (h : ∀ i ∈ S, jetOrder n (f i)) :
    jetOrder n (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using jetOrder_zero (K := K) n
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact jetOrder_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem jetOrder_pow {f : LS K} {m : ℤ} (hf : jetOrder m f) :
    ∀ k : ℕ, jetOrder ((k : ℤ) * m) (f ^ k)
  | 0 => by simpa only [Nat.cast_zero, zero_mul, pow_zero] using jetOrder_one (K := K)
  | k + 1 => by
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact jetOrder_mul (jetOrder_pow hf k) hf

theorem coeff_pow_at_bound {f : LS K} {m : ℤ} (hf : jetOrder m f) :
    ∀ k : ℕ, (f ^ k).coeff ((k : ℤ) * m) = (f.coeff m) ^ k
  | 0 => by simp [HahnSeries.coeff_one]
  | k + 1 => by
    rw [pow_succ, pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [coeff_mul_at_bound (jetOrder_pow hf k) hf, coeff_pow_at_bound hf k]

theorem coeff_prod_at_bound {ι : Type*} (S : Finset ι) (f : ι → LS K) (o : ι → ℤ)
    (h : ∀ i ∈ S, jetOrder (o i) (f i)) :
    jetOrder (∑ i ∈ S, o i) (∏ i ∈ S, f i) ∧
      (∏ i ∈ S, f i).coeff (∑ i ∈ S, o i) = ∏ i ∈ S, (f i).coeff (o i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact ⟨jetOrder_one, by simp [HahnSeries.coeff_one]⟩
  | @insert i S hi ih =>
    have hFi := h i (Finset.mem_insert_self _ _)
    have hS := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨jetOrder_mul hFi hS.1, by rw [coeff_mul_at_bound hFi hS.1, hS.2]⟩

theorem coeff_sum_eq_of_strict {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (g : ι → LS K) {m₀ : ι} (hm₀ : m₀ ∈ S) {o₀ : ℤ}
    (h0 : jetOrder o₀ (g m₀))
    (hrest : ∀ m ∈ S, m ≠ m₀ → jetOrder (o₀ + 1) (g m)) :
    jetOrder o₀ (∑ m ∈ S, g m) ∧ (∑ m ∈ S, g m).coeff o₀ = (g m₀).coeff o₀ := by
  have hsplit : ∑ m ∈ S, g m = g m₀ + ∑ m ∈ S.erase m₀, g m :=
    (Finset.add_sum_erase S g hm₀).symm
  have htail : jetOrder (o₀ + 1) (∑ m ∈ S.erase m₀, g m) :=
    jetOrder_sum _ _ _ fun m hm =>
      hrest m (Finset.mem_of_mem_erase hm) (Finset.ne_of_mem_erase hm)
  rw [hsplit]
  refine ⟨jetOrder_add h0 (jetOrder_mono (by omega) htail), ?_⟩
  simp only [HahnSeries.coeff_add', Pi.add_apply, htail o₀ (by omega), add_zero]

theorem jetOrder_iff_finiteOrder {f : RatFunc K} (hf : f ≠ 0) (a : K) (m : ℤ) :
    jetOrder m (localRatAlg a f) ↔ m ≤ finiteOrder f a := by
  have hord : (localRatAlg a f).order = finiteOrder f a := by
    rw [localRatAlg_eq]
    exact ratLocalSeries_order a f hf
  have hnz : localRatAlg a f ≠ 0 := by
    intro h
    exact hf (localRatAlg_injective a (h.trans (map_zero _).symm))
  constructor
  · intro hj
    rw [← hord]
    exact order_of_jetOrder hj hnz
  · intro hle
    exact jetOrder_of_order (hord.symm ▸ hle)

theorem finiteOrder_eq_of_local_coeff {f : RatFunc K} (a : K) {m : ℤ}
    (hj : jetOrder m (localRatAlg a f)) (hc : (localRatAlg a f).coeff m ≠ 0) :
    f ≠ 0 ∧ finiteOrder f a = m := by
  have hnz : localRatAlg a f ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hc
  have hf : f ≠ 0 := fun h => hnz (by rw [h, map_zero])
  refine ⟨hf, ?_⟩
  rw [← ratLocalSeries_order a f hf, ← localRatAlg_eq]
  exact exactOrder_of_coeff hj hc

theorem jetOrder_aeval_regular {R : LS K} (hR : jetOrder 0 R) (p : K[X]) :
    jetOrder 0 (Polynomial.aeval R p) := by
  rw [Polynomial.aeval_eq_sum_range]
  apply jetOrder_sum
  intro i _
  have hc : jetOrder 0 (algebraMap K (LS K) (p.coeff i)) := by
    rw [algebraMap_LS_eq_seriesConstant]
    exact seriesConstant_order _
  have hp : jetOrder 0 (R ^ i) := by
    simpa only [mul_zero] using jetOrder_pow hR i
  rw [Algebra.smul_def]
  simpa only [add_zero] using jetOrder_mul hc hp

theorem jetOrder_aeval_of_dvd {R : LS K} (hR : jetOrder 0 R) {r₀ : K}
    (hRc : R.coeff 0 = r₀) {p : K[X]} {k : ℕ} (hdvd : (X - C r₀) ^ k ∣ p) :
    jetOrder (k : ℤ) (Polynomial.aeval R p) := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    algebraMap_LS_eq_seriesConstant]
  have hsub : jetOrder 1 (R - seriesConstant r₀) := by
    apply jetOrder_succ (jetOrder_sub hR (seriesConstant_order r₀))
    simp only [HahnSeries.coeff_sub, hRc, seriesConstant_coeff, sub_self]
  have hpow : jetOrder (k : ℤ) ((R - seriesConstant r₀) ^ k) := by
    simpa only [mul_one] using jetOrder_pow hsub k
  simpa only [add_zero] using jetOrder_mul hpow (jetOrder_aeval_regular hR q)

end SeriesHelpers

section AuxPolynomial

/-- Finite sparse auxiliary polynomial `P(X, Y, Z) = ∑_{m ∈ supp} coeff m · X^u Y^v Z^s`. -/
structure AuxPoly (K : Type*) where
  supp : Finset Mono3
  coeff : Mono3 → K

/-- Rational-function evaluation `P(F, G, R)`. -/
def AuxPoly.evalRat (P : AuxPoly K) (F G R : RatFunc K) : RatFunc K :=
  ∑ m ∈ P.supp, algebraMap K (RatFunc K) (P.coeff m) * F ^ m.u * G ^ m.v * R ^ m.s

/-- Direct `n`-differential coefficient `∑ coeff m · F^u G^v ω^{n-s} θ^s`, avoiding
division by `ω` at points where `ω` vanishes. -/
def AuxPoly.evalDiff (P : AuxPoly K) (n : ℕ) (F G ω θ : RatFunc K) : RatFunc K :=
  ∑ m ∈ P.supp, algebraMap K (RatFunc K) (P.coeff m) *
    F ^ m.u * G ^ m.v * ω ^ (n - m.s) * θ ^ m.s

theorem AuxPoly.evalDiff_eq_mul_evalRat (P : AuxPoly K) (n : ℕ)
    (F G ω θ : RatFunc K) (hω : ω ≠ 0) (hs : ∀ m ∈ P.supp, m.s ≤ n) :
    P.evalDiff n F G ω θ = ω ^ n * P.evalRat F G (θ / ω) := by
  unfold evalDiff evalRat
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hsm := hs m hm
  have hpow : ω ^ n = ω ^ (n - m.s) * ω ^ m.s := by
    rw [← pow_add, Nat.sub_add_cancel hsm]
  rw [div_pow, hpow]
  have hws : ω ^ m.s ≠ 0 := pow_ne_zero _ hω
  field_simp [hws]

/-- Taylor coefficient polynomial `P_{r,d}^{i,j}(Z)` in the expansion
`P(X, Y, Z) = ∑_{r,d} (X - i)^r (Y - j)^d P_{r,d}^{i,j}(Z)`. -/
def AuxPoly.taylorZ (P : AuxPoly K) (i j : K) (r d : ℕ) : K[X] :=
  ∑ m ∈ P.supp,
    if r ≤ m.u ∧ d ≤ m.v then
      C (P.coeff m * (m.u.choose r : K) * i ^ (m.u - r) *
        (m.v.choose d : K) * j ^ (m.v - d)) * X ^ m.s
    else 0

private theorem ls_binomial_expand (F : LS K) (i : K) (u U : ℕ) (hu : u ≤ U) :
    F ^ u = ∑ r ∈ Finset.range (U + 1),
      if r ≤ u then
        (F - seriesConstant i) ^ r * seriesConstant ((u.choose r : K) * i ^ (u - r))
      else 0 := by
  have hstep : F ^ u = ((F - seriesConstant i) + seriesConstant i) ^ u := by
    congr 1; ring
  rw [hstep, add_pow]
  have hfilter :
      ∑ r ∈ Finset.range (U + 1),
        (if r ≤ u then
          (F - seriesConstant i) ^ r * seriesConstant ((u.choose r : K) * i ^ (u - r))
        else 0) =
      ∑ r ∈ Finset.range (u + 1),
        (F - seriesConstant i) ^ r * seriesConstant ((u.choose r : K) * i ^ (u - r)) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr
    · ext r
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro r _; rfl
  rw [hfilter]
  apply Finset.sum_congr rfl
  intro r _
  simp only [← algebraMap_LS_eq_seriesConstant, map_mul, map_pow, map_natCast]
  ring

/-- Exact local Taylor expansion of `P(F, G, R)` at `(i, j)` in `LS K`. -/
theorem AuxPoly.local_evalRat_taylor (P : AuxPoly K) (a i j : K)
    (U V : ℕ) (F G R : RatFunc K)
    (hU : ∀ m ∈ P.supp, m.u ≤ U) (hV : ∀ m ∈ P.supp, m.v ≤ V) :
    localRatAlg a (P.evalRat F G R) =
      ∑ r ∈ Finset.range (U + 1), ∑ d ∈ Finset.range (V + 1),
        (localRatAlg a (F - algebraMap K (RatFunc K) i)) ^ r *
          (localRatAlg a (G - algebraMap K (RatFunc K) j)) ^ d *
          Polynomial.aeval (localRatAlg a R) (P.taylorZ i j r d) := by
  set f := localRatAlg a F
  set g := localRatAlg a G
  set z := localRatAlg a R
  have hfsub : localRatAlg a (F - algebraMap K (RatFunc K) i) = f - seriesConstant i := by
    rw [map_sub, localRatAlg_constant]
  have hgsub : localRatAlg a (G - algebraMap K (RatFunc K) j) = g - seriesConstant j := by
    rw [map_sub, localRatAlg_constant]
  rw [hfsub, hgsub]
  have hlhs : localRatAlg a (P.evalRat F G R) =
      ∑ m ∈ P.supp, seriesConstant (P.coeff m) * f ^ m.u * g ^ m.v * z ^ m.s := by
    unfold evalRat
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m _
    simp only [map_mul, map_pow, localRatAlg_constant, f, g, z]
  rw [hlhs]
  have hterm : ∀ m ∈ P.supp,
      seriesConstant (P.coeff m) * f ^ m.u * g ^ m.v * z ^ m.s =
        ∑ r ∈ Finset.range (U + 1), ∑ d ∈ Finset.range (V + 1),
          (f - seriesConstant i) ^ r * (g - seriesConstant j) ^ d *
            Polynomial.aeval z
              (if r ≤ m.u ∧ d ≤ m.v then
                C (P.coeff m * (m.u.choose r : K) * i ^ (m.u - r) *
                  (m.v.choose d : K) * j ^ (m.v - d)) * X ^ m.s
              else 0) := by
    intro m hm
    rw [ls_binomial_expand f i m.u U (hU m hm), ls_binomial_expand g j m.v V (hV m hm)]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro d _
    by_cases hru : r ≤ m.u <;> by_cases hdv : d ≤ m.v
    · simp only [hru, hdv, and_self, ↓reduceIte, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, ← algebraMap_LS_eq_seriesConstant, map_natCast]
      ring
    · simp only [hru, hdv, and_false, ↓reduceIte, mul_zero, zero_mul, map_zero]
    · simp only [hru, hdv, false_and, ↓reduceIte, zero_mul, mul_zero, map_zero]
    · simp only [hru, hdv, and_self, ↓reduceIte, zero_mul, mul_zero, map_zero]
  have hterm' : ∀ m ∈ P.supp,
      seriesConstant (P.coeff m) * f ^ m.u * g ^ m.v * z ^ m.s =
        ∑ r ∈ Finset.range (U + 1), ∑ d ∈ Finset.range (V + 1),
          (f - seriesConstant i) ^ r * (g - seriesConstant j) ^ d *
            Polynomial.aeval z
              (if r ≤ m.u ∧ d ≤ m.v then
                C (P.coeff m * (m.u.choose r : K) * i ^ (m.u - r) *
                  (m.v.choose d : K) * j ^ (m.v - d)) * X ^ m.s
              else 0) := hterm
  calc
    ∑ m ∈ P.supp, seriesConstant (P.coeff m) * f ^ m.u * g ^ m.v * z ^ m.s
      = ∑ m ∈ P.supp, ∑ r ∈ Finset.range (U + 1), ∑ d ∈ Finset.range (V + 1),
          (f - seriesConstant i) ^ r * (g - seriesConstant j) ^ d *
            Polynomial.aeval z
              (if r ≤ m.u ∧ d ≤ m.v then
                C (P.coeff m * (m.u.choose r : K) * i ^ (m.u - r) *
                  (m.v.choose d : K) * j ^ (m.v - d)) * X ^ m.s
              else 0) := Finset.sum_congr rfl hterm'
    _ = ∑ r ∈ Finset.range (U + 1), ∑ m ∈ P.supp, ∑ d ∈ Finset.range (V + 1),
          (f - seriesConstant i) ^ r * (g - seriesConstant j) ^ d *
            Polynomial.aeval z
              (if r ≤ m.u ∧ d ≤ m.v then
                C (P.coeff m * (m.u.choose r : K) * i ^ (m.u - r) *
                  (m.v.choose d : K) * j ^ (m.v - d)) * X ^ m.s
              else 0) := Finset.sum_comm
    _ = ∑ r ∈ Finset.range (U + 1), ∑ d ∈ Finset.range (V + 1), ∑ m ∈ P.supp,
          (f - seriesConstant i) ^ r * (g - seriesConstant j) ^ d *
            Polynomial.aeval z
              (if r ≤ m.u ∧ d ≤ m.v then
                C (P.coeff m * (m.u.choose r : K) * i ^ (m.u - r) *
                  (m.v.choose d : K) * j ^ (m.v - d)) * X ^ m.s
              else 0) := by
          apply Finset.sum_congr rfl
          intro r _
          exact Finset.sum_comm
    _ = _ := by
          apply Finset.sum_congr rfl
          intro r _
          apply Finset.sum_congr rfl
          intro d _
          rw [← Finset.mul_sum, ← map_sum]
          rfl

end AuxPolynomial

section MarkedDifferentialLocal

/-- Nonvanishing of `rationalDerivative F.map` for any nonconstant `InfinityPoleMap`. -/
theorem rationalDerivative_ne_zero [CharZero K] (F : InfinityPoleMap K) :
    rationalDerivative F.map ≠ 0 := by
  unfold rationalDerivative
  exact div_ne_zero (RatFunc.algebraMap_ne_zero F.W_ne_zero)
    (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 F.map.denom_ne_zero))

/-- Nonvanishing of `markedLogForm I F.map`. -/
theorem markedLogForm_ne_zero [CharZero K] (I : Finset K) (F : InfinityPoleMap K) :
    markedLogForm I F.map ≠ 0 := by
  unfold markedLogForm
  apply div_ne_zero (rationalDerivative_ne_zero F)
  apply Finset.prod_ne_zero_iff.mpr
  intro c _
  have hq := RatFunc.algebraMap_ne_zero F.map.denom_ne_zero
  have hfrac : F.map - algebraMap K (RatFunc K) c =
      algebraMap K[X] (RatFunc K) (F.fiberPoly c) /
        algebraMap K[X] (RatFunc K) F.map.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom F.map]
    rw [InfinityPoleMap.fiberPoly, map_sub, map_mul, sub_div,
      mul_div_cancel_right₀ _ hq, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
  rw [hfrac]
  exact div_ne_zero (RatFunc.algebraMap_ne_zero (F.fiberPoly_ne_zero c)) hq

theorem map_ne_zero (F : InfinityPoleMap K) : F.map ≠ 0 := by
  intro h
  have hd : F.map.num = 0 := by rw [h, RatFunc.num_zero]
  have hm := F.M_pos
  unfold InfinityPoleMap.M at hm
  rw [hd, natDegree_zero] at hm
  omega

theorem map_sub_ne_zero (F : InfinityPoleMap K) (c : K) :
    F.map - algebraMap K (RatFunc K) c ≠ 0 := by
  have hq := RatFunc.algebraMap_ne_zero F.map.denom_ne_zero
  have hfrac : F.map - algebraMap K (RatFunc K) c =
      algebraMap K[X] (RatFunc K) (F.fiberPoly c) /
        algebraMap K[X] (RatFunc K) F.map.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom F.map]
    rw [InfinityPoleMap.fiberPoly, map_sub, map_mul, sub_div,
      mul_div_cancel_right₀ _ hq, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
  rw [hfrac]
  exact div_ne_zero (RatFunc.algebraMap_ne_zero (F.fiberPoly_ne_zero c)) hq

private theorem local_denom_order_zero [DecidableEq K] (F : InfinityPoleMap K) {a : K}
    (ha : a ∉ F.poles) :
    jetOrder 0 (localPolyAlg a F.map.denom) ∧
      (localPolyAlg a F.map.denom).coeff 0 ≠ 0 := by
  have hnd : F.map.denom.eval a ≠ 0 := by
    intro he
    exact ha (Multiset.mem_toFinset.mpr ((mem_roots F.map.denom_ne_zero).mpr he))
  have h0 : localPolyAlg a F.map.denom ≠ 0 :=
    fun h => F.map.denom_ne_zero (localPolyAlg_injective a (h.trans (map_zero _).symm))
  have hord : (localPolyAlg a F.map.denom).order = 0 := by
    rw [localPolyAlg_apply,
      polyAsLaurent_order ((Polynomial.comp_X_add_C_ne_zero_iff (t := a)).mpr F.map.denom_ne_zero),
      ← Polynomial.rootMultiplicity_eq_natTrailingDegree,
      rootMultiplicity_eq_zero (show ¬ F.map.denom.IsRoot a from hnd)]
    rfl
  refine ⟨jetOrder_of_order hord.ge, ?_⟩
  rw [← hord]
  exact (HahnSeries.coeff_order_eq_zero.not).2 h0

private theorem local_poly_regular (a : K) (p : K[X]) :
    jetOrder 0 (localPolyAlg a p) := by
  rw [localPolyAlg_apply]
  intro j hj
  rw [polyAsLaurent, PowerSeries.coeff_coe, ite_eq_left hj]

theorem map_regular_outside_poles [DecidableEq K] (F : InfinityPoleMap K) {a : K}
    (ha : a ∉ F.poles) :
    jetOrder 0 (localRatAlg a F.map) := by
  have hd := local_denom_order_zero F ha
  have hnum : jetOrder 0 (localPolyAlg a F.map.num) := local_poly_regular a _
  rw [localRatAlg_apply]
  have hnz : localPolyAlg a F.map.denom ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hd.2
  have hinv : jetOrder 0 ((localPolyAlg a F.map.denom)⁻¹) := by
    apply jetOrder_of_order
    have h := HahnSeries.order_mul (inv_ne_zero hnz) hnz
    rw [inv_mul_cancel₀ hnz, HahnSeries.order_one, exactOrder_of_coeff hd.1 hd.2, add_zero] at h
    omega
  rw [div_eq_mul_inv]
  simpa only [add_zero] using jetOrder_mul hnum hinv

theorem rationalDerivative_regular_outside_poles [DecidableEq K] (F : InfinityPoleMap K)
    {a : K} (ha : a ∉ F.poles) :
    jetOrder 0 (localRatAlg a (rationalDerivative F.map)) := by
  rw [localRatDerivative_commutes]
  have h := jetOrder_derivative (map_regular_outside_poles F ha)
  have hreg : jetOrder 0 (localRatAlg a F.map) := map_regular_outside_poles F ha
  intro j hj
  rw [coeff_derivative_laurent]
  by_cases hjm : j = -1
  · subst hjm; simp
  · rw [hreg (j + 1) (by omega), mul_zero]

theorem map_sub_unit_outside [DecidableEq K] (F : InfinityPoleMap K) {a c : K}
    (hap : a ∉ F.poles) (haf : a ∉ F.fiberSet c) :
    jetOrder 0 (localRatAlg a (F.map - algebraMap K (RatFunc K) c)) ∧
      (localRatAlg a (F.map - algebraMap K (RatFunc K) c)).coeff 0 ≠ 0 := by
  have hd := local_denom_order_zero F hap
  have hne : (F.fiberPoly c).eval a ≠ 0 := by
    intro he
    exact haf (Multiset.mem_toFinset.mpr ((mem_roots (F.fiberPoly_ne_zero c)).mpr he))
  have hnum0 : localPolyAlg a (F.fiberPoly c) ≠ 0 :=
    fun h => F.fiberPoly_ne_zero c (localPolyAlg_injective a (h.trans (map_zero _).symm))
  have hnord : (localPolyAlg a (F.fiberPoly c)).order = 0 := by
    rw [localPolyAlg_apply,
      polyAsLaurent_order ((Polynomial.comp_X_add_C_ne_zero_iff (t := a)).mpr (F.fiberPoly_ne_zero c)),
      ← Polynomial.rootMultiplicity_eq_natTrailingDegree,
      rootMultiplicity_eq_zero (show ¬ (F.fiberPoly c).IsRoot a from hne)]
    rfl
  have hnum_j : jetOrder 0 (localPolyAlg a (F.fiberPoly c)) := jetOrder_of_order hnord.ge
  have hnum_c : (localPolyAlg a (F.fiberPoly c)).coeff 0 ≠ 0 := by
    rw [← hnord]; exact (HahnSeries.coeff_order_eq_zero.not).2 hnum0
  have hq := RatFunc.algebraMap_ne_zero F.map.denom_ne_zero
  have hfrac : F.map - algebraMap K (RatFunc K) c =
      algebraMap K[X] (RatFunc K) (F.fiberPoly c) /
        algebraMap K[X] (RatFunc K) F.map.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom F.map]
    rw [InfinityPoleMap.fiberPoly, map_sub, map_mul, sub_div,
      mul_div_cancel_right₀ _ hq, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
  rw [hfrac, localRatAlg_apply_fraction]
  have hres := coeff_div_at_bound hnum_j hd.1 hnum_c hd.2
  rw [sub_zero] at hres
  exact ⟨hres.1, by rw [hres.2]; exact div_ne_zero hnum_c hd.2⟩

theorem markedLogForm_regular [DecidableEq K] (I : Finset K) (F : InfinityPoleMap K)
    {a : K} (hap : a ∉ F.poles) (ham : a ∉ F.marks I) :
    jetOrder 0 (localRatAlg a (markedLogForm I F.map)) := by
  have hd := rationalDerivative_regular_outside_poles F hap
  have hfac : ∀ c ∈ I,
      jetOrder 0 (localRatAlg a (F.map - algebraMap K (RatFunc K) c)) ∧
      (localRatAlg a (F.map - algebraMap K (RatFunc K) c)).coeff 0 ≠ 0 := by
    intro c hc
    apply map_sub_unit_outside F hap
    intro haf
    exact ham (Finset.mem_biUnion.mpr ⟨c, hc, haf⟩)
  have hprod := jetOrder_prod_zero I
    (fun c => localRatAlg a (F.map - algebraMap K (RatFunc K) c))
    (fun c hc => (hfac c hc).1)
  have hpc : (∏ c ∈ I, localRatAlg a (F.map - algebraMap K (RatFunc K) c)).coeff 0 ≠ 0 := by
    rw [hprod.2]
    exact Finset.prod_ne_zero_iff.mpr fun c hc => (hfac c hc).2
  have hpnz : ∏ c ∈ I, localRatAlg a (F.map - algebraMap K (RatFunc K) c) ≠ 0 :=
    HahnSeries.ne_zero_of_coeff_ne_zero hpc
  have hinv : jetOrder 0 ((∏ c ∈ I, localRatAlg a (F.map - algebraMap K (RatFunc K) c))⁻¹) := by
    apply jetOrder_of_order
    have h := HahnSeries.order_mul (inv_ne_zero hpnz) hpnz
    rw [inv_mul_cancel₀ hpnz, HahnSeries.order_one, exactOrder_of_coeff hprod.1 hpc, add_zero] at h
    omega
  rw [markedLogForm, map_div₀ (localRatAlg a), map_prod (localRatAlg a), div_eq_mul_inv]
  simpa only [add_zero] using jetOrder_mul hd hinv

/-- Exact local order of `dF / H(F)` at a finite pole `a ∈ F.poles`. -/
theorem markedLogForm_at_pole [CharZero K] [DecidableEq K] (I : Finset K)
    (F : InfinityPoleMap K) {a : K} (ha : a ∈ F.poles) :
    let m : ℕ := rootMultiplicity a F.map.denom
    let ord : ℤ := ((I.card : ℤ) - 1) * (m : ℤ) - 1
    jetOrder ord (localRatAlg a (markedLogForm I F.map)) ∧
      (localRatAlg a (markedLogForm I F.map)).coeff ord ≠ 0 := by
  intro m ord
  have hm_pos : 0 < m :=
    (rootMultiplicity_pos F.map.denom_ne_zero).mpr
      ((mem_roots F.map.denom_ne_zero).mp (Multiset.mem_toFinset.mp ha))
  have hm_ne : (m : ℤ) ≠ 0 := by omega
  have hFne : F.map ≠ 0 := map_ne_zero F
  have hd_eval : F.map.denom.eval a = 0 :=
    (mem_roots F.map.denom_ne_zero).mp (Multiset.mem_toFinset.mp ha)
  have hn_eval : F.map.num.eval a ≠ 0 := fun hn => F.not_both_eval_zero a hn hd_eval
  have hFord : finiteOrder F.map a = -(m : ℤ) := by
    unfold finiteOrder
    rw [rootMultiplicity_eq_zero (show ¬ F.map.num.IsRoot a from hn_eval)]
    simp [m]
  set f := localRatAlg a F.map
  have hf_ord : f.order = -(m : ℤ) := by
    change (localRatAlg a F.map).order = _
    rw [localRatAlg_eq, ratLocalSeries_order a F.map hFne, hFord]
  have hf_j : jetOrder (-(m : ℤ)) f := jetOrder_of_order hf_ord.ge
  have hf_nz : f ≠ 0 := fun h => hFne (localRatAlg_injective a (h.trans (map_zero _).symm))
  have hf_c : f.coeff (-(m : ℤ)) ≠ 0 := by
    rw [← hf_ord]; exact (HahnSeries.coeff_order_eq_zero.not).2 hf_nz
  have hder_c : (LaurentSeries.derivative K f).coeff (-(m : ℤ) - 1) =
      ((-(m : ℤ)) : K) * f.coeff (-(m : ℤ)) := by
    rw [coeff_derivative_laurent, show -(m : ℤ) - 1 + 1 = -(m : ℤ) by omega]
    push_cast; ring
  have hder_nz : (LaurentSeries.derivative K f).coeff (-(m : ℤ) - 1) ≠ 0 := by
    rw [hder_c]
    exact mul_ne_zero (by exact_mod_cast (show -(m : ℤ) ≠ 0 by omega)) hf_c
  have hder_j : jetOrder (-(m : ℤ) - 1) (LaurentSeries.derivative K f) :=
    jetOrder_derivative hf_j
  have hfac_j : ∀ c ∈ I, jetOrder (-(m : ℤ)) (f - seriesConstant c) := fun c _ =>
    jetOrder_sub hf_j (jetOrder_mono (by omega) (seriesConstant_order c))
  have hfac_c : ∀ c ∈ I, (f - seriesConstant c).coeff (-(m : ℤ)) = f.coeff (-(m : ℤ)) := by
    intro c _
    simp only [HahnSeries.coeff_sub, seriesConstant, HahnSeries.coeff_single,
      show -(m : ℤ) ≠ 0 by omega, ↓reduceIte, sub_zero]
  have hprod := coeff_prod_at_bound I (fun c => f - seriesConstant c) (fun _ => -(m : ℤ)) hfac_j
  have hsum_ord : ∑ _ ∈ I, -(m : ℤ) = -((I.card : ℤ) * (m : ℤ)) := by
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hpc : (∏ c ∈ I, (f - seriesConstant c)).coeff (-((I.card : ℤ) * (m : ℤ))) ≠ 0 := by
    rw [← hsum_ord, hprod.2]
    apply Finset.prod_ne_zero_iff.mpr
    intro c hc
    rw [hfac_c c hc]
    exact hf_c
  have hpj : jetOrder (-((I.card : ℤ) * (m : ℤ))) (∏ c ∈ I, (f - seriesConstant c)) := by
    rw [← hsum_ord]; exact hprod.1
  have hres := coeff_div_at_bound hder_j hpj hder_nz hpc
  have hord_eq : -(m : ℤ) - 1 - -((I.card : ℤ) * (m : ℤ)) = ord := by
    change _ = ((I.card : ℤ) - 1) * (m : ℤ) - 1
    ring
  rw [hord_eq] at hres
  have hform : localRatAlg a (markedLogForm I F.map) =
      LaurentSeries.derivative K f / ∏ c ∈ I, (f - seriesConstant c) := by
    rw [markedLogForm, map_div₀ (localRatAlg a), localRatDerivative_commutes,
      map_prod (localRatAlg a)]
    congr 1
    apply Finset.prod_congr rfl
    intro c _
    rw [map_sub, localRatAlg_constant]
  rw [hform]
  exact ⟨hres.1, by rw [hres.2]; exact div_ne_zero hder_nz hpc⟩

private theorem natDegree_derivative_eq_pred [CharZero K] {p : K[X]}
    (hp : 0 < p.natDegree) :
    p.derivative.natDegree = p.natDegree - 1 := by
  have hle : p.derivative.natDegree ≤ p.natDegree - 1 := (natDegree_derivative p).le
  have hge : p.natDegree - 1 ≤ p.derivative.natDegree := by
    apply le_natDegree_of_ne_zero
    rw [coeff_derivative, show p.natDegree - 1 + 1 = p.natDegree by omega]
    have hp0 : p ≠ 0 := by intro hz; rw [hz, natDegree_zero] at hp; omega
    have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
    have hn : ((p.natDegree - 1 : ℕ) : K) + 1 ≠ 0 := by
      have : ((p.natDegree - 1 : ℕ) : K) + 1 = (p.natDegree : K) := by
        exact_mod_cast (show p.natDegree - 1 + 1 = p.natDegree by omega)
      rw [this]; exact_mod_cast (ne_of_gt hp)
    exact mul_ne_zero hlc hn
  omega

/-- Exact degree of the Wronskian when `deg q < deg p` in characteristic zero. -/
theorem wronskian_natDegree_eq [CharZero K] (p q : K[X]) (hq : q ≠ 0)
    (h : q.natDegree < p.natDegree) :
    (wronskian p q).natDegree = p.natDegree + q.natDegree - 1 := by
  have hle := wronskian_degree_bound p q h
  have hp : p ≠ 0 := by
    intro he; rw [he, natDegree_zero] at h; omega
  have hdp : p.derivative.natDegree = p.natDegree - 1 :=
    natDegree_derivative_eq_pred (by omega)
  have hpd_ne : p.derivative ≠ 0 := by
    intro hz
    have hc := congrArg (fun r : K[X] => r.coeff (p.natDegree - 1)) hz
    rw [coeff_derivative, show p.natDegree - 1 + 1 = p.natDegree by omega, coeff_zero] at hc
    have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
    have hn : ((p.natDegree - 1 : ℕ) : K) + 1 ≠ 0 := by
      have : ((p.natDegree - 1 : ℕ) : K) + 1 = (p.natDegree : K) := by
        exact_mod_cast (show p.natDegree - 1 + 1 = p.natDegree by omega)
      rw [this]; exact_mod_cast (show p.natDegree ≠ 0 by omega)
    exact mul_ne_zero hlc hn hc
  have hcoeff : (wronskian p q).coeff (p.natDegree + q.natDegree - 1) =
      p.leadingCoeff * q.leadingCoeff * ((p.natDegree : K) - (q.natDegree : K)) := by
    unfold wronskian
    rw [coeff_sub]
    have h1 : (p.derivative * q).coeff (p.natDegree + q.natDegree - 1) =
        p.leadingCoeff * q.leadingCoeff * (p.natDegree : K) := by
      have hdeg : (p.derivative * q).natDegree = p.natDegree + q.natDegree - 1 := by
        rw [natDegree_mul hpd_ne hq, hdp]; omega
      rw [← hdeg, ← leadingCoeff, leadingCoeff_mul, leadingCoeff_derivative]
      ring
    have h2 : (p * q.derivative).coeff (p.natDegree + q.natDegree - 1) =
        p.leadingCoeff * q.leadingCoeff * (q.natDegree : K) := by
      by_cases hq0 : q.natDegree = 0
      · rw [derivative_of_natDegree_zero hq0, mul_zero, coeff_zero, hq0, Nat.cast_zero, mul_zero]
      · have hdq : q.derivative.natDegree = q.natDegree - 1 :=
          natDegree_derivative_eq_pred (by omega)
        have hqd_ne : q.derivative ≠ 0 := by
          intro hz
          have hc := congrArg (fun r : K[X] => r.coeff (q.natDegree - 1)) hz
          rw [coeff_derivative, show q.natDegree - 1 + 1 = q.natDegree by omega, coeff_zero] at hc
          have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
          have hn : ((q.natDegree - 1 : ℕ) : K) + 1 ≠ 0 := by
            have : ((q.natDegree - 1 : ℕ) : K) + 1 = (q.natDegree : K) := by
              exact_mod_cast (show q.natDegree - 1 + 1 = q.natDegree by omega)
            rw [this]; exact_mod_cast hq0
          exact mul_ne_zero hlc hn hc
        have hdeg : (p * q.derivative).natDegree = p.natDegree + q.natDegree - 1 := by
          rw [natDegree_mul hp hqd_ne, hdq]; omega
        rw [← hdeg, ← leadingCoeff, leadingCoeff_mul, leadingCoeff_derivative]
        ring
    rw [h1, h2]
    ring
  have hne : (wronskian p q).coeff (p.natDegree + q.natDegree - 1) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero
      (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hq))
      (sub_ne_zero.mpr (by exact_mod_cast (show p.natDegree ≠ q.natDegree by omega)))
  exact le_antisymm hle (le_natDegree_of_ne_zero hne)

/-- Exact order at infinity of `dF / H(F)`. -/
theorem infinityOrder_markedLogForm [CharZero K] (I : Finset K) (F : InfinityPoleMap K) :
    infinityOrder (markedLogForm I F.map) =
      ((I.card : ℤ) - 1) * ((F.M - F.Q : ℕ) : ℤ) + 1 := by
  have hm_lt : F.Q < F.M := F.degree_lt
  have hd_der : (rationalDerivative F.map).intDegree = ((F.M - F.Q : ℕ) : ℤ) - 1 := by
    unfold rationalDerivative
    change (algebraMap K[X] (RatFunc K) F.W /
      algebraMap K[X] (RatFunc K) (F.map.denom ^ 2)).intDegree = _
    rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero F.W_ne_zero)
      (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 F.map.denom_ne_zero)),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial,
      natDegree_pow]
    change ((wronskian F.map.num F.map.denom).natDegree : ℤ) -
      ((2 * F.map.denom.natDegree : ℕ) : ℤ) = _
    rw [wronskian_natDegree_eq _ _ F.map.denom_ne_zero F.degree_lt]
    unfold InfinityPoleMap.M InfinityPoleMap.Q at hm_lt ⊢
    omega
  have hfac_deg : ∀ c ∈ I, (F.map - algebraMap K (RatFunc K) c).intDegree =
      ((F.M - F.Q : ℕ) : ℤ) := by
    intro c _
    have hq := RatFunc.algebraMap_ne_zero F.map.denom_ne_zero
    have hfrac : F.map - algebraMap K (RatFunc K) c =
        algebraMap K[X] (RatFunc K) (F.fiberPoly c) /
          algebraMap K[X] (RatFunc K) F.map.denom := by
      conv_lhs => rw [← RatFunc.num_div_denom F.map]
      rw [InfinityPoleMap.fiberPoly, map_sub, map_mul, sub_div,
        mul_div_cancel_right₀ _ hq, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
    rw [hfrac,
      RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero (F.fiberPoly_ne_zero c)) hq,
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, F.fiberPoly_degree c]
    change (F.M : ℤ) - (F.Q : ℤ) = _
    omega
  have hprod_deg : (∏ c ∈ I, (F.map - algebraMap K (RatFunc K) c)).intDegree =
      (I.card : ℤ) * ((F.M - F.Q : ℕ) : ℤ) := by
    classical
    induction I using Finset.induction_on with
    | empty =>
      simp [RatFunc.intDegree_one]
    | @insert c S hc ih =>
      rw [Finset.prod_insert hc,
        RatFunc.intDegree_mul (map_sub_ne_zero F c)
          (Finset.prod_ne_zero_iff.mpr fun d _ => map_sub_ne_zero F d),
        hfac_deg c (Finset.mem_insert_self _ _),
        ih (fun d hd => hfac_deg d (Finset.mem_insert_of_mem hd)),
        Finset.card_insert_of_notMem hc]
      push_cast; ring
  unfold infinityOrder markedLogForm
  rw [RatFunc.intDegree_div (rationalDerivative_ne_zero F)
    (Finset.prod_ne_zero_iff.mpr fun c _ => map_sub_ne_zero F c), hd_der, hprod_deg]
  ring

theorem infinityOrder_pow {f : RatFunc K} (hf : f ≠ 0) :
    ∀ k : ℕ, infinityOrder (f ^ k) = (k : ℤ) * infinityOrder f
  | 0 => by simp [infinityOrder, RatFunc.intDegree_one]
  | k + 1 => by
    rw [pow_succ, infinityOrder_mul (pow_ne_zero k hf) hf, infinityOrder_pow hf k]
    push_cast; ring

theorem infinityOrder_add_eq_left {a b : RatFunc K} (ha : a ≠ 0)
    (h : b = 0 ∨ (b ≠ 0 ∧ infinityOrder a < infinityOrder b)) :
    a + b ≠ 0 ∧ infinityOrder (a + b) = infinityOrder a := by
  rcases h with rfl | ⟨hb, hlt⟩
  · rw [add_zero]; exact ⟨ha, rfl⟩
  · have hdeg : b.intDegree < a.intDegree := by
      unfold infinityOrder at hlt; omega
    have hnum_lt : (b.num * a.denom).natDegree < (a.num * b.denom).natDegree := by
      rw [natDegree_mul (RatFunc.num_ne_zero hb) a.denom_ne_zero,
        natDegree_mul (RatFunc.num_ne_zero ha) b.denom_ne_zero]
      unfold RatFunc.intDegree at hdeg
      omega
    have hsum_num : a.num * b.denom + b.num * a.denom ≠ 0 := by
      intro hz
      have hdeg0 := natDegree_add_eq_left_of_natDegree_lt hnum_lt
      rw [hz, natDegree_zero] at hdeg0
      omega
    have hdenom : a.denom * b.denom ≠ 0 := mul_ne_zero a.denom_ne_zero b.denom_ne_zero
    have hfrac : a + b =
        algebraMap K[X] (RatFunc K) (a.num * b.denom + b.num * a.denom) /
          algebraMap K[X] (RatFunc K) (a.denom * b.denom) := by
      conv_lhs => rw [← RatFunc.num_div_denom a, ← RatFunc.num_div_denom b]
      rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero a.denom_ne_zero)
        (RatFunc.algebraMap_ne_zero b.denom_ne_zero),
        ← map_mul, ← map_mul, ← map_add, ← map_mul]
      rw [mul_comm a.denom b.num]
    have hne : a + b ≠ 0 := by
      rw [hfrac]
      exact div_ne_zero (RatFunc.algebraMap_ne_zero hsum_num) (RatFunc.algebraMap_ne_zero hdenom)
    refine ⟨hne, ?_⟩
    unfold infinityOrder
    rw [hfrac,
      RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hsum_num) (RatFunc.algebraMap_ne_zero hdenom),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial,
      natDegree_add_eq_left_of_natDegree_lt hnum_lt,
      natDegree_mul (RatFunc.num_ne_zero ha) b.denom_ne_zero,
      natDegree_mul a.denom_ne_zero b.denom_ne_zero]
    unfold RatFunc.intDegree
    omega

theorem infinityOrder_sum_dominant {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (g : ι → RatFunc K) {m₀ : ι} (hm₀ : m₀ ∈ S) (hg₀ : g m₀ ≠ 0)
    (hrest : ∀ m ∈ S, m ≠ m₀ → g m = 0 ∨ (g m ≠ 0 ∧ infinityOrder (g m₀) < infinityOrder (g m))) :
    (∑ m ∈ S, g m) ≠ 0 ∧ infinityOrder (∑ m ∈ S, g m) = infinityOrder (g m₀) := by
  have htail : ∀ T : Finset ι,
      (∀ m ∈ T, g m = 0 ∨ (g m ≠ 0 ∧ infinityOrder (g m₀) < infinityOrder (g m))) →
      (∑ m ∈ T, g m) = 0 ∨
        ((∑ m ∈ T, g m) ≠ 0 ∧ infinityOrder (g m₀) < infinityOrder (∑ m ∈ T, g m)) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => exact Or.inl (by simp)
    | @insert m T hm ih =>
      rw [Finset.sum_insert hm]
      have h1 := hT m (Finset.mem_insert_self _ _)
      have h2 := ih fun j hj => hT j (Finset.mem_insert_of_mem hj)
      rcases h1 with h1z | ⟨h1ne, h1lt⟩
      · rw [h1z, zero_add]; exact h2
      · rcases h2 with h2z | ⟨_h2ne, h2lt⟩
        · rw [h2z, add_zero]; exact Or.inr ⟨h1ne, h1lt⟩
        · by_cases hsum : g m + ∑ j ∈ T, g j = 0
          · exact Or.inl hsum
          · right
            refine ⟨hsum, ?_⟩
            have hle := RatFunc.intDegree_add_le hsum
            unfold infinityOrder at h1lt h2lt ⊢
            omega
  rw [← Finset.add_sum_erase S g hm₀]
  exact infinityOrder_add_eq_left hg₀
    (htail (S.erase m₀) fun m hm =>
      hrest m (Finset.mem_of_mem_erase hm) (Finset.ne_of_mem_erase hm))

end MarkedDifferentialLocal

section LocalOrdersOfPsi

variable [CharZero K] [DecidableEq K]

private theorem dominant_int_ineq {c : SlopeCase} {m : Mono3} (hm : IsLowerMono c m)
    {mq dq : ℕ} (hmq : 0 < mq) (hz : InSlopeCell c.left c.right ((dq : ℚ) / (mq : ℚ))) :
    (mq : ℤ) * m.weightE c.k + (dq : ℤ) * m.weightH c.l <
      (mq : ℤ) * c.E + (dq : ℤ) * c.C := by
  have hd := isLowerMono_dominant hm hz
  have hmq_pos : (0 : ℚ) < (mq : ℚ) := Nat.cast_pos.mpr hmq
  have hmq_ne : (mq : ℚ) ≠ 0 := ne_of_gt hmq_pos
  have hmul : (mq : ℚ) * ((m.weightE c.k : ℚ) + ((dq : ℚ) / (mq : ℚ)) * (m.weightH c.l : ℚ)) <
      (mq : ℚ) * ((c.E : ℚ) + ((dq : ℚ) / (mq : ℚ)) * (c.C : ℚ)) :=
    mul_lt_mul_of_pos_left hd hmq_pos
  have heq1 : (mq : ℚ) * ((m.weightE c.k : ℚ) + ((dq : ℚ) / (mq : ℚ)) * (m.weightH c.l : ℚ)) =
      (((mq : ℤ) * m.weightE c.k + (dq : ℤ) * m.weightH c.l : ℤ) : ℚ) := by
    field_simp [hmq_ne]; push_cast; ring
  have heq2 : (mq : ℚ) * ((c.E : ℚ) + ((dq : ℚ) / (mq : ℚ)) * (c.C : ℚ)) =
      (((mq : ℤ) * c.E + (dq : ℤ) * c.C : ℤ) : ℚ) := by
    field_simp [hmq_ne]; push_cast; ring
  rw [heq1, heq2] at hmul
  exact_mod_cast hmul

omit [CharZero K] in
/-- Local order lower bound at an ordinary point (neither pole nor mark on either side). -/
theorem ordinary_evalDiff_order_ge (I J : Finset K) (F G : InfinityPoleMap K)
    (P : AuxPoly K) (n : ℕ) (hP : P.evalDiff n F.map G.map (markedLogForm I F.map) (markedLogForm J G.map) ≠ 0)
    (hPoles : F.poles = G.poles) {a : K}
    (hap : a ∉ F.poles) (haF : a ∉ F.marks I) (haG : a ∉ G.marks J) :
    0 ≤ finiteOrder (P.evalDiff n F.map G.map (markedLogForm I F.map) (markedLogForm J G.map)) a := by
  have hag : a ∉ G.poles := hPoles ▸ hap
  rw [← jetOrder_iff_finiteOrder hP a 0]
  unfold AuxPoly.evalDiff
  rw [map_sum]
  apply jetOrder_sum
  intro m _
  simp only [map_mul, map_pow, localRatAlg_constant]
  have h1 := seriesConstant_order (P.coeff m)
  have h2 : jetOrder 0 ((localRatAlg a F.map) ^ m.u) := by
    simpa only [mul_zero] using jetOrder_pow (map_regular_outside_poles F hap) m.u
  have h3 : jetOrder 0 ((localRatAlg a G.map) ^ m.v) := by
    simpa only [mul_zero] using jetOrder_pow (map_regular_outside_poles G hag) m.v
  have h4 : jetOrder 0 ((localRatAlg a (markedLogForm I F.map)) ^ (n - m.s)) := by
    simpa only [mul_zero] using jetOrder_pow (markedLogForm_regular I F hap haF) (n - m.s)
  have h5 : jetOrder 0 ((localRatAlg a (markedLogForm J G.map)) ^ m.s) := by
    simpa only [mul_zero] using jetOrder_pow (markedLogForm_regular J G hag haG) m.s
  simpa only [add_zero] using jetOrder_mul (jetOrder_mul (jetOrder_mul (jetOrder_mul h1 h2) h3) h4) h5

private theorem markedLogForm_ge_neg_one (I : Finset K) (F : InfinityPoleMap K)
    {a : K} (hap : a ∉ F.poles) :
    jetOrder (-1) (localRatAlg a (markedLogForm I F.map)) := by
  by_cases ham : a ∈ F.marks I
  · obtain ⟨c, hc, hac⟩ := Finset.mem_biUnion.mp ham
    have hres := (markedLogForm_residue_of_fiber I F a c hc hac).1
    rwa [← localRatAlg_eq] at hres
  · exact jetOrder_mono (by omega) (markedLogForm_regular I F hap ham)

/-- Local order lower bound at an exclusive mark (or any non-pole point). -/
theorem exclusive_evalDiff_order_ge (I J : Finset K) (F G : InfinityPoleMap K)
    (P : AuxPoly K) (n : ℕ) (hs : ∀ m ∈ P.supp, m.s ≤ n)
    (hP : P.evalDiff n F.map G.map (markedLogForm I F.map) (markedLogForm J G.map) ≠ 0)
    (hPoles : F.poles = G.poles) {a : K} (hap : a ∉ F.poles) :
    -(n : ℤ) ≤ finiteOrder (P.evalDiff n F.map G.map (markedLogForm I F.map) (markedLogForm J G.map)) a := by
  have hag : a ∉ G.poles := hPoles ▸ hap
  rw [← jetOrder_iff_finiteOrder hP a (-(n : ℤ))]
  unfold AuxPoly.evalDiff
  rw [map_sum]
  apply jetOrder_sum
  intro m hm
  simp only [map_mul, map_pow, localRatAlg_constant]
  have h1 := seriesConstant_order (P.coeff m)
  have h2 : jetOrder 0 ((localRatAlg a F.map) ^ m.u) := by
    simpa only [mul_zero] using jetOrder_pow (map_regular_outside_poles F hap) m.u
  have h3 : jetOrder 0 ((localRatAlg a G.map) ^ m.v) := by
    simpa only [mul_zero] using jetOrder_pow (map_regular_outside_poles G hag) m.v
  have h4 := jetOrder_pow (markedLogForm_ge_neg_one I F hap) (n - m.s)
  have h5 := jetOrder_pow (markedLogForm_ge_neg_one J G hag) m.s
  have hord : 0 + 0 + 0 + ((n - m.s : ℕ) : ℤ) * (-1) + (m.s : ℤ) * (-1) = -(n : ℤ) := by
    have hsm := hs m hm; omega
  rw [← hord]
  exact jetOrder_mul (jetOrder_mul (jetOrder_mul (jetOrder_mul h1 h2) h3) h4) h5

/-- Local order lower bound at a shared mark `(i, j)` with actual multiplicities `(x, y)`.
Divides `(x, y)` by `gcd(x, y)` before applying the finite interpolation witness `hJets`. -/
theorem shared_evalDiff_order_ge (I J : Finset K) (F G : InfinityPoleMap K)
    (P : AuxPoly K) (n A B : ℕ) (hs : ∀ m ∈ P.supp, m.s ≤ n)
    (hP : P.evalDiff n F.map G.map (markedLogForm I F.map) (markedLogForm J G.map) ≠ 0)
    (hJets : ∀ i ∈ I, ∀ j ∈ J, ∀ r d x' y' : ℕ,
      0 < x' → 0 < y' → Nat.Coprime x' y' →
      let r₀ : K := ((y' : K) * ∏ t ∈ I.erase i, (i - t)) /
        ((x' : K) * ∏ t ∈ J.erase j, (j - t))
      (X - C r₀) ^ ((n : ℤ) - ((A + r : ℕ) : ℤ) * x' - ((B + d : ℕ) : ℤ) * y').toNat ∣
        P.taylorZ i j r d)
    {a i j : K} (hi : i ∈ I) (hj : j ∈ J)
    (haF : a ∈ F.fiberSet i) (haG : a ∈ G.fiberSet j) :
    let x := rootMultiplicity a (F.fiberPoly i)
    let y := rootMultiplicity a (G.fiberPoly j)
    (-((A : ℤ) * x + (B : ℤ) * y)) ≤
      finiteOrder (P.evalDiff n F.map G.map (markedLogForm I F.map) (markedLogForm J G.map)) a := by
  intro x y
  set ω := markedLogForm I F.map
  set θ := markedLogForm J G.map
  set R := θ / ω
  have hω_ne : ω ≠ 0 := markedLogForm_ne_zero I F
  have hω_res := markedLogForm_residue_of_fiber I F a i hi haF
  have hθ_res := markedLogForm_residue_of_fiber J G a j hj haG
  rw [← localRatAlg_eq] at hω_res hθ_res
  have hx_pos : 0 < x :=
    (rootMultiplicity_pos (F.fiberPoly_ne_zero i)).mpr
      ((mem_roots (F.fiberPoly_ne_zero i)).mp (Multiset.mem_toFinset.mp haF))
  have hy_pos : 0 < y :=
    (rootMultiplicity_pos (G.fiberPoly_ne_zero j)).mpr
      ((mem_roots (G.fiberPoly_ne_zero j)).mp (Multiset.mem_toFinset.mp haG))
  set Hi : K := ∏ t ∈ I.erase i, (i - t)
  set Lj : K := ∏ t ∈ J.erase j, (j - t)
  have hHi_ne : Hi ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t ht =>
    sub_ne_zero.mpr (Finset.mem_erase.mp ht).1.symm
  have hLj_ne : Lj ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t ht =>
    sub_ne_zero.mpr (Finset.mem_erase.mp ht).1.symm
  have hω_c : (localRatAlg a ω).coeff (-1) ≠ 0 := by
    rw [hω_res.2]
    exact div_ne_zero (by exact_mod_cast (ne_of_gt hx_pos)) hHi_ne
  have hθ_c : (localRatAlg a θ).coeff (-1) ≠ 0 := by
    rw [hθ_res.2]
    exact div_ne_zero (by exact_mod_cast (ne_of_gt hy_pos)) hLj_ne
  have hR_div := coeff_div_at_bound hθ_res.1 hω_res.1 hθ_c hω_c
  rw [sub_self] at hR_div
  have hR_eq : localRatAlg a R = localRatAlg a θ / localRatAlg a ω := by
    change localRatAlg a (θ / ω) = _
    rw [map_div₀]
  have hR_reg : jetOrder 0 (localRatAlg a R) := by rw [hR_eq]; exact hR_div.1
  set g := Nat.gcd x y
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx_pos
  set x' := x / g
  set y' := y / g
  have hx_eq : x = x' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left x y)).symm
  have hy_eq : y = y' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right x y)).symm
  have hx'_pos : 0 < x' :=
    Nat.div_pos (Nat.le_of_dvd hx_pos (Nat.gcd_dvd_left x y)) hg_pos
  have hy'_pos : 0 < y' :=
    Nat.div_pos (Nat.le_of_dvd hy_pos (Nat.gcd_dvd_right x y)) hg_pos
  have hcop : Nat.Coprime x' y' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hR_coeff : (localRatAlg a R).coeff 0 = ((y' : K) * Hi) / ((x' : K) * Lj) := by
    rw [hR_eq, hR_div.2, hθ_res.2, hω_res.2]
    have hxK : (x : K) = (x' : K) * (g : K) := by exact_mod_cast hx_eq
    have hyK : (y : K) = (y' : K) * (g : K) := by exact_mod_cast hy_eq
    have hgK : (g : K) ≠ 0 := by exact_mod_cast (ne_of_gt hg_pos)
    have hx'K : (x' : K) ≠ 0 := by exact_mod_cast (ne_of_gt hx'_pos)
    change ((y : K) / Lj) / ((x : K) / Hi) = ((y' : K) * Hi) / ((x' : K) * Lj)
    rw [hxK, hyK]
    field_simp [hHi_ne, hLj_ne, hgK, hx'K]
  have hFi_j : jetOrder (x : ℤ) (localRatAlg a (F.map - algebraMap K (RatFunc K) i)) := by
    have hb := fiber_finiteOrder F a i haF
    exact (jetOrder_iff_finiteOrder hb.1 a (x : ℤ)).mpr hb.2.ge
  have hGj_j : jetOrder (y : ℤ) (localRatAlg a (G.map - algebraMap K (RatFunc K) j)) := by
    have hb := fiber_finiteOrder G a j haG
    exact (jetOrder_iff_finiteOrder hb.1 a (y : ℤ)).mpr hb.2.ge
  set U := P.supp.sup Mono3.u
  set V := P.supp.sup Mono3.v
  have hU : ∀ m ∈ P.supp, m.u ≤ U := fun m hm => Finset.le_sup hm
  have hV : ∀ m ∈ P.supp, m.v ≤ V := fun m hm => Finset.le_sup hm
  have htaylor := P.local_evalRat_taylor a i j U V F.map G.map R hU hV
  have hP_val_j : jetOrder ((n : ℤ) - ((A : ℤ) * x + (B : ℤ) * y))
      (localRatAlg a (P.evalRat F.map G.map R)) := by
    rw [htaylor]
    apply jetOrder_sum
    intro r _
    apply jetOrder_sum
    intro d _
    have hZ := jetOrder_aeval_of_dvd hR_reg hR_coeff (hJets i hi j hj r d x' y' hx'_pos hy'_pos hcop)
    have hrx : jetOrder ((r : ℤ) * x) ((localRatAlg a (F.map - algebraMap K (RatFunc K) i)) ^ r) :=
      jetOrder_pow hFi_j r
    have hdy : jetOrder ((d : ℤ) * y) ((localRatAlg a (G.map - algebraMap K (RatFunc K) j)) ^ d) :=
      jetOrder_pow hGj_j d
    have hprod := jetOrder_mul (jetOrder_mul hrx hdy) hZ
    apply jetOrder_mono _ hprod
    have hgx : (x' : ℤ) ≤ (x : ℤ) := by
      have : x' ≤ x := by rw [hx_eq]; exact Nat.le_mul_of_pos_right x' hg_pos
      exact_mod_cast this
    have hgy : (y' : ℤ) ≤ (y : ℤ) := by
      have : y' ≤ y := by rw [hy_eq]; exact Nat.le_mul_of_pos_right y' hg_pos
      exact_mod_cast this
    have hAr : (0 : ℤ) ≤ ((A + r : ℕ) : ℤ) := Int.natCast_nonneg _
    have hBd : (0 : ℤ) ≤ ((B + d : ℕ) : ℤ) := Int.natCast_nonneg _
    have hmono1 : ((A + r : ℕ) : ℤ) * x' ≤ ((A + r : ℕ) : ℤ) * x :=
      mul_le_mul_of_nonneg_left hgx hAr
    have hmono2 : ((B + d : ℕ) : ℤ) * y' ≤ ((B + d : ℕ) : ℤ) * y :=
      mul_le_mul_of_nonneg_left hgy hBd
    have hbound : (n : ℤ) - ((A + r : ℕ) : ℤ) * x' - ((B + d : ℕ) : ℤ) * y' ≤
        (((n : ℤ) - ((A + r : ℕ) : ℤ) * x' - ((B + d : ℕ) : ℤ) * y').toNat : ℤ) :=
      Int.self_le_toNat _
    push_cast at hmono1 hmono2 hbound ⊢
    linarith
  rw [← jetOrder_iff_finiteOrder hP a (-((A : ℤ) * x + (B : ℤ) * y))]
  rw [P.evalDiff_eq_mul_evalRat n F.map G.map ω θ hω_ne hs, map_mul, map_pow]
  have hωn := jetOrder_pow hω_res.1 n
  have hmul := jetOrder_mul hωn hP_val_j
  apply jetOrder_mono _ hmul
  omega

/-- Exact order of `Ψ` at a finite common pole `q ∈ F.poles = G.poles`. -/
theorem commonPole_evalDiff_order (I J : Finset K) (F G : InfinityPoleMap K)
    (c : SlopeCase) (hk : c.k = I.card) (hl : c.l = J.card)
    (P : AuxPoly K) (m₀ : Mono3)
    (hm₀ : m₀ ∈ P.supp) (hc₀ : P.coeff m₀ = 1)
    (hw₀ : m₀.weightE c.k = c.E ∧ m₀.weightH c.l = c.C)
    (hs : ∀ m ∈ P.supp, m.s ≤ c.n)
    (hlow : ∀ m ∈ P.supp, m ≠ m₀ → IsLowerMono c m)
    {q : K} (hqF : q ∈ F.poles) (hqG : q ∈ G.poles)
    (hz : InSlopeCell c.left c.right
      ((rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ))) :
    let mq : ℕ := rootMultiplicity q F.map.denom
    let dq : ℕ := rootMultiplicity q G.map.denom
    P.evalDiff c.n F.map G.map (markedLogForm I F.map) (markedLogForm J G.map) ≠ 0 ∧
      finiteOrder (P.evalDiff c.n F.map G.map (markedLogForm I F.map) (markedLogForm J G.map)) q =
        (mq : ℤ) * (((c.k : ℤ) - 1) * c.n - c.E) - (dq : ℤ) * c.C - c.n := by
  intro mq dq
  have hmq_pos : 0 < mq :=
    (rootMultiplicity_pos F.map.denom_ne_zero).mpr
      ((mem_roots F.map.denom_ne_zero).mp (Multiset.mem_toFinset.mp hqF))
  have hdq_pos : 0 < dq :=
    (rootMultiplicity_pos G.map.denom_ne_zero).mpr
      ((mem_roots G.map.denom_ne_zero).mp (Multiset.mem_toFinset.mp hqG))
  have hF_pole : jetOrder (-(mq : ℤ)) (localRatAlg q F.map) ∧
      (localRatAlg q F.map).coeff (-(mq : ℤ)) ≠ 0 := by
    have hd_ev : F.map.denom.eval q = 0 :=
      (mem_roots F.map.denom_ne_zero).mp (Multiset.mem_toFinset.mp hqF)
    have hn_ev : F.map.num.eval q ≠ 0 := fun hn => F.not_both_eval_zero q hn hd_ev
    have ho : finiteOrder F.map q = -(mq : ℤ) := by
      unfold finiteOrder
      rw [rootMultiplicity_eq_zero (show ¬ F.map.num.IsRoot q from hn_ev)]; simp [mq]
    have hnz : localRatAlg q F.map ≠ 0 :=
      fun h => map_ne_zero F (localRatAlg_injective q (h.trans (map_zero _).symm))
    have hlo : (localRatAlg q F.map).order = -(mq : ℤ) := by
      rw [localRatAlg_eq, ratLocalSeries_order q F.map (map_ne_zero F), ho]
    exact ⟨jetOrder_of_order hlo.ge, by rw [← hlo]; exact (HahnSeries.coeff_order_eq_zero.not).2 hnz⟩
  have hG_pole : jetOrder (-(dq : ℤ)) (localRatAlg q G.map) ∧
      (localRatAlg q G.map).coeff (-(dq : ℤ)) ≠ 0 := by
    have hd_ev : G.map.denom.eval q = 0 :=
      (mem_roots G.map.denom_ne_zero).mp (Multiset.mem_toFinset.mp hqG)
    have hn_ev : G.map.num.eval q ≠ 0 := fun hn => G.not_both_eval_zero q hn hd_ev
    have ho : finiteOrder G.map q = -(dq : ℤ) := by
      unfold finiteOrder
      rw [rootMultiplicity_eq_zero (show ¬ G.map.num.IsRoot q from hn_ev)]; simp [dq]
    have hnz : localRatAlg q G.map ≠ 0 :=
      fun h => map_ne_zero G (localRatAlg_injective q (h.trans (map_zero _).symm))
    have hlo : (localRatAlg q G.map).order = -(dq : ℤ) := by
      rw [localRatAlg_eq, ratLocalSeries_order q G.map (map_ne_zero G), ho]
    exact ⟨jetOrder_of_order hlo.ge, by rw [← hlo]; exact (HahnSeries.coeff_order_eq_zero.not).2 hnz⟩
  have hω_pole := markedLogForm_at_pole I F hqF
  have hθ_pole := markedLogForm_at_pole J G hqG
  rw [← hk] at hω_pole
  rw [← hl] at hθ_pole
  let g (m : Mono3) : LS K :=
    localRatAlg q (algebraMap K (RatFunc K) (P.coeff m) *
      F.map ^ m.u * G.map ^ m.v * (markedLogForm I F.map) ^ (c.n - m.s) *
      (markedLogForm J G.map) ^ m.s)
  let ord (m : Mono3) : ℤ :=
    (mq : ℤ) * (((c.k : ℤ) - 1) * c.n - m.weightE c.k) - (dq : ℤ) * m.weightH c.l - c.n
  have hterm : ∀ m ∈ P.supp,
      jetOrder (ord m) (g m) ∧ (P.coeff m ≠ 0 → (g m).coeff (ord m) ≠ 0) := by
    intro m hm
    have hsm := hs m hm
    have heq_g : g m = seriesConstant (P.coeff m) * (localRatAlg q F.map) ^ m.u *
        (localRatAlg q G.map) ^ m.v * (localRatAlg q (markedLogForm I F.map)) ^ (c.n - m.s) *
        (localRatAlg q (markedLogForm J G.map)) ^ m.s := by
      simp only [g, map_mul, map_pow, localRatAlg_constant]
    rw [heq_g]
    have h1 := seriesConstant_order (P.coeff m)
    have h2 := jetOrder_pow hF_pole.1 m.u
    have h3 := jetOrder_pow hG_pole.1 m.v
    have h4 := jetOrder_pow hω_pole.1 (c.n - m.s)
    have h5 := jetOrder_pow hθ_pole.1 m.s
    have hsum : 0 + (m.u : ℤ) * -(mq : ℤ) + (m.v : ℤ) * -(dq : ℤ) +
        ((c.n - m.s : ℕ) : ℤ) * (((c.k : ℤ) - 1) * (mq : ℤ) - 1) +
        (m.s : ℤ) * (((c.l : ℤ) - 1) * (dq : ℤ) - 1) = ord m := by
      simp only [ord, Mono3.weightE, Mono3.weightH]
      have hsub : ((c.n - m.s : ℕ) : ℤ) = (c.n : ℤ) - (m.s : ℤ) := by omega
      rw [hsub]; ring
    have hj : jetOrder (ord m) (seriesConstant (P.coeff m) * (localRatAlg q F.map) ^ m.u *
        (localRatAlg q G.map) ^ m.v * (localRatAlg q (markedLogForm I F.map)) ^ (c.n - m.s) *
        (localRatAlg q (markedLogForm J G.map)) ^ m.s) := by
      rw [← hsum]
      exact jetOrder_mul (jetOrder_mul (jetOrder_mul (jetOrder_mul h1 h2) h3) h4) h5
    refine ⟨hj, fun hcm => ?_⟩
    rw [← hsum,
      coeff_mul_at_bound (jetOrder_mul (jetOrder_mul (jetOrder_mul h1 h2) h3) h4) h5,
      coeff_mul_at_bound (jetOrder_mul (jetOrder_mul h1 h2) h3) h4,
      coeff_mul_at_bound (jetOrder_mul h1 h2) h3,
      coeff_mul_at_bound h1 h2,
      seriesConstant_coeff,
      coeff_pow_at_bound hF_pole.1, coeff_pow_at_bound hG_pole.1,
      coeff_pow_at_bound hω_pole.1, coeff_pow_at_bound hθ_pole.1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hcm
      (pow_ne_zero _ hF_pole.2)) (pow_ne_zero _ hG_pole.2))
      (pow_ne_zero _ hω_pole.2)) (pow_ne_zero _ hθ_pole.2)
  have h0 := hterm m₀ hm₀
  have h0c : (g m₀).coeff (ord m₀) ≠ 0 := h0.2 (by rw [hc₀]; exact one_ne_zero)
  have hdom := coeff_sum_eq_of_strict P.supp g hm₀ h0.1 fun m hm hne => by
    have hineq := dominant_int_ineq (hlow m hm hne) hmq_pos hz
    have holt : ord m₀ + 1 ≤ ord m := by
      simp only [ord, hw₀.1, hw₀.2]; linarith [hineq]
    exact jetOrder_mono holt (hterm m hm).1
  have hsum_eq : localRatAlg q
      (P.evalDiff c.n F.map G.map (markedLogForm I F.map) (markedLogForm J G.map)) =
      ∑ m ∈ P.supp, g m := by
    unfold AuxPoly.evalDiff
    rw [map_sum]
  rw [← hsum_eq] at hdom
  have hres := finiteOrder_eq_of_local_coeff q hdom.1 (by rw [hdom.2]; exact h0c)
  refine ⟨hres.1, ?_⟩
  rw [hres.2]
  simp only [ord, hw₀.1, hw₀.2]

/-- Exact order of `Ψ` at infinity (which also certifies `Ψ ≠ 0` unconditionally). -/
theorem infinityPole_evalDiff_order (I J : Finset K) (F G : InfinityPoleMap K)
    (c : SlopeCase) (hk : c.k = I.card) (hl : c.l = J.card)
    (P : AuxPoly K) (m₀ : Mono3)
    (hm₀ : m₀ ∈ P.supp) (hc₀ : P.coeff m₀ = 1)
    (hw₀ : m₀.weightE c.k = c.E ∧ m₀.weightH c.l = c.C)
    (hs : ∀ m ∈ P.supp, m.s ≤ c.n)
    (hlow : ∀ m ∈ P.supp, m ≠ m₀ → IsLowerMono c m)
    (hz : InSlopeCell c.left c.right (((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ))) :
    let mInf : ℕ := F.M - F.Q
    let dInf : ℕ := G.M - G.Q
    P.evalDiff c.n F.map G.map (markedLogForm I F.map) (markedLogForm J G.map) ≠ 0 ∧
      infinityOrder (P.evalDiff c.n F.map G.map (markedLogForm I F.map) (markedLogForm J G.map)) =
        (mInf : ℤ) * (((c.k : ℤ) - 1) * c.n - c.E) - (dInf : ℤ) * c.C + c.n := by
  intro mInf dInf
  have hm_pos : 0 < mInf := by
    have hlt := F.degree_lt; change F.map.denom.natDegree < F.map.num.natDegree at hlt
    change 0 < F.map.num.natDegree - F.map.denom.natDegree; omega
  have hω_ne : markedLogForm I F.map ≠ 0 := markedLogForm_ne_zero I F
  have hθ_ne : markedLogForm J G.map ≠ 0 := markedLogForm_ne_zero J G
  have hF_inf : infinityOrder F.map = -(mInf : ℤ) := by
    unfold infinityOrder RatFunc.intDegree
    have hlt := F.degree_lt; change F.map.denom.natDegree < F.map.num.natDegree at hlt
    change -((F.map.num.natDegree : ℤ) - (F.map.denom.natDegree : ℤ)) =
      -((F.map.num.natDegree - F.map.denom.natDegree : ℕ) : ℤ)
    omega
  have hG_inf : infinityOrder G.map = -(dInf : ℤ) := by
    unfold infinityOrder RatFunc.intDegree
    have hlt := G.degree_lt; change G.map.denom.natDegree < G.map.num.natDegree at hlt
    change -((G.map.num.natDegree : ℤ) - (G.map.denom.natDegree : ℤ)) =
      -((G.map.num.natDegree - G.map.denom.natDegree : ℕ) : ℤ)
    omega
  have hω_inf : infinityOrder (markedLogForm I F.map) = ((c.k : ℤ) - 1) * (mInf : ℤ) + 1 := by
    have := infinityOrder_markedLogForm I F; rwa [← hk] at this
  have hθ_inf : infinityOrder (markedLogForm J G.map) = ((c.l : ℤ) - 1) * (dInf : ℤ) + 1 := by
    have := infinityOrder_markedLogForm J G; rwa [← hl] at this
  let g (m : Mono3) : RatFunc K :=
    algebraMap K (RatFunc K) (P.coeff m) *
      F.map ^ m.u * G.map ^ m.v * (markedLogForm I F.map) ^ (c.n - m.s) *
      (markedLogForm J G.map) ^ m.s
  let ord (m : Mono3) : ℤ :=
    (mInf : ℤ) * (((c.k : ℤ) - 1) * c.n - m.weightE c.k) - (dInf : ℤ) * m.weightH c.l + c.n
  have hg_ord : ∀ m ∈ P.supp, P.coeff m ≠ 0 → g m ≠ 0 ∧ infinityOrder (g m) = ord m := by
    intro m hm hcm
    have hsm := hs m hm
    have hc_ne : algebraMap K (RatFunc K) (P.coeff m) ≠ 0 :=
      (map_ne_zero_iff (algebraMap K (RatFunc K)) (RingHom.injective _)).mpr hcm
    have h1 := pow_ne_zero m.u (map_ne_zero F)
    have h2 := pow_ne_zero m.v (map_ne_zero G)
    have h3 := pow_ne_zero (c.n - m.s) hω_ne
    have h4 := pow_ne_zero m.s hθ_ne
    have hne : g m ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne h1) h2) h3) h4
    refine ⟨hne, ?_⟩
    simp only [g]
    rw [infinityOrder_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne h1) h2) h3) h4,
      infinityOrder_mul (mul_ne_zero (mul_ne_zero hc_ne h1) h2) h3,
      infinityOrder_mul (mul_ne_zero hc_ne h1) h2,
      infinityOrder_mul hc_ne h1,
      infinityOrder_pow (map_ne_zero F), infinityOrder_pow (map_ne_zero G),
      infinityOrder_pow hω_ne, infinityOrder_pow hθ_ne,
      hF_inf, hG_inf, hω_inf, hθ_inf]
    have hc_inf : infinityOrder (algebraMap K (RatFunc K) (P.coeff m)) = 0 := by
      unfold infinityOrder
      simp [RatFunc.algebraMap_eq_C, RatFunc.intDegree_C]
    rw [hc_inf]
    simp only [ord, Mono3.weightE, Mono3.weightH]
    have hsub : ((c.n - m.s : ℕ) : ℤ) = (c.n : ℤ) - (m.s : ℤ) := by omega
    rw [hsub]; ring
  have h0 := hg_ord m₀ hm₀ (by rw [hc₀]; exact one_ne_zero)
  have hdom := infinityOrder_sum_dominant P.supp g hm₀ h0.1 fun m hm hne => by
    by_cases hcm : P.coeff m = 0
    · left; simp [g, hcm]
    · right
      have hm_ord := hg_ord m hm hcm
      refine ⟨hm_ord.1, ?_⟩
      rw [h0.2, hm_ord.2]
      have hineq := dominant_int_ineq (hlow m hm hne) hm_pos hz
      simp only [ord, hw₀.1, hw₀.2]; linarith [hineq]
  refine ⟨hdom.1, ?_⟩
  change infinityOrder (∑ m ∈ P.supp, g m) = _
  rw [hdom.2, h0.2]
  simp only [ord, hw₀.1, hw₀.2]

end LocalOrdersOfPsi

end
end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.jetOrder_aeval_of_dvd
#print axioms Conjectures.Erdos.P931.AuxPoly.local_evalRat_taylor
#print axioms Conjectures.Erdos.P931.markedLogForm_regular
#print axioms Conjectures.Erdos.P931.markedLogForm_at_pole
#print axioms Conjectures.Erdos.P931.wronskian_natDegree_eq
#print axioms Conjectures.Erdos.P931.infinityOrder_markedLogForm
#print axioms Conjectures.Erdos.P931.ordinary_evalDiff_order_ge
#print axioms Conjectures.Erdos.P931.exclusive_evalDiff_order_ge
#print axioms Conjectures.Erdos.P931.shared_evalDiff_order_ge
#print axioms Conjectures.Erdos.P931.commonPole_evalDiff_order
#print axioms Conjectures.Erdos.P931.infinityPole_evalDiff_order

