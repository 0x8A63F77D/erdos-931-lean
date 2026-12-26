module
public import Conjectures.Erdos.P931.IntegerProjectiveBridge
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Actual rational leading ratio and homogeneous projective test input

Integer-jet-projective.md §§1–3: the same actual top-weight ratio
from the common single pole gives a primitive numerator/denominator.
We retain the pre-reduction exponent bounds, and prove the algebraic
homogenization and reduction implication, including the possibility
that one primitive coordinate reduces to zero.

The coefficients in this module are integers: the later full-row-rank
kernel-lifting argument may clear the rational denominator using a
factor prime to p (for example the minor determinant). Neither
modular lifting nor actual tied-order vanishing is postulated here.
The final statement is the conditional reduction implication for
each exact zero of the actual tied leading expression.
-/
namespace Conjectures.Erdos.P931.IntegerProjectiveLeadingTest
open Polynomial ProjectiveTransport IntegerProjectiveBridge
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K]

/-- The denominator of a reduced rational is genuine and positive;
this is the equality with its characteristic-zero image. -/
theorem rat_cast_primitive_fraction [CharZero K] (q : ℚ) :
    algebraMap ℚ K q=(q.num:K)/(q.den:K) := by
  calc
    _ = algebraMap ℚ K ((q.num:ℚ)/(q.den:ℚ)) :=
      congrArg (algebraMap ℚ K) (Rat.num_div_den q).symm
    _ = _ := by rw [map_div₀,map_intCast,map_natCast]

/-- Bezout for the actual reduced numerator and denominator implies
that their simultaneous reduction is never (0,0). No requirement
that either particular coordinate be nonzero modulo p. -/
theorem reduced_pair_mod_nonzero (q : ℚ) (p : ℕ) [Fact p.Prime] :
    (q.num:ZMod p)≠0 ∨ (q.den:ZMod p)≠0 := by
  by_contra h
  have ha : (q.num:ZMod p)=0 := by
    by_contra hn
    exact h (Or.inl hn)
  have hb : (q.den:ZMod p)=0 := by
    by_contra hn
    exact h (Or.inr hn)
  have hg : Int.gcd q.num (q.den:ℤ)=1 := by
    change Nat.gcd q.num.natAbs (Int.natAbs (q.den:ℤ))=1
    simpa using q.reduced.gcd_eq_one
  have hbez : (1:ℤ)=q.num*Int.gcdA q.num (q.den:ℤ)+
      (q.den:ℤ)*Int.gcdB q.num (q.den:ℤ) := by
    simpa only [hg,Nat.cast_one] using Int.gcd_eq_gcd_ab q.num (q.den:ℤ)
  have hm := congrArg (fun z : ℤ => (z:ZMod p)) hbez
  simp only [Int.cast_one,Int.cast_add,Int.cast_mul,Int.cast_natCast,ha,hb,
    zero_mul,add_zero] at hm
  exact one_ne_zero hm

/-- The true signed exponent h of the leading ratio attached to
the column X^u Y^v Z^s. -/
def lateExponent (l v s : ℕ) : ℤ := (v:ℤ)-((l:ℤ)-1)*(s:ℤ)

def columnWeight (k l d u v s : ℕ) : ℤ :=
  (u:ℤ)+(d:ℤ)*(v:ℤ)+((k:ℤ)-1-((l:ℤ)-1)*(d:ℤ))*(s:ℤ)

variable {ι : Type*}

/-- Select the columns of the *actual* specified highest weight.
In particular exponent bounds are based on this support before
reducing any of the coefficients. -/
def topIndices (S : Finset ι) (k l d : ℕ) (u v s : ι→ℕ) (W : ℤ) : Finset ι :=
  S.filter fun i => columnWeight k l d (u i) (v i) (s i)=W

/-- The exact characteristic-zero tied leading expression
Σ coeffs_i d^{s_i} c^{h_i}, using signed exponents. -/
def tiedTop (S : Finset ι) (l d : ℕ) (v s : ι→ℕ) (coeffs : ι→ℤ) (c : K) : K :=
  ∑ i∈S,(coeffs i:K)*(d:K)^(s i)*c^(lateExponent l (v i) (s i))

/-- The homogeneous polynomial of the source, evaluated over any
commutative ring at U,V. The nonnegative exponents use the same
fixed lo,hi both before and after reduction. -/
def homogeneousTop {R : Type*} [CommRing R] (S : Finset ι)
    (l d : ℕ) (v s : ι→ℕ) (coeffs : ι→ℤ) (lo hi : ℤ) (U V : R) : R :=
  ∑ i∈S,(coeffs i:R)*(d:R)^(s i)*
    U^((lateExponent l (v i) (s i)-lo).toNat)*
    V^((hi-lateExponent l (v i) (s i)).toNat)

/-- Exact coefficient-ring transport, with the fixed original exponent
range, from integer homogeneous values. -/
theorem homogeneousTop_intCast {R : Type*} [CommRing R] (S : Finset ι)
    (l d : ℕ) (v s : ι→ℕ) (coeffs : ι→ℤ) (lo hi a b : ℤ) :
    (homogeneousTop (R:=ℤ) S l d v s coeffs lo hi a b:R)=
      homogeneousTop S l d v s coeffs lo hi (a:R) (b:R) := by
  simp [homogeneousTop,Int.cast_sum]

/-- Actual homogenization identity. Multiplying the tied Laurent
expression by b^(hi-lo) c^(-lo) clears all signed exponents. No
noncancellation assumption on several equal-weight terms. -/
theorem homogeneousTop_scale (S : Finset ι) (l d : ℕ)
    (v s : ι→ℕ) (coeffs : ι→ℤ) (lo hi : ℤ) (a b c : K)
    (hc : c≠0) (hab : a=c*b)
    (hbds : ∀ i∈S,lo≤lateExponent l (v i) (s i) ∧
      lateExponent l (v i) (s i)≤hi) :
    homogeneousTop S l d v s coeffs lo hi a b =
      b^((hi-lo).toNat)*c^(-lo)*tiedTop S l d v s coeffs c := by
  unfold homogeneousTop tiedTop
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hiS
  let h := lateExponent l (v i) (s i)
  have hlow : lo≤h := (hbds i hiS).1
  have hhigh : h≤hi := (hbds i hiS).2
  have hcast : ((h-lo).toNat:ℤ)=h-lo :=
    Int.toNat_of_nonneg (sub_nonneg.mpr hlow)
  have hadd : (h-lo).toNat+(hi-h).toNat=(hi-lo).toNat := by omega
  have hcPow : c^(h-lo).toNat=c^h*c^(-lo) := by
    rw [← zpow_natCast,hcast,sub_eq_add_neg,zpow_add₀ hc]
  change (coeffs i:K)*(d:K)^(s i)*a^(h-lo).toNat*b^(hi-h).toNat =
    b^(hi-lo).toNat*c^(-lo)*((coeffs i:K)*(d:K)^(s i)*c^h)
  calc
    _ = (coeffs i:K)*(d:K)^(s i)*c^(h-lo).toNat*b^((h-lo).toNat+(hi-h).toNat) := by
      rw [hab,mul_pow,pow_add]
      ring
    _ = _ := by rw [hadd,hcPow]; ring

/-- Characteristic-zero tied sum vanishes precisely when the integer
homogeneous value at the primitive fraction is zero. Coprimeness is
not needed for this equivalence, only both coordinates nonzero. -/
theorem tiedTop_zero_iff_homogeneous [CharZero K]
    (S : Finset ι) (l d : ℕ) (v s : ι→ℕ) (coeffs : ι→ℤ) (lo hi : ℤ)
    (a : ℤ) (b : ℕ) (c : K) (ha : a≠0) (hb : b≠0)
    (hfrac : (a:K)/(b:K)=c)
    (hbds : ∀ i∈S,lo≤lateExponent l (v i) (s i) ∧
      lateExponent l (v i) (s i)≤hi) :
    tiedTop S l d v s coeffs c=0 ↔ homogeneousTop (R:=ℤ) S l d v s coeffs lo hi a (b:ℤ)=0 := by
  have haK : (a:K)≠0 := Int.cast_ne_zero.mpr ha
  have hbK : (b:K)≠0 := Nat.cast_ne_zero.mpr hb
  have hc : c≠0 := by
    rw [← hfrac]
    exact div_ne_zero haK hbK
  have hab : (a:K)=c*(b:K) := (div_eq_iff hbK).mp hfrac
  have hE := homogeneousTop_scale S l d v s coeffs lo hi (a:K) (b:K) c hc hab hbds
  have hEq : (homogeneousTop (R:=ℤ) S l d v s coeffs lo hi a (b:ℤ):K)=
      (b:K)^((hi-lo).toNat)*c^(-lo)*tiedTop S l d v s coeffs c := by
    rw [homogeneousTop_intCast,Int.cast_natCast,hE]
  have hs : (b:K)^((hi-lo).toNat)*c^(-lo)≠0 :=
    mul_ne_zero (pow_ne_zero _ hbK) (zpow_ne_zero _ hc)
  constructor
  · intro h
    have hK : (homogeneousTop (R:=ℤ) S l d v s coeffs lo hi a (b:ℤ):K)=(0:ℤ) := by
      rw [hEq,h,mul_zero,Int.cast_zero]
    exact Int.cast_injective hK
  · intro h
    have hK := congrArg (fun z : ℤ => (z:K)) h
    rw [hEq,Int.cast_zero] at hK
    exact (mul_eq_zero.mp hK).resolve_left hs

/-- Integer homogeneous values equal to zero reduce to zero over the
entire projective residue line, with the same exponents. -/
theorem homogeneousTop_zero_mod (S : Finset ι) (l d : ℕ)
    (v s : ι→ℕ) (coeffs : ι→ℤ) (lo hi a b : ℤ) (p : ℕ)
    (h : homogeneousTop (R:=ℤ) S l d v s coeffs lo hi a b=0) :
    homogeneousTop S l d v s coeffs lo hi (a:ZMod p) (b:ZMod p)=0 := by
  have h' := congrArg (fun z : ℤ => (z:ZMod p)) h
  simpa only [homogeneousTop_intCast,Int.cast_zero] using h'

section Actual

variable [DecidableEq K] [IsAlgClosed K]

/-- The genuine leading ratio read from the reduced numerators in
the actual pole-adapted chart. -/
def normalizedLeadingRatio (f g : RatFunc K) (base : Point K) (d : ℕ) : K :=
  (parameterChange base g).num.leadingCoeff /
    (parameterChange base f).num.leadingCoeff^d

variable [CharZero K]

/-- Actual normalized single-pole geometry gives one primitive
projective residue pair, common to **all** exact tied sums on the
chosen highest-weight support. Integer coefficients may arise by
clearing denominators of a genuine rational kernel vector. The
assertion does not assume a tied-sum zero; it proves exactly the
implication needed when the differential divisor criterion supplies
that zero. -/
theorem actual_projective_top_test_input
    (f g : RatFunc K) (base : Point K) (I J : Finset ℤ)
    (k l d p : ℕ) [Fact p.Prime]
    (hf : ∀ c : K, f≠RatFunc.C c) (hg : ∀ c : K,g≠RatFunc.C c)
    (hpf : pPoles f={base}) (hpg : pPoles g={base})
    (hd : 0<d) (hdeg : pDegree g=(d:ℤ)*pDegree f)
    (hsize : d+1<I.card)
    (hbad : (pMarks f (I.image fun i : ℤ => (i:K)) \
      pMarks g (J.image fun j : ℤ => (j:K))).card≤1)
    (S : Finset ι) (u v s : ι→ℕ) (W lo hi : ℤ)
    (hbds : ∀ i∈topIndices S k l d u v s W,
      lo≤lateExponent l (v i) (s i) ∧ lateExponent l (v i) (s i)≤hi) :
    ∃ a : ℤ,∃ b : ℕ, a≠0 ∧ 0<b ∧ Nat.Coprime a.natAbs b ∧
      (a:K)/(b:K)=normalizedLeadingRatio f g base d ∧
      ((a:ZMod p)≠0 ∨ (b:ZMod p)≠0) ∧
      ∀ coeffs : ι→ℤ,
        (tiedTop (topIndices S k l d u v s W) l d v s coeffs
            (normalizedLeadingRatio f g base d)=0 ↔
          homogeneousTop (R:=ℤ) (topIndices S k l d u v s W) l d v s coeffs lo hi a (b:ℤ)=0) ∧
        (tiedTop (topIndices S k l d u v s W) l d v s coeffs
            (normalizedLeadingRatio f g base d)=0 →
          homogeneousTop (topIndices S k l d u v s W) l d v s coeffs lo hi
            (a:ZMod p) (b:ZMod p)=0) := by
  obtain ⟨q,hq,hqc⟩ :=
    rational_leading_ratio_projective f g base I J d hf hg hpf hpg hd hdeg hsize hbad
  have hfrac : (q.num:K)/(q.den:K)=normalizedLeadingRatio f g base d :=
    (rat_cast_primitive_fraction q).symm.trans hqc
  refine ⟨q.num,q.den,Rat.num_ne_zero.mpr hq,q.den_pos,q.reduced,hfrac,
    reduced_pair_mod_nonzero q p,?_⟩
  intro coeffs
  have he := tiedTop_zero_iff_homogeneous (topIndices S k l d u v s W) l d v s coeffs lo hi
    q.num q.den (normalizedLeadingRatio f g base d)
    (Rat.num_ne_zero.mpr hq) q.den_ne_zero hfrac hbds
  refine ⟨he,?_⟩
  intro h
  simpa only [Int.cast_natCast] using
    homogeneousTop_zero_mod (topIndices S k l d u v s W) l d v s coeffs lo hi
      q.num (q.den:ℤ) p (he.mp h)

end Actual
end
end Conjectures.Erdos.P931.IntegerProjectiveLeadingTest

#print axioms Conjectures.Erdos.P931.IntegerProjectiveLeadingTest.rat_cast_primitive_fraction
#print axioms Conjectures.Erdos.P931.IntegerProjectiveLeadingTest.reduced_pair_mod_nonzero
#print axioms Conjectures.Erdos.P931.IntegerProjectiveLeadingTest.homogeneousTop_intCast
#print axioms Conjectures.Erdos.P931.IntegerProjectiveLeadingTest.homogeneousTop_scale
#print axioms Conjectures.Erdos.P931.IntegerProjectiveLeadingTest.tiedTop_zero_iff_homogeneous
#print axioms Conjectures.Erdos.P931.IntegerProjectiveLeadingTest.homogeneousTop_zero_mod
#print axioms Conjectures.Erdos.P931.IntegerProjectiveLeadingTest.actual_projective_top_test_input
