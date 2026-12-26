module
public import Erdos931.Geometry.Projective.SeriesPoleLeading
public import Erdos931.Foundations.SeriesSharedJets
public import Erdos931.Foundations.SeriesExclusiveOrders

@[expose] public section

/-!
# Actual third-jet pole weights

The order/leading coefficient pairs below are predicates on genuine
Laurent series. All logarithmic jets and the auxiliary differential use
the same series definitions as the finite and exclusive-point proofs.
No formal principal monomial is assumed to describe the actual series:
that is proved by the product, quotient and differentiation rules.
-/
namespace Conjectures.Erdos.P931
noncomputable section
open scoped LaurentSeries
variable {K : Type*} [Field K]

def PoleLead (r : ℤ) (c : K) (s : LS K) : Prop :=
  jetOrder r s ∧ s.coeff r = c

theorem poleLead_mul {r s : ℤ} {a b : K} {f g : LS K}
    (hf : PoleLead r a f) (hg : PoleLead s b g) :
    PoleLead (r+s) (a*b) (f*g) := by
  exact ⟨jetOrder_mul hf.1 hg.1, by rw [coeff_mul_at_bound hf.1 hg.1, hf.2, hg.2]⟩

theorem poleLead_pow {r : ℤ} {a : K} {f : LS K}
    (hf : PoleLead r a f) (k : ℕ) :
    PoleLead ((k : ℤ)*r) (a^k) (f^k) := by
  have h := polePowLeading f hf.1 k
  exact ⟨h.1, by rw [h.2, hf.2]⟩

theorem poleLead_div {r s : ℤ} {a b : K} {f g : LS K}
    (hf : PoleLead r a f) (hg : PoleLead s b g) (ha : a ≠ 0) (hb : b ≠ 0) :
    PoleLead (r-s) (a/b) (f/g) := by
  have h := coeff_div_at_bound hf.1 hg.1
    (show f.coeff r ≠ 0 by rw [hf.2]; exact ha)
    (show g.coeff s ≠ 0 by rw [hg.2]; exact hb)
  exact ⟨h.1, by rw [h.2, hf.2, hg.2]⟩

theorem poleLead_euler [CharZero K] {r s : ℤ} {a b : K} {f h : LS K}
    (hf : PoleLead r a f) (hh : PoleLead s b h)
    (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0) :
    PoleLead (s-1-r) ((s:K)*b/a) (seriesD f h) := by
  have he := poleEulerLeading hf.1
    (show f.coeff r ≠ 0 by rw [hf.2]; exact ha) hh.1
    (show h.coeff s ≠ 0 by rw [hh.2]; exact hb) hs
  exact ⟨he.1, by rw [seriesD, he.2, hh.2, hf.2]⟩

theorem poleLead_sub {r : ℤ} {a b : K} {f g : LS K}
    (hf : PoleLead r a f) (hg : PoleLead r b g) :
    PoleLead r (a-b) (f-g) := by
  exact ⟨jetOrder_sub hf.1 hg.1, by rw [HahnSeries.coeff_sub, hf.2, hg.2]⟩

theorem poleLead_sub_left {r s : ℤ} {a b : K} {f g : LS K}
    (hf : PoleLead r a f) (hg : PoleLead s b g) (h : r<s) :
    PoleLead r a (f-g) := by
  exact ⟨jetOrder_sub hf.1 (fun j hj => hg.1 j (hj.trans h)),
    by rw [HahnSeries.coeff_sub, hf.2, hg.1 _ h, sub_zero]⟩

theorem poleLead_sub_right {r s : ℤ} {a b : K} {f g : LS K}
    (hf : PoleLead r a f) (hg : PoleLead s b g) (h : s<r) :
    PoleLead s (-b) (f-g) := by
  exact ⟨jetOrder_sub (fun j hj => hf.1 j (hj.trans h)) hg.1,
    by rw [HahnSeries.coeff_sub, hf.1 _ h, hg.2, zero_sub]⟩

theorem poleLead_const (a : K) : PoleLead 0 a (seriesConstant a) :=
  ⟨seriesConstant_order a, seriesConstant_coeff a⟩

theorem poleLead_one : PoleLead 0 (1:K) (1:LS K) := by
  refine ⟨Exclusive.one, ?_⟩
  simp [HahnSeries.coeff_one]

theorem poleLead_three : PoleLead 0 (3:K) (3:LS K) := by
  have h := poleLead_const (3:K)
  rw [seriesConstant_eq_C, map_ofNat] at h
  exact h

/-- Comparison of the two exact presentations already used by the
shared-point proof and by the ordinary/exclusive proof. -/
theorem exclusiveS_eq (f g : LS K) : Exclusive.S f g = seriesS f g := by
  unfold Exclusive.S seriesS seriesD
  change (1/f) * LaurentSeries.derivative K (seriesR f g) =
    LaurentSeries.derivative K (seriesR f g) / f
  rw [one_div, div_eq_mul_inv, mul_comm]

theorem exclusiveT_eq (f g : LS K) : Exclusive.T f g = seriesT f g := by
  unfold Exclusive.T seriesT seriesD
  rw [exclusiveS_eq, one_div, div_eq_mul_inv, mul_comm]

theorem exclusiveU_eq (f g : LS K) : Exclusive.U f g = seriesU f g := by
  simp only [Exclusive.U, seriesU, exclusiveS_eq, exclusiveT_eq, Exclusive.R, seriesR]

/-- At pole orders m<n<3m/2 the true jets have the four stated
principal coefficients. Input coefficients come from poleLogLeading,
rather than an independent leading-term symbol. -/
theorem thirdPoleJets [CharZero K] {f g : LS K} {m n : ℤ} {a b : K}
    (hm : 0 < m) (hmn : m < n) (h3 : 2*n < 3*m)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : PoleLead (2*m-1) (-(m:K)/a^2) f)
    (hg : PoleLead (2*n-1) (-(n:K)/b^2) g) :
    let z : K := (n:K)/(m:K)
    PoleLead (2*n-2*m) (z*a^2/b^2) (seriesR f g) ∧
    PoleLead (2*n-4*m) (z*(2-2*z)*a^4/b^2) (seriesS f g) ∧
    PoleLead (2*n-6*m) (z*(2-2*z)*(4-2*z)*a^6/b^2) (seriesT f g) ∧
    PoleLead (4*n-8*m) (z^2*(2-2*z)*(4*z-2)*a^8/b^4) (seriesU f g) := by
  let z : K := (n:K)/(m:K)
  have hmK : (m:K) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  have hnK : (n:K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hfc : -(m:K)/a^2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hmK) (pow_ne_zero _ ha)
  have hgc : -(n:K)/b^2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hnK) (pow_ne_zero _ hb)
  have hrcoef : (-(n:K)/b^2)/(-(m:K)/a^2) = z*a^2/b^2 := by
    dsimp [z]
    field_simp [ha, hb, hmK]
  have hR : PoleLead (2*n-2*m) (z*a^2/b^2) (seriesR f g) := by
    have h := poleLead_div hg hf hgc hfc
    rw [show (2*n-1)-(2*m-1) = 2*n-2*m by ring, hrcoef] at h
    exact h
  have hRc : z*a^2/b^2 ≠ 0 := by
    rw [← hrcoef]
    exact div_ne_zero hgc hfc
  have hscoef : ((2*n-2*m:ℤ):K)*(z*a^2/b^2)/(-(m:K)/a^2) =
      z*(2-2*z)*a^4/b^2 := by
    push_cast
    dsimp [z]
    field_simp [ha, hb, hmK]; ring
  have hS : PoleLead (2*n-4*m) (z*(2-2*z)*a^4/b^2) (seriesS f g) := by
    have h := poleLead_euler hf hR hfc hRc (by omega : 2*n-2*m ≠ 0)
    rw [show (2*n-2*m)-1-(2*m-1) = 2*n-4*m by ring, hscoef] at h
    exact h
  have hSc : z*(2-2*z)*a^4/b^2 ≠ 0 := by
    rw [← hscoef]
    exact div_ne_zero (mul_ne_zero (by exact_mod_cast (show 2*n-2*m ≠ 0 by omega)) hRc) hfc
  have htcoef : ((2*n-4*m:ℤ):K)*(z*(2-2*z)*a^4/b^2)/(-(m:K)/a^2) =
      z*(2-2*z)*(4-2*z)*a^6/b^2 := by
    push_cast
    dsimp [z]
    field_simp [ha, hb, hmK]; ring
  have hT : PoleLead (2*n-6*m) (z*(2-2*z)*(4-2*z)*a^6/b^2) (seriesT f g) := by
    have h := poleLead_euler hf hS hfc hSc (by omega : 2*n-4*m ≠ 0)
    rw [show (2*n-4*m)-1-(2*m-1) = 2*n-6*m by ring, htcoef] at h
    exact h
  have hRT := poleLead_mul hR hT
  have hSS := poleLead_mul (poleLead_three (K:=K)) (poleLead_pow hS 2)
  rw [show (2*n-2*m)+(2*n-6*m) = 4*n-8*m by ring] at hRT
  norm_num only [Nat.cast_ofNat] at hSS
  rw [show 0+(2:ℤ)*(2*n-4*m) = 4*n-8*m by ring] at hSS
  have hU := poleLead_sub hRT hSS
  have hucoef :
      (z*a^2/b^2)*(z*(2-2*z)*(4-2*z)*a^6/b^2) -
          3*(z*(2-2*z)*a^4/b^2)^2 =
      z^2*(2-2*z)*(4*z-2)*a^8/b^4 := by
    field_simp [hb]; ring
  rw [hucoef] at hU
  exact ⟨hR,hS,hT,hU⟩

/-- The same principal terms, using the exact jet expressions in
Exclusive.term. This is just a bridge between definitions. -/
theorem thirdExclusivePoleJets [CharZero K] {f g : LS K} {m n : ℤ} {a b : K}
    (hm : 0 < m) (hmn : m < n) (h3 : 2*n < 3*m)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : PoleLead (2*m-1) (-(m:K)/a^2) f)
    (hg : PoleLead (2*n-1) (-(n:K)/b^2) g) :
    let z : K := (n:K)/(m:K)
    PoleLead (2*n-2*m) (z*a^2/b^2) (Exclusive.R f g) ∧
    PoleLead (2*n-4*m) (z*(2-2*z)*a^4/b^2) (Exclusive.S f g) ∧
    PoleLead (2*n-6*m) (z*(2-2*z)*(4-2*z)*a^6/b^2) (Exclusive.T f g) ∧
    PoleLead (4*n-8*m) (z^2*(2-2*z)*(4*z-2)*a^8/b^4) (Exclusive.U f g) := by
  rw [exclusiveS_eq, exclusiveT_eq, exclusiveU_eq]
  exact thirdPoleJets hm hmn h3 ha hb hf hg

/-- Exact exponent of the early coordinate in a principal column. -/
def poleColumnE (c : Exclusive.Column) : ℤ :=
  2*(c.a:ℤ)+2*(c.k:ℤ)+4*(c.l:ℤ)+6*(c.m:ℤ)+8*(c.u:ℤ)

/-- Signed exponent of the late coordinate in a principal column. -/
def poleColumnF (c : Exclusive.Column) : ℤ :=
  2*(c.b:ℤ)-2*(c.k:ℤ)-2*(c.l:ℤ)-2*(c.m:ℤ)-4*(c.u:ℤ)

def poleColumnQ (c : Exclusive.Column) (z : K) : K :=
  z^(c.k+c.l+c.m+2*c.u)*(2-2*z)^(c.l+c.m+c.u)*(4-2*z)^c.m*(4*z-2)^c.u

/-- The actual Laurent expansion of each monomial. The exponent pair
and the polynomial in the slope are derived from the four jets, so
the later finite matrix groups refer to these genuine principal terms. -/
theorem thirdPoleMonomial [CharZero K] {f g x y : LS K} {m n : ℤ} {a b : K}
    (hm : 0 < m) (hmn : m < n) (h3 : 2*n < 3*m) (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : PoleLead (-m) a x) (hy : PoleLead (-n) b y)
    (hf : PoleLead (2*m-1) (-(m:K)/a^2) f)
    (hg : PoleLead (2*n-1) (-(n:K)/b^2) g) (c : Exclusive.Column) :
    PoleLead (-m*poleColumnE c-n*poleColumnF c)
      (poleColumnQ c ((n:K)/(m:K))*a^(poleColumnE c)*b^(poleColumnF c))
      (Exclusive.term x y f g c) := by
  let z : K := (n:K)/(m:K)
  obtain ⟨hR,hS,hT,hU⟩ := thirdExclusivePoleJets hm hmn h3 ha hb hf hg
  have h := poleLead_mul
    (poleLead_mul (poleLead_mul (poleLead_mul (poleLead_mul
      (poleLead_pow hx (2*c.a)) (poleLead_pow hy (2*c.b)))
      (poleLead_pow hR c.k)) (poleLead_pow hS c.l))
      (poleLead_pow hT c.m)) (poleLead_pow hU c.u)
  have ho :
      ((2*c.a:ℕ):ℤ)*(-m)+((2*c.b:ℕ):ℤ)*(-n)+(c.k:ℤ)*(2*n-2*m)+
        (c.l:ℤ)*(2*n-4*m)+(c.m:ℤ)*(2*n-6*m)+(c.u:ℤ)*(4*n-8*m) =
      -m*poleColumnE c-n*poleColumnF c := by
    unfold poleColumnE poleColumnF
    push_cast
    ring
  rw [ho] at h
  have he : poleColumnE c =
      ((2*c.a + 2*c.k + 4*c.l + 6*c.m + 8*c.u : ℕ):ℤ) := by
    unfold poleColumnE
    push_cast
    ring
  have hff : poleColumnF c =
      ((2*c.b:ℕ):ℤ) - ((2*c.k+2*c.l+2*c.m+4*c.u:ℕ):ℤ) := by
    unfold poleColumnF
    push_cast
    ring
  have hc :
      a^(2*c.a)*b^(2*c.b)*(z*a^2/b^2)^c.k*(z*(2-2*z)*a^4/b^2)^c.l*
        (z*(2-2*z)*(4-2*z)*a^6/b^2)^c.m*
        (z^2*(2-2*z)*(4*z-2)*a^8/b^4)^c.u =
      poleColumnQ c z * a^(poleColumnE c)*b^(poleColumnF c) := by
    rw [he, hff, zpow_natCast, zpow_sub₀ hb, zpow_natCast, zpow_natCast]
    unfold poleColumnQ
    have hinv : ∀ x y : K, (x*y)⁻¹ = x⁻¹*y⁻¹ := by
      intro x y
      by_cases hx0 : x = 0
      · simp [hx0]
      by_cases hy0 : y = 0
      · simp [hy0]
      field_simp
    simp only [div_eq_mul_inv, mul_pow, inv_pow, pow_add, pow_mul, hinv]
    ring
  change PoleLead (-m*poleColumnE c-n*poleColumnF c)
    (poleColumnQ c z*a^(poleColumnE c)*b^(poleColumnF c))
    (Exclusive.term x y f g c)
  rw [← hc]
  exact h

/-- Leading term of the complete explicit 21-fold prefactor and of
the auxiliary polynomial product. This applies once the actual
grouped Laurent expansion of P has been certified. -/
theorem thirdPsiPole [CharZero K] {x y f g p : LS K} {m n : ℤ} {a b q : K}
    (hm : 0 < m) (hmn : m < n) (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : PoleLead (-m) a x) (hy : PoleLead (-n) b y)
    (hf : PoleLead (2*m-1) (-(m:K)/a^2) f)
    (hg : PoleLead (2*n-1) (-(n:K)/b^2) g)
    (hp : PoleLead (-26*m+10*n) (q*a^26/b^10) p) :
    PoleLead (-21) ((-(m:K))^21*q) (Exclusive.psi x y f g p) := by
  have hX := poleLead_sub_left (poleLead_pow hx 2) (poleLead_one (K:=K)) (by omega)
  have hY := poleLead_sub_left (poleLead_pow hy 2) (poleLead_one (K:=K)) (by omega)
  have hroot := poleLead_mul (poleLead_mul (poleLead_mul
    (poleLead_pow hx 6) (poleLead_pow hX 5)) (poleLead_pow hy 4)) (poleLead_pow hY 3)
  have hdf := poleLead_sub_right hg hf (by omega)
  have h := poleLead_mul (poleLead_mul (poleLead_mul
    (poleLead_pow hf 19) (poleLead_pow hdf 2)) hroot) hp
  have he : (19:ℤ)*(2*m-1)+(2:ℤ)*(2*m-1)+
      ((6:ℤ)*(-m)+(5:ℤ)*((2:ℤ)*(-m))+
        (4:ℤ)*(-n)+(3:ℤ)*((2:ℤ)*(-n)))+(-26*m+10*n) = -21 := by ring
  norm_num only [Nat.cast_ofNat] at h
  rw [he] at h
  have hc :
      (-(m:K)/a^2)^19 * (-(-(m:K)/a^2))^2 *
        (a^6*(a^2)^5*b^4*(b^2)^3) * (q*a^26/b^10) =
        (-(m:K))^21*q := by
    field_simp [ha,hb]
  rw [hc] at h
  exact h

end
end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.poleLead_mul
#print axioms Conjectures.Erdos.P931.poleLead_pow
#print axioms Conjectures.Erdos.P931.poleLead_div
#print axioms Conjectures.Erdos.P931.poleLead_euler
#print axioms Conjectures.Erdos.P931.exclusiveS_eq
#print axioms Conjectures.Erdos.P931.exclusiveT_eq
#print axioms Conjectures.Erdos.P931.exclusiveU_eq
#print axioms Conjectures.Erdos.P931.thirdPoleJets
#print axioms Conjectures.Erdos.P931.thirdExclusivePoleJets
#print axioms Conjectures.Erdos.P931.thirdPoleMonomial
#print axioms Conjectures.Erdos.P931.thirdPsiPole
