module
public import Erdos931.Geometry.Interior.StrictInteriorTwoSidedRank

/-!
# Actual two-sided span inclusion for the shifted AP kernel
The Y coefficients are grouped into K(Y), then the genuine H^s factors
twist the n+1 row coordinates. After this twist the cleared shifted
difference is B^(n+1) times the ordinary X-translation difference.
-/
public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K] {n m : ℕ}

/-- The true grid kernel with a coordinatewise cap on X degree. -/
@[expose] def strictAPKernel (k l : ℕ) (d : StrictShiftIndex n m → ℕ) :
    Submodule K (StrictShiftIndex n m → K[X]) where
  carrier := {p | p∈strictRows_cap d ∧ ∀ x∈strictAPLabels k,∀ y∈strictAPLabels l,
    strictGridValue p x y (strictAPResidue k l x y)=0}
  zero_mem' := by
    refine ⟨Submodule.zero_mem _,?_⟩
    intro x hx y hy
    simp [strictGridValue]
  add_mem' := by
    intro a b ha hb
    refine ⟨Submodule.add_mem _ ha.1 hb.1,?_⟩
    intro x hx y hy
    have he : strictGridValue (a+b) x y (strictAPResidue k l x y)=
        strictGridValue a x y (strictAPResidue k l x y)+
          strictGridValue b x y (strictAPResidue k l x y) := by
      simp [strictGridValue,add_mul,Finset.sum_add_distrib]
    rw [he,ha.2 x hx y hy,hb.2 x hx y hy,add_zero]
  smul_mem' := by
    intro c a ha
    refine ⟨Submodule.smul_mem _ c ha.1,?_⟩
    intro x hx y hy
    have he : strictGridValue (c•a) x y (strictAPResidue k l x y)=
        c*strictGridValue a x y (strictAPResidue k l x y) := by
      unfold strictGridValue
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.smul_apply,eval_smul,smul_eq_mul]
      ring
    rw [he,ha.2 x hx y hy,mul_zero]

theorem strictAPKernel_shift_pos (k l : ℕ) (d : StrictShiftIndex n m→ℕ)
    (p : strictAPKernel (K:=K) k l d) :
    strictGridShift (2:K) (-(k:K)-1) ((k:K)-1) p.val∈
      strictAPKernel k l (fun i=>d i+n) := by
  exact ⟨strictGridShift_cap _ _ _ d _ p.property.1,
    strictGridShift_AP_pos k l p.val p.property.2⟩

theorem strictAPKernel_shift_neg (k l : ℕ) (d : StrictShiftIndex n m→ℕ)
    (p : strictAPKernel (K:=K) k l d) :
    strictGridShift (-2:K) ((k:K)+1) (1-(k:K)) p.val∈
      strictAPKernel k l (fun i=>d i+n) := by
  exact ⟨strictGridShift_cap _ _ _ d _ p.property.1,
    strictGridShift_AP_neg k l p.val p.property.2⟩

theorem strictAPKernel_cap_mono (k l : ℕ) (d D : StrictShiftIndex n m→ℕ)
    (h : ∀ i,d i≤D i) : strictAPKernel (K:=K) k l d≤strictAPKernel k l D := by
  intro p hp
  exact ⟨fun i r hr=>hp.1 i r ((h i).trans hr),hp.2⟩

omit [DecidableEq K]

/-- Embed a polynomial in the outer variable X into K(Y)(X). -/
@[expose] def strictOuterEmbed : K[X] →+* RatFunc (RatFunc K) :=
  (algebraMap (RatFunc K)[X] (RatFunc (RatFunc K))).comp
    (Polynomial.mapRingHom (algebraMap K (RatFunc K)))

theorem strictOuterEmbed_injective : Function.Injective (strictOuterEmbed (K:=K)) :=
  by
    intro p q h
    apply Polynomial.map_injective (algebraMap K (RatFunc K)) (algebraMap K (RatFunc K)).injective
    apply RatFunc.algebraMap_injective
    exact h

theorem strictOuterEmbed_shift (h : K) (p : K[X]) :
    strictOuterEmbed (taylor h p)=
      strictRatShiftEquiv (algebraMap K (RatFunc K) h) (strictOuterEmbed p) := by
  change algebraMap (RatFunc K)[X] (RatFunc (RatFunc K))
    ((taylor h p).map (algebraMap K (RatFunc K)))=
      strictRatShift (algebraMap K (RatFunc K) h) (algebraMap (RatFunc K)[X]
        (RatFunc (RatFunc K)) (p.map (algebraMap K (RatFunc K))))
  rw [strictRatShift_poly,map_taylor]

/-- The actual n+1 entries over K(Y)(X), not the expanded n+1 times m
coefficient coordinates. -/
@[expose] def strictTwistedRow (H : K[X]) (p : StrictShiftIndex n m→K[X]) :
    Fin (n+1)→RatFunc (RatFunc K) :=
  fun s=>∑ v : Fin m,strictOuterEmbed (H^s.val*p (s,v))*
    algebraMap (RatFunc K) (RatFunc (RatFunc K)) ((algebraMap K[X] (RatFunc K) X)^v.val)

theorem strictTwistedRow_shift (H : K[X]) (h a b : K)
    (hH : taylor h H*(X-C b)=H*(X-C a))
    (p : StrictShiftIndex n m→K[X]) :
    strictTwistedRow H (strictGridShift h a b p)=
      (strictOuterEmbed (X-C b))^(n+1) •
        (strictSigmaLinear (strictRatShiftEquiv (algebraMap K (RatFunc K) h))
          (strictTwistedRow H p)-strictTwistedRow H p) := by
  funext s
  change (∑ v : Fin m,strictOuterEmbed (H^s.val*
    strictShiftLayer (n+1) s.val h a b (p (s,v)))*
      algebraMap (RatFunc K) (RatFunc (RatFunc K)) ((algebraMap K[X] (RatFunc K) X)^v.val))=
      (strictOuterEmbed (X-C b))^(n+1)*
       (strictRatShift (algebraMap K (RatFunc K) h) (strictTwistedRow H p s)-
        strictTwistedRow H p s)
  unfold strictTwistedRow
  rw [map_sum,mul_sub,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  rw [strictShiftLayer_twist (n+1) s.val (Nat.le_of_lt s.isLt) h a b H (p (s,v)) hH]
  simp only [map_mul,map_pow,map_sub,AlgHom.commutes]
  rw [strictOuterEmbed_shift]
  have he (f : RatFunc (RatFunc K)) :
      strictRatShiftEquiv (algebraMap K (RatFunc K) h) f=
        strictRatShift (algebraMap K (RatFunc K) h) f := rfl
  simp only [he,map_mul,map_pow]
  ring

@[expose] def strictTwistedSpan (H : K[X]) (N : Submodule K (StrictShiftIndex n m→K[X])) :
    Submodule (RatFunc (RatFunc K)) (Fin (n+1)→RatFunc (RatFunc K)) :=
  Submodule.span _ (Set.range (fun p : N=>strictTwistedRow H p.val))

/-- Genuine shifted-span inclusion from actual cleared shift
membership. No arbitrary row with denominators is evaluated on a curve. -/
theorem strictTwistedSpan_shift_le (H : K[X]) (h a b : K)
    (hH : taylor h H*(X-C b)=H*(X-C a))
    (U V : Submodule K (StrictShiftIndex n m→K[X])) (hUV : U≤V)
    (hshift : ∀ p∈U,strictGridShift h a b p∈V) :
    strictSigmaSpace (strictRatShiftEquiv (algebraMap K (RatFunc K) h))
      (strictTwistedSpan H U)≤strictTwistedSpan H V := by
  let σ := strictRatShiftEquiv (algebraMap K (RatFunc K) h)
  let _ : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  change (strictTwistedSpan H U).map (strictSigmaLinear σ)≤strictTwistedSpan H V
  unfold strictTwistedSpan
  rw [Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
  let W := strictTwistedSpan H V
  have hP : strictTwistedRow H p.val∈W :=
    Submodule.subset_span ⟨⟨p.val,hUV p.property⟩,rfl⟩
  have hD : strictTwistedRow H (strictGridShift h a b p.val)∈W :=
    Submodule.subset_span ⟨⟨_,hshift _ p.property⟩,rfl⟩
  have hb : strictOuterEmbed (X-C b)≠0 :=
    (map_ne_zero_iff _ strictOuterEmbed_injective).mpr (X_sub_C_ne_zero _)
  have he := strictTwistedRow_shift H h a b hH p.val
  have hq := W.add_mem hP (W.smul_mem ((strictOuterEmbed (X-C b))^(n+1))⁻¹ hD)
  rw [he,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hb),one_smul] at hq
  have hh : strictTwistedRow H p.val+
      (strictSigmaLinear σ (strictTwistedRow H p.val)-strictTwistedRow H p.val)=
      strictSigmaLinear σ (strictTwistedRow H p.val) := by abel
  rwa [hh] at hq

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictAPKernel_shift_pos
#print axioms Conjectures.Erdos.P931.strictAPKernel_shift_neg
#print axioms Conjectures.Erdos.P931.strictAPKernel_cap_mono
#print axioms Conjectures.Erdos.P931.strictOuterEmbed_injective
#print axioms Conjectures.Erdos.P931.strictOuterEmbed_shift
#print axioms Conjectures.Erdos.P931.strictTwistedRow_shift
#print axioms Conjectures.Erdos.P931.strictTwistedSpan_shift_le
