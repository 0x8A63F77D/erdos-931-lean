module
public import Erdos931.Geometry.Strict.StrictOddLinearPair

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Primitive G² cannot have descended to K(F), if the actual early
map has degree greater than two. -/
theorem strictOdd_primitive_sq (F G : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c)
    (hgen : IntermediateField.adjoin K ({F,G}:Set (RatFunc K))=⊤)
    (hM : 2<max F.num.natDegree F.denom.natDegree) :
    ∀ a : RatFunc K,G^2≠strictFactorCoeffEval F hF a := by
  intro a ha
  let b := (RatFunc.algEquivOfTranscendental F (RatFunc.transcendental_of_ne_C F hF)) a
  let P : (IntermediateField.adjoin K {F})[X] := X^2-C b
  have hP : P≠0 := (monic_X_pow_sub_C _ (by decide : 2≠0)).ne_zero
  have hz : aeval G P=0 := by
    unfold P
    rw [map_sub,map_pow,aeval_X,aeval_C]
    change G^2-strictFactorCoeffEval F hF a=0
    rw [ha,sub_self]
  have hd := strictPrimitive_degree_of_relation F G hgen P hP hz
  have he : P.natDegree=2 := natDegree_X_pow_sub_C b
  omega

/-- Rank defect by actual proportionality, without constructing a gcd:
if the A projection were onto all polynomials of degree≤q, the rows
with A=1 and A=T^q would force B constant for the first row. -/
theorem strictOddPair_rank (q : ℕ) (F G R : RatFunc K)
    (hF : ¬∃ c : K,F=RatFunc.C c) (hG : G≠0)
    (hNo : strictOddNoProjection q F R hF)
    (hSq : ∀ a : RatFunc K,G^2≠strictFactorCoeffEval F hF a)
    (S : Submodule (RatFunc K) (StrictShiftIndex q 3→RatFunc K))
    (hodd : ∀ p : S,∀ s : Fin (q+1),p.val (s,1)=0)
    (hrel : ∀ p : S,eval₂ (strictFactorCoeffEval F hF) R (strictOddPair 0 p.val)+
      G^2*eval₂ (strictFactorCoeffEval F hF) R (strictOddPair 2 p.val)=0) :
    Module.finrank (RatFunc K) S≤q := by
  let L : S→ₗ[RatFunc K] (Fin (q+1)→RatFunc K) :=
    { toFun := fun p s=>p.val (s,0)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hL : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro p hp
    change L p=0 at hp
    have ha : strictOddPair 0 p.val=0 := by
      unfold strictOddPair
      apply Finset.sum_eq_zero
      intro s _
      have h := congrFun hp s
      change p.val (s,0)=0 at h
      simp [h]
    have hb : strictOddPair 2 p.val=0 := by
      by_contra hn
      have h := hrel p
      rw [ha,eval₂_zero,zero_add,mul_eq_zero] at h
      exact hNo _ hn ((strictOddPair_degree 2 p.val).trans (by omega))
        (h.resolve_left (pow_ne_zero _ hG))
    have hzero : p=0 := by
      apply Subtype.ext
      funext i
      obtain ⟨s,v⟩ := i
      fin_cases v
      · change p.val (s,0)=0
        rw [← strictOddPair_coeff 0 p.val s,ha,coeff_zero]
      · exact hodd p s
      · change p.val (s,2)=0
        rw [← strictOddPair_coeff 2 p.val s,hb,coeff_zero]
    simp [hzero]
  by_contra! hr
  have hh := LinearMap.finrank_range_of_inj hL
  have hmax := Submodule.finrank_le (LinearMap.range L)
  have hdim : Module.finrank (RatFunc K) (Fin (q+1)→RatFunc K)=q+1 := by simp
  have htop : LinearMap.range L=⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  let a0 : Fin (q+1)→RatFunc K := fun s=>if s.val=0 then 1 else 0
  let aq : Fin (q+1)→RatFunc K := fun s=>if s.val=q then 1 else 0
  obtain ⟨p,hp⟩ : a0∈LinearMap.range L := by rw [htop]; trivial
  obtain ⟨r,hR⟩ : aq∈LinearMap.range L := by rw [htop]; trivial
  have hpA : strictOddPair 0 p.val=1 := by
    ext s
    by_cases hs : s≤q
    · let i : Fin (q+1) := ⟨s,by omega⟩
      rw [← show i.val=s from rfl,strictOddPair_coeff]
      exact (congrFun hp i).trans (by simp [a0,coeff_one])
    · rw [coeff_eq_zero_of_natDegree_lt ((strictOddPair_degree _ _).trans_lt (by omega))]
      simp [coeff_one,show s≠0 by omega]
  have hrA : strictOddPair 0 r.val=X^q := by
    ext s
    by_cases hs : s≤q
    · let i : Fin (q+1) := ⟨s,by omega⟩
      rw [← show i.val=s from rfl,strictOddPair_coeff]
      exact (congrFun hR i).trans (by simp [aq,coeff_X_pow,eq_comm])
    · rw [coeff_eq_zero_of_natDegree_lt ((strictOddPair_degree _ _).trans_lt (by omega))]
      simp [coeff_X_pow,show s≠q by omega]
  have hcross := strictOddPair_cross q F G R hF hNo p.val r.val (hrel p) (hrel r)
  rw [hpA,hrA,one_mul,sub_eq_zero] at hcross
  have hpB : strictOddPair 2 p.val≠0 := by
    intro hz
    have h := hrel p
    rw [hpA,hz,eval₂_one,eval₂_zero,mul_zero,add_zero] at h
    exact one_ne_zero h
  have hd := strictOddPair_degree 2 r.val
  rw [hcross,natDegree_mul (pow_ne_zero _ X_ne_zero) hpB,natDegree_X_pow] at hd
  have hconst : strictOddPair 2 p.val=C ((strictOddPair 2 p.val).coeff 0) :=
    eq_C_of_natDegree_le_zero (by omega)
  let b := (strictOddPair 2 p.val).coeff 0
  have hb : b≠0 := by intro hz; exact hpB (by rw [hconst]; simpa [b] using congrArg C hz)
  have h := hrel p
  rw [hpA,hconst,eval₂_one,eval₂_C] at h
  have hb' : strictFactorCoeffEval F hF b≠0 := (map_ne_zero_iff _ (strictFactorCoeffEval_injective F hF)).mpr hb
  apply hSq (-b⁻¹)
  rw [map_neg,map_inv₀]
  change G^2=-(strictFactorCoeffEval F hF b)⁻¹
  field_simp [hb']
  linear_combination h

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictOdd_primitive_sq
#print axioms Conjectures.Erdos.P931.strictOddPair_rank
