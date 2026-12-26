module
public import Conjectures.Erdos.P931.UpperEndpointProjectiveShift

/-! On the normalized chart, projective pole and mark hypotheses
imply exactly the concrete root, numerator-degree and bipolar
hypotheses of the endpoint theorem. Equal pole parts at two
poles are supplied by the arithmetic normalization, not inferred
from having two poles alone. -/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial FiberNewtonTrace LowerEndpoint ProjectiveTransport
open scoped BigOperators
noncomputable section

theorem infinityDegree_lt (f : RatFunc ℂ) (h : none∈pPoles f) (hf : f≠0) :
    f.denom.natDegree<f.num.natDegree := by
  have horder := (mem_pPoles f hf none).mp h
  change -((f.num.natDegree:ℤ)-f.denom.natDegree)<0 at horder
  omega

theorem polePart_infty_degree (f : RatFunc ℂ)
    (h : f.denom.natDegree<f.num.natDegree) :
    polePart none f=(f.num.natDegree:ℤ)-f.denom.natDegree := by
  change max 0 (-(-((f.num.natDegree:ℤ)-f.denom.natDegree)))=_
  omega

theorem polePart_finite_degree (f : RatFunc ℂ) (hf : f≠0) (a : ℂ)
    (h : some a∈pPoles f) :
    polePart (some a) f=(rootMultiplicity a f.denom:ℤ) := by
  have hr := (some_mem_pPoles_iff f a).mp h
  have hm := (rootMultiplicity_pos f.denom_ne_zero).mpr
    ((mem_roots f.denom_ne_zero).mp (Multiset.mem_toFinset.mp hr))
  change max 0 (-((rootMultiplicity a f.num:ℤ)-rootMultiplicity a f.denom))=_
  rw [numMult_zero f hf a hm,Nat.cast_zero,zero_sub,neg_neg,max_eq_right (by positivity)]

theorem zeroDenom_pos (f : RatFunc ℂ)
    (hroots : ∀ a∈f.denom.roots,a=0) (hpos : 0<f.denom.natDegree) :
    some (0:ℂ)∈pPoles f := by
  rw [some_mem_pPoles_iff]
  by_contra h
  have he : f.denom.roots.toFinset=∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨a,ha⟩
    exact h ((hroots a (Multiset.mem_toFinset.mp ha)) ▸ ha)
  have hs := Conjectures.Erdos.P931.rootMultiplicity_sum f.denom f.denom.roots.toFinset
    (fun a h=>Multiset.mem_toFinset.mpr h)
  rw [he,Finset.sum_empty] at hs
  omega

theorem denomMultiplicity_at_zero (f : RatFunc ℂ)
    (hroots : ∀ a∈f.denom.roots,a=0) (hpos : some (0:ℂ)∈pPoles f) :
    rootMultiplicity (0:ℂ) f.denom=f.denom.natDegree := by
  have hz := (some_mem_pPoles_iff f 0).mp hpos
  have he : f.denom.roots.toFinset={(0:ℂ)} := by
    ext a
    rw [Finset.mem_singleton]
    exact ⟨fun ha=>hroots a (Multiset.mem_toFinset.mp ha),fun ha=>ha.symm ▸ hz⟩
  have hs := Conjectures.Erdos.P931.rootMultiplicity_sum f.denom f.denom.roots.toFinset
    (fun a h=>Multiset.mem_toFinset.mpr h)
  rwa [he,Finset.sum_singleton] at hs

theorem normalizedPoleMode
    (F G : RatFunc ℂ) (hf : F≠0) (hg : G≠0)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hp : pPoles F=pPoles G)
    (hForders : ∀ P∈pPoles F, ∀ Q∈pPoles F,polePart P F=polePart Q F)
    (hGorders : ∀ P∈pPoles G, ∀ Q∈pPoles G,polePart P G=polePart Q G) :
    (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree) := by
  have hFi : none∈pPoles F := (mem_pPoles F hf none).mpr (by
    change -((F.num.natDegree:ℤ)-F.denom.natDegree)<0
    omega)
  have hGi : none∈pPoles G := hp ▸ hFi
  by_cases hd : F.denom.natDegree=0
  · left
    refine ⟨hd,?_⟩
    by_contra! hgpos
    have hg0 := zeroDenom_pos G hGroots (by omega)
    have hf0 : some (0:ℂ)∈pPoles F := hp.symm ▸ hg0
    have hm := denomMultiplicity_at_zero F hFroots hf0
    have hroot : 0<rootMultiplicity (0:ℂ) F.denom :=
      (rootMultiplicity_pos F.denom_ne_zero).mpr ((mem_roots F.denom_ne_zero).mp
        (Multiset.mem_toFinset.mp ((some_mem_pPoles_iff F 0).mp hf0)))
    omega
  · right
    have hf0 := zeroDenom_pos F hFroots (by omega)
    have hg0 : some (0:ℂ)∈pPoles G := hp ▸ hf0
    have h₁ := hForders none hFi (some 0) hf0
    have h₂ := hGorders none hGi (some 0) hg0
    rw [polePart_infty_degree F hF,polePart_finite_degree F hf 0 hf0,
      denomMultiplicity_at_zero F hFroots hf0] at h₁
    rw [polePart_infty_degree G hG,polePart_finite_degree G hg 0 hg0,
      denomMultiplicity_at_zero G hGroots hg0] at h₂
    constructor <;> omega

theorem normalizedUpperDegree
    (F G : RatFunc ℂ) (n r : ℕ)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hm : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (h : (r:ℤ)*polePart none G=(n+1:ℤ)*polePart none F) :
    (r+1)*G.num.natDegree=(n+1)*F.num.natDegree+G.num.natDegree := by
  rw [polePart_infty_degree F hF,polePart_infty_degree G hG] at h
  have he : (r:ℤ)*(G.num.natDegree:ℤ)=((n:ℤ)+1)*(F.num.natDegree:ℤ) := by
    rcases hm with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · simpa only [h₁,h₂,Nat.cast_zero,sub_zero] using h
    · have h₁' : (F.num.natDegree:ℤ)=2*(F.denom.natDegree:ℤ) := by exact_mod_cast h₁
      have h₂' : (G.num.natDegree:ℤ)=2*(G.denom.natDegree:ℤ) := by exact_mod_cast h₂
      rw [h₁',h₂'] at h ⊢
      nlinarith only [h]
  have hnat : r*G.num.natDegree=(n+1)*F.num.natDegree := by exact_mod_cast he
  rw [Nat.add_mul,Nat.one_mul,hnat]

theorem normalizedMarked_iff (f : RatFunc ℂ) (S : Finset ℂ) (a : ℂ)
    (hf : ∀ c : ℂ,f≠RatFunc.C c)
    (hroots : ∀ x∈f.denom.roots,x=0)
    (hdeg : f.denom.natDegree<f.num.natDegree) :
    some a∈pMarks f S↔∃ c∈S,a∈(f.num-C c*f.denom).roots := by
  rw [mem_pMarks _ hf]
  have hden := ratFunc_denom_eq_X_pow f hroots
  have hPoly (c : ℂ) : f.num-C c*f.denom≠0 := by
    rw [hden,← fibrePolynomial]
    exact fibrePolynomial_nonzero f.num _ hdeg _
  have horder (c : ℂ) :
      pOrder (some a) (f-RatFunc.C c)=
      (rootMultiplicity a (f.num-C c*f.denom):ℤ)-rootMultiplicity a f.denom := by
    have he : f-RatFunc.C c=
        algebraMap ℂ[X] (RatFunc ℂ) (f.num-C c*f.denom)/
        algebraMap ℂ[X] (RatFunc ℂ) f.denom := by
      conv_lhs => rw [← RatFunc.num_div_denom f]
      rw [map_sub,map_mul,RatFunc.algebraMap_C,sub_div,
        mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero f.denom_ne_zero)]
    rw [he,pOrder_div _ (RatFunc.algebraMap_ne_zero (hPoly c))
      (RatFunc.algebraMap_ne_zero f.denom_ne_zero),pOrder_poly,pOrder_poly]
  constructor
  · rintro ⟨c,hc,ho⟩
    rw [horder c] at ho
    refine ⟨c,hc,(mem_roots (hPoly c)).mpr ((rootMultiplicity_pos (hPoly c)).mp ?_)⟩
    omega
  · rintro ⟨c,hc,ha⟩
    have hr := (mem_roots (hPoly c)).mp ha
    have hdena : ¬ f.denom.IsRoot a := by
      intro h
      change f.denom.eval a=0 at h
      apply not_both_eval_zero f a _ h
      simpa only [IsRoot,eval_sub,eval_mul,eval_C,h,mul_zero,sub_zero] using hr
    have hz := rootMultiplicity_eq_zero hdena
    have hm := (rootMultiplicity_pos (hPoly c)).mpr hr
    refine ⟨c,hc,?_⟩
    rw [horder c,hz,Nat.cast_zero,sub_zero]
    exact_mod_cast hm

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.normalizedPoleMode
#print axioms Conjectures.Erdos.P931.UpperEndpoint.normalizedUpperDegree
#print axioms Conjectures.Erdos.P931.UpperEndpoint.normalizedMarked_iff
