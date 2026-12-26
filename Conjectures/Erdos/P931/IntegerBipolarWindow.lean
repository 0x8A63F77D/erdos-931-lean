module
public import Conjectures.Erdos.P931.IntegerBipolarRoundtrip

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint
open scoped BigOperators

/-- General real positive weighted mean over actual fibres.
The equality cases retain pointwise information, not just the trace. -/
theorem integerMean_window
    (F : RatFunc ℂ) (u : ℂ) (f : ℂ → ℂ) (lo hi : ℝ)
    (hFr : ∀ a∈F.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hw : ∀ a∈(F.num-C u*F.denom).roots,
      (f a).im=0 ∧ lo≤(f a).re ∧ (f a).re≤hi) :
    (integerMean F u f).im=0 ∧ lo≤(integerMean F u f).re ∧
      (integerMean F u f).re≤hi ∧
      ∀ r : ℝ,(r=lo ∨ r=hi) → integerMean F u f=(r:ℂ) →
        ∀ a∈(F.num-C u*F.denom).roots,f a=(r:ℂ) := by
  let p := F.num-C u*F.denom
  let s := p.roots.toFinset
  let w := fun a : ℂ=>(rootMultiplicity a p:ℝ)
  let v := fun a : ℂ=>(f a).re
  have hs : ∑ a∈s,w a=(F.num.natDegree:ℝ) := by
    change (∑ a∈(F.num-C u*F.denom).roots.toFinset, (rootMultiplicity a (F.num-C u*F.denom):ℝ))=(F.num.natDegree:ℝ)
    exact_mod_cast endpointFibre_totalMultiplicity F u hFr hF
  have hM : 0<(F.num.natDegree:ℝ) := by exact_mod_cast (show 0<F.num.natDegree by omega)
  have hp0 : p≠0 := (InfinityPoleMap.mk F hF).fiberPoly_ne_zero u
  have hwp (a : ℂ) (ha : a∈s) : 0<w a := by
    change 0<(rootMultiplicity a p:ℝ)
    exact_mod_cast (rootMultiplicity_pos hp0).mpr ((mem_roots hp0).mp (Multiset.mem_toFinset.mp ha))
  have hf (a : ℂ) (ha : a∈s) : f a=(v a:ℂ) := by
    apply Complex.ext
    · simp [v]
    · rw [Complex.ofReal_im,(hw a (Multiset.mem_toFinset.mp ha)).1]
  have he : integerMean F u f=(((∑ a∈s,w a*v a)/(F.num.natDegree:ℝ):ℝ):ℂ) := by
    unfold integerMean
    simp only [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    rw [hf a ha]
    rfl
  have hL : lo*(F.num.natDegree:ℝ)≤∑ a∈s,w a*v a := by
    rw [← hs,Finset.mul_sum]
    exact Finset.sum_le_sum (fun a ha=>by
      rw [mul_comm lo]
      exact mul_le_mul_of_nonneg_left (hw a (Multiset.mem_toFinset.mp ha)).2.1 (hwp a ha).le)
  have hU : (∑ a∈s,w a*v a)≤hi*(F.num.natDegree:ℝ) := by
    rw [← hs,Finset.mul_sum]
    exact Finset.sum_le_sum (fun a ha=>by
      rw [mul_comm hi]
      exact mul_le_mul_of_nonneg_left (hw a (Multiset.mem_toFinset.mp ha)).2.2 (hwp a ha).le)
  refine ⟨by rw [he,Complex.ofReal_im],?_,?_,?_⟩
  · rw [he,Complex.ofReal_re]
    exact (le_div_iff₀ hM).mpr hL
  · rw [he,Complex.ofReal_re]
    exact (div_le_iff₀ hM).mpr hU
  · intro r hr hev a ha
    have hsa : a∈s := Multiset.mem_toFinset.mpr ha
    have hrval : ∑ a∈s,w a*v a=r*(F.num.natDegree:ℝ) := by
      apply (div_eq_iff hM.ne').mp
      exact Complex.ofReal_injective (he.symm.trans hev)
    have hve : v a=r := by
      rcases hr with hL|hU
      · have hn (x : ℂ) (hx : x∈s) : 0≤w x*(v x-r) :=
          mul_nonneg (hwp x hx).le (sub_nonneg.mpr (hL ▸ (hw x (Multiset.mem_toFinset.mp hx)).2.1))
        have hz : ∑ x∈s,w x*(v x-r)=0 := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib,← Finset.sum_mul,hs,hrval]
          ring
        have hle : w a*(v a-r)≤0 := hz ▸ Finset.single_le_sum hn hsa
        exact sub_eq_zero.mp ((mul_eq_zero.mp (le_antisymm hle (hn a hsa))).resolve_left (hwp a hsa).ne')
      · have hn (x : ℂ) (hx : x∈s) : 0≤w x*(r-v x) :=
          mul_nonneg (hwp x hx).le (sub_nonneg.mpr (hU ▸ (hw x (Multiset.mem_toFinset.mp hx)).2.2))
        have hz : ∑ x∈s,w x*(r-v x)=0 := by
          simp_rw [mul_sub]
          rw [Finset.sum_sub_distrib,← Finset.sum_mul,hs,hrval]
          ring
        have hle : w a*(r-v a)≤0 := hz ▸ Finset.single_le_sum hn hsa
        exact (sub_eq_zero.mp ((mul_eq_zero.mp (le_antisymm hle (hn a hsa))).resolve_left (hwp a hsa).ne')).symm
    rw [hf a hsa,hve]

/-- Share in both directions gives the actual roundtrip square trace
bounded by the late grid's extreme squared values, at every late
marked level. -/
theorem integerBipolar_roundtrip_window
    (F G : RatFunc ℂ) (P R : ℂ[X]) (S T : Finset ℝ) (lo hi : ℝ)
    (hFr : ∀ a∈F.denom.roots,a=0) (hGr : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hFG : comparableFibreShare F G S T)
    (hGF : comparableFibreShare G F T S)
    (hT : ∀ v∈T,lo≤v^2 ∧ v^2≤hi)
    (hP : ∀ u,P.eval u=integerMean F u (fun a=>(normalizedMapAt G a)^2))
    (hR : ∀ u,R.eval u=integerMean G u (fun a=>P.eval (normalizedMapAt F a))) :
    ∀ v∈T,(R.eval (v:ℂ)).im=0 ∧ lo≤(R.eval (v:ℂ)).re ∧ (R.eval (v:ℂ)).re≤hi ∧
      ∀ r : ℝ,(r=lo ∨ r=hi) → R.eval (v:ℂ)=(r:ℂ) →
        ∀ a∈(G.num-C (v:ℂ)*G.denom).roots,P.eval (normalizedMapAt F a)=(r:ℂ) := by
  have hPu (u : ℝ) (hu : u∈S) :
      (P.eval (u:ℂ)).im=0 ∧ lo≤(P.eval (u:ℂ)).re ∧ (P.eval (u:ℂ)).re≤hi := by
    rw [hP]
    have h := integerMean_window F (u:ℂ) (fun a=>(normalizedMapAt G a)^2) lo hi hFr hF
      (by
        intro a ha
        obtain ⟨him,hlo,hhi⟩ := comparableSquareWindow_of_sharing G F hG T S lo hi u hu hT hGF a ha
        exact ⟨by rw [pow_two,Complex.mul_im,him]; ring,hlo,hhi⟩)
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  intro v hv
  rw [hR]
  apply integerMean_window G (v:ℂ) _ lo hi hGr hG
  intro a ha
  obtain ⟨u,hu,hau⟩ := hFG v hv a ha
  let H : InfinityPoleMap ℂ := ⟨F,hF⟩
  have hp : (H.fiberPoly (u:ℂ)).IsRoot a := (mem_roots (H.fiberPoly_ne_zero _)).mp hau
  have hq := H.fiber_eval_denom_ne_zero (u:ℂ) a hp
  have hval : normalizedMapAt F a=(u:ℂ) := by
    apply (div_eq_iff hq).mpr
    simpa [H,InfinityPoleMap.fiberPoly,IsRoot,sub_eq_zero] using hp
  rw [hval]
  exact hPu u hu

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.integerMean_window
#print axioms Conjectures.Erdos.P931.integerBipolar_roundtrip_window
