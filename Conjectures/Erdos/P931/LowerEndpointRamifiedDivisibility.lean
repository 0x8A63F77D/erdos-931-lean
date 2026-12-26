module
public import Conjectures.Erdos.P931.LowerEndpointRamifiedIntegral

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra K[X] L] [IsScalarTower K K[X] L] [DecidableEq L]

/-- The ordinary pairwise-difference product divides the product of
the F-values in the integral closure of the parameter ring. -/
theorem integral_fibre_difference_product (f : K[X]) (s : Finset L)
    (hs : ∀ a∈s,IsIntegral K[X] a) :
    ∃ z : L,IsIntegral K[X] z ∧
      (∏ a∈s,∏ b∈s.erase a, (aeval a f-aeval b f)) =
        (∏ a∈s,∏ b∈s.erase a,(a-b))*z := by
  classical
  have h (a b : L) : ∃ q : L,IsIntegral K[X] q ∧
      (a∈s → b∈s.erase a → aeval a f-aeval b f=(a-b)*q) := by
    by_cases ha : a∈s
    · by_cases hb : b∈s.erase a
      · obtain ⟨q,hq,he⟩ := integral_divided_difference f a b (hs a ha) (hs b (Finset.mem_erase.mp hb).2)
        exact ⟨q,hq,fun _ _=>he⟩
      · exact ⟨0,isIntegral_zero,fun _ h=>False.elim (hb h)⟩
    · exact ⟨0,isIntegral_zero,fun h _=>False.elim (ha h)⟩
  choose q hI hE using h
  refine ⟨∏ a∈s,∏ b∈s.erase a,q a b,IsIntegral.prod _ (fun a _=>IsIntegral.prod _ (fun b _=>hI a b)),?_⟩
  simp_rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a ha
  apply Finset.prod_congr rfl
  intro b hb
  exact hE a b ha hb

variable [CharZero K] [CharZero L] [IsAlgClosed K] [IsAlgClosed L]

omit [Algebra K[X] L] [IsScalarTower K K[X] L] in
/-- A generic parameter with injective evaluation cannot have repeated
ordinary fibre roots. Otherwise the ordinary critical resultant vanishes. -/
theorem generic_fibre_nodup (g : K[X]) (y : L) (hg : 0<g.natDegree)
    (hy : Function.Injective (aeval y : K[X]→ₐ[K] L)) :
    ((g.map (algebraMap K L)-C y).roots).Nodup := by
  classical
  let p := g.map (algebraMap K L)-C y
  change p.roots.Nodup
  have hC : (algebraMap K L g.derivative.leadingCoeff)≠0 := by
    simpa only [map_zero] using ((algebraMap K L).injective.ne (leadingCoeff_ne_zero.mpr (derivative_ne_zero.mpr (Nat.ne_of_gt hg))))
  have hne : aeval y (fibreCollisionResultant (X:K[X]) g)≠0 := by
    rw [ramified_ordinary_eq_critical g y hg]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ hC))
      (by simpa only [map_zero] using hy.ne (ramificationValuePolynomial_monic g).ne_zero)
  have h := fibreCollisionResultant_specialize (X:K[X]) g y hg
  simp only [natDegree_X,pow_one,aeval_X,Multiset.map_id'] at h
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  by_contra ha
  have hpos : 0<p.roots.count a := by omega
  have hpos' : 0<(p.roots.erase a).count a := by
    rw [Multiset.count_erase_self]
    omega
  have he : ((p.roots.erase a).map (fun b=>a-b)).prod=0 := by
    apply Multiset.prod_eq_zero_iff.mpr
    exact Multiset.mem_map.mpr ⟨a,Multiset.count_pos.mp hpos',sub_self a⟩
  have hz : (p.roots.map (fun a=>(algebraMap K L g.leadingCoeff)*
    ((p.roots.erase a).map (fun b=>a-b)).prod)).prod=0 := by
    apply Multiset.prod_eq_zero_iff.mpr
    exact Multiset.mem_map.mpr ⟨a,Multiset.count_pos.mp hpos,by rw [he,mul_zero]⟩
  exact hne (by rw [h,hz,mul_zero])

/-- At an injective generic parameter, the F-collision polynomial is
the critical-value polynomial times an element integral over K[Y]. -/
theorem generic_collision_integral_factor (f g : K[X]) (hg : 0<g.natDegree)
    (y : L) (hy : y=algebraMap K[X] L X)
    (hyi : Function.Injective (aeval y : K[X]→ₐ[K] L)) :
    ∃ z : L,IsIntegral K[X] z ∧
      aeval y (fibreCollisionResultant f g)=aeval y (ramificationValuePolynomial g)*z := by
  classical
  let p := g.map (algebraMap K L)-C y
  let s := p.roots.toFinset
  have hnd : p.roots.Nodup := generic_fibre_nodup g y hg hyi
  have hroots : p.roots=s.val.map id := by
    rw [Multiset.map_id]
    change p.roots=p.roots.toFinset.val
    rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hnd]
  have hpn : p≠0 := by
    have hd : p.natDegree=g.natDegree := by simp only [p,natDegree_sub_C,natDegree_map]
    intro h
    rw [h,natDegree_zero] at hd
    omega
  have hs : ∀ a∈s,IsIntegral K[X] a := by
    intro a ha
    apply generic_fibre_root_integral g hg
    have he := (mem_roots hpn).mp (Multiset.mem_toFinset.mp ha)
    rw [← hy]
    change p.eval a=0 at he
    dsimp only [p] at he
    rw [eval_sub,eval_C,sub_eq_zero] at he
    rw [aeval_def,eval₂_eq_eval_map]
    exact he
  obtain ⟨w,hw,hW⟩ := integral_fibre_difference_product f s hs
  let c := algebraMap K L g.leadingCoeff
  let A : L := (c^f.natDegree)^(g.natDegree-1)*(c^f.natDegree)^s.card
  let B : L := c^(g.natDegree-1)*c^s.card
  let E : L := (-1:L)^(g.natDegree*(g.natDegree-1)+(g.natDegree-1)) *
        (algebraMap K L g.derivative.leadingCoeff)^g.natDegree
  let V : L := ∏ a∈s,∏ b∈s.erase a,(a-b)
  have hA : aeval y (fibreCollisionResultant f g)=A*(V*w) := by
    have h := fibreCollisionResultant_labelled f g y hg s id hroots
    change aeval y (fibreCollisionResultant f g)=A*
      (∏ a∈s,∏ b∈s.erase a, (aeval a f-aeval b f)) at h
    rw [h,hW]
  have hB : B*V=E*aeval y (ramificationValuePolynomial g) := by
    have h := fibreCollisionResultant_labelled (X:K[X]) g y hg s id hroots
    simp only [natDegree_X,pow_one,aeval_X,id_eq] at h
    change aeval y (fibreCollisionResultant (X:K[X]) g)=B*V at h
    rw [← h,ramified_ordinary_eq_critical g y hg]
  have hc : c≠0 := by
    have h : g.leadingCoeff≠0 := by
      apply leadingCoeff_ne_zero.mpr
      intro h
      rw [h,natDegree_zero] at hg
      omega
    simpa only [c,map_zero] using ((algebraMap K L).injective.ne h)
  have hBn : B≠0 := mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hc)
  have hconst (a : K) : IsIntegral K[X] (algebraMap K L a) := by
    rw [IsScalarTower.algebraMap_apply K K[X] L]
    exact isIntegral_algebraMap
  have hAi : IsIntegral K[X] A :=
    ((hconst g.leadingCoeff).pow _ |>.pow _).mul ((hconst g.leadingCoeff).pow _ |>.pow _)
  have hBi : IsIntegral K[X] B⁻¹ := by
    have hb : B=algebraMap K L (g.leadingCoeff^(g.natDegree-1)*g.leadingCoeff^s.card) := by
      simp only [B,c,map_mul,map_pow]
    rw [hb,← map_inv₀]
    exact hconst _
  have hEi : IsIntegral K[X] E := by
    dsimp only [E]
    have hn : IsIntegral K[X] (-1:L) := by simpa using hconst (-1:K)
    exact (hn.pow _).mul ((hconst g.derivative.leadingCoeff).pow _)
  refine ⟨A*B⁻¹*E*w,((hAi.mul hBi).mul hEi).mul hw,?_⟩
  rw [hA]
  have hv : V=B⁻¹*(E*aeval y (ramificationValuePolynomial g)) := by
    rw [← hB,← mul_assoc,inv_mul_cancel₀ hBn,one_mul]
  rw [hv]
  ring

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.integral_fibre_difference_product
#print axioms Conjectures.Erdos.P931.LowerEndpoint.generic_fibre_nodup
#print axioms Conjectures.Erdos.P931.LowerEndpoint.generic_collision_integral_factor
