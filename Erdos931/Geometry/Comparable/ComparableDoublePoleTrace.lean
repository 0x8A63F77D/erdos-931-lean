module
public import Erdos931.Foundations.LaurentTraceLeading
public import Erdos931.Bounds.Lower.LowerEndpointSecondSharedTrace
public import Erdos931.Geometry.Projective.RationalMapRamification
public import Erdos931.Bounds.Upper.UpperEndpointRealTransport

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint
open scoped BigOperators

@[expose] def comparableSquareTrace (F G : RatFunc ℂ) (v : ℝ) : ℝ :=
  (∑ a∈(G.num-C (v:ℂ)*G.denom).roots.toFinset,
    (rootMultiplicity a (G.num-C (v:ℂ)*G.denom):ℝ)*((normalizedMapAt F a)^2).re)/
      (G.num.natDegree:ℝ)

/-- Exact real normalized square trace with the two true polar ratios. -/
theorem comparableDoublePole_squareTrace
    (F G : RatFunc ℂ) (m : ℕ) (hm : 0<m)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hFM : F.num.natDegree=2*m) (hGM : G.num.natDegree=2*m)
    (hFQ : F.denom.natDegree=m) (hGQ : G.denom.natDegree=m)
    (a b : ℝ)
    (ha : F.num.leadingCoeff=(a:ℂ)*G.num.leadingCoeff)
    (hb : F.num.coeff 0=(b:ℂ)*G.num.coeff 0) :
    ∃ B C₀ : ℝ, ∀ v : ℝ, comparableSquareTrace F G v =
      ((a^2+b^2)/2)*v^2+B*v+C₀ := by
  have hF : F.denom.natDegree<F.num.natDegree := by omega
  have hG : G.denom.natDegree<G.num.natDegree := by omega
  obtain ⟨T,hT,hc,he⟩ := actualMapPowerTrace_coeff G F 2 2 hGroots hFroots hG hF
    (Or.inr ⟨by omega,by omega⟩) (by omega) (by decide)
  have hG0 : G.num≠0 := by intro h; rw [h,natDegree_zero] at hGM; omega
  have hGl : G.num.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr hG0
  have hGc : G.num.coeff 0≠0 :=
    ratFunc_num_constant_ne_zero G hGroots (by omega)
  have ht2 : T.coeff 2 = ((m:ℝ)*(a^2+b^2):ℝ) := by
    rw [hc,ha,hb,hGM,hGQ,show 2*m-m=m by omega]
    push_cast
    field_simp [hGl,hGc]
  have hM : (G.num.natDegree:ℝ)≠0 := by exact_mod_cast (show G.num.natDegree≠0 by omega)
  refine ⟨(T.coeff 1).re/(G.num.natDegree:ℝ),(T.coeff 0).re/(G.num.natDegree:ℝ),?_⟩
  intro v
  have ht : T.eval (v:ℂ) = T.coeff 0 + T.coeff 1*(v:ℂ)+T.coeff 2*(v:ℂ)^2 := by
    rw [eval_eq_sum_range' (show T.natDegree<3 by omega)]
    simp [Finset.sum_range_succ]
  have ev := congrArg Complex.re (he (v:ℂ))
  rw [ht,ht2] at ev
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    ← Complex.ofReal_pow,Complex.re_sum,Complex.natCast_re,Complex.natCast_im,zero_mul,mul_zero,sub_zero] at ev
  change _ = ∑ a∈(G.num-C (v:ℂ)*G.denom).roots.toFinset,
    (rootMultiplicity a (G.num-C (v:ℂ)*G.denom):ℝ)*((normalizedMapAt F a)^2).re at ev
  unfold comparableSquareTrace
  rw [← ev]
  field_simp [hM]
  rw [hGM]
  push_cast
  ring

/-- A genuine selected fibre has real square values in a bounded
window. This is obtained from complete sharing of real target labels. -/
@[expose] def comparableSquareWindow (F G : RatFunc ℂ) (v lo hi : ℝ) : Prop :=
  ∀ x∈(G.num-C (v:ℂ)*G.denom).roots,
    (normalizedMapAt F x).im=0 ∧
      lo≤((normalizedMapAt F x)^2).re ∧ ((normalizedMapAt F x)^2).re≤hi

theorem comparableSquareTrace_window
    (F G : RatFunc ℂ) (v lo hi : ℝ)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hw : comparableSquareWindow F G v lo hi) :
    lo≤comparableSquareTrace F G v ∧ comparableSquareTrace F G v≤hi := by
  let s := (G.num-C (v:ℂ)*G.denom).roots.toFinset
  let w := fun a : ℂ => (rootMultiplicity a (G.num-C (v:ℂ)*G.denom):ℝ)
  let u := fun a : ℂ => ((normalizedMapAt F a)^2).re
  have hsum : ∑ a∈s,w a=(G.num.natDegree:ℝ) := by
    change (∑ a∈(G.num-C (v:ℂ)*G.denom).roots.toFinset,
      (rootMultiplicity a (G.num-C (v:ℂ)*G.denom):ℝ))=(G.num.natDegree:ℝ)
    exact_mod_cast endpointFibre_totalMultiplicity G (v:ℂ) hGroots hG
  have hM : 0<(G.num.natDegree:ℝ) := by exact_mod_cast (show 0<G.num.natDegree by omega)
  have hl : lo*(G.num.natDegree:ℝ) ≤ ∑ a∈s,w a*u a := by
    rw [← hsum,Finset.mul_sum]
    exact Finset.sum_le_sum (fun a ha=>by
      rw [mul_comm lo]
      exact mul_le_mul_of_nonneg_left (hw a (Multiset.mem_toFinset.mp ha)).2.1 (by dsimp [w]; positivity))
  have hu : (∑ a∈s,w a*u a) ≤ hi*(G.num.natDegree:ℝ) := by
    rw [← hsum,Finset.mul_sum]
    exact Finset.sum_le_sum (fun a ha=>by
      rw [mul_comm hi]
      exact mul_le_mul_of_nonneg_left (hw a (Multiset.mem_toFinset.mp ha)).2.2 (by dsimp [w]; positivity))
  exact ⟨(le_div_iff₀ hM).mpr hl,(div_le_iff₀ hM).mpr hu⟩

/-- A weighted real square mean reaching an extreme forces every
actual positive-multiplicity term to attain that extreme. -/
theorem comparableSquareTrace_saturated
    (F G : RatFunc ℂ) (v lo hi : ℝ)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hw : comparableSquareWindow F G v lo hi) (U : ℝ)
    (hU : U=lo ∨ U=hi) (heq : comparableSquareTrace F G v=U) :
    ∀ x∈(G.num-C (v:ℂ)*G.denom).roots,
      (normalizedMapAt F x)^2=(U:ℂ) := by
  let p := G.num-C (v:ℂ)*G.denom
  let s := p.roots.toFinset
  let w := fun a : ℂ => (rootMultiplicity a p:ℝ)
  let u := fun a : ℂ => ((normalizedMapAt F a)^2).re
  have hsum : ∑ a∈s,w a=(G.num.natDegree:ℝ) := by
    change (∑ a∈(G.num-C (v:ℂ)*G.denom).roots.toFinset,
      (rootMultiplicity a (G.num-C (v:ℂ)*G.denom):ℝ))=(G.num.natDegree:ℝ)
    exact_mod_cast endpointFibre_totalMultiplicity G (v:ℂ) hGroots hG
  have hM : 0<(G.num.natDegree:ℝ) := by exact_mod_cast (show 0<G.num.natDegree by omega)
  have hmean : ∑ a∈s,w a*u a=U*(G.num.natDegree:ℝ) := (div_eq_iff hM.ne').mp heq
  have hpne : p≠0 := (InfinityPoleMap.mk G hG).fiberPoly_ne_zero _
  have hwp (x : ℂ) (hx : x∈s) : 0<w x := by
    change 0<(rootMultiplicity x p:ℝ)
    exact_mod_cast (rootMultiplicity_pos hpne).mpr ((mem_roots hpne).mp (Multiset.mem_toFinset.mp hx))
  intro x hx
  have hsx : x∈s := Multiset.mem_toFinset.mpr hx
  have he : u x=U := by
    rcases hU with hL|hH
    · have hnon (a : ℂ) (ha : a∈s) : 0≤w a*(u a-U) :=
        mul_nonneg (hwp a ha).le (sub_nonneg.mpr (hL ▸ (hw a (Multiset.mem_toFinset.mp ha)).2.1))
      have hzero : ∑ a∈s,w a*(u a-U)=0 := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib,← Finset.sum_mul,hsum,hmean]
        ring
      have hsingle : w x*(u x-U)≤0 := by
        rw [← hzero]
        exact Finset.single_le_sum hnon hsx
      exact sub_eq_zero.mp ((mul_eq_zero.mp (le_antisymm hsingle (hnon x hsx))).resolve_left (hwp x hsx).ne')
    · have hnon (a : ℂ) (ha : a∈s) : 0≤w a*(U-u a) :=
        mul_nonneg (hwp a ha).le (sub_nonneg.mpr (hH ▸ (hw a (Multiset.mem_toFinset.mp ha)).2.2))
      have hzero : ∑ a∈s,w a*(U-u a)=0 := by
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib,← Finset.sum_mul,hsum,hmean]
        ring
      have hsingle : w x*(U-u x)≤0 := by
        rw [← hzero]
        exact Finset.single_le_sum hnon hsx
      exact (sub_eq_zero.mp ((mul_eq_zero.mp (le_antisymm hsingle (hnon x hsx))).resolve_left (hwp x hsx).ne')).symm
  apply Complex.ext
  · exact he
  · rw [pow_two,Complex.mul_im,(hw x hx).1,Complex.ofReal_im]
    simp

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparableDoublePole_squareTrace
#print axioms Conjectures.Erdos.P931.comparableSquareTrace_window
#print axioms Conjectures.Erdos.P931.comparableSquareTrace_saturated
