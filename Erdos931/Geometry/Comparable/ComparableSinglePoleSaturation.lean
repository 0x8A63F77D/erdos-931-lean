module
public import Erdos931.Geometry.Comparable.ComparableTwoFibreRigidity
public import Erdos931.Foundations.LaurentTraceLeading

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint FiberNewtonTrace
open scoped BigOperators

/-- Actual unnormalized real trace. The finite sum includes all
ramification multiplicities, not just the geometric points. -/
@[expose] def comparableTrace (p g : ℂ[X]) (x : ℝ) : ℝ :=
  ∑ a∈(p-C (x:ℂ)).roots.toFinset,
    (rootMultiplicity a (p-C (x:ℂ)):ℝ)*(g.eval a).re

theorem comparableTrace_affine_diff (p g : ℂ[X])
    (hp : 0<p.natDegree) (hdeg : g.natDegree=p.natDegree) (x y : ℝ) :
    comparableTrace p g y-comparableTrace p g x=
      (p.natDegree:ℝ)*(g.leadingCoeff/p.leadingCoeff).re*(y-x) := by
  obtain ⟨T,hT,hTc,hEval⟩ := actualFibreTrace_coeff p g 0 1 (by omega)
    (by decide) (by simp [hdeg])
  have hcoeff : T.coeff 1 = (p.natDegree:ℂ)*(g.leadingCoeff/p.leadingCoeff) := by
    simp only [Nat.sub_zero,mul_one,pow_one,← hdeg,coeff_natDegree] at hTc
    rw [hTc,hdeg,div_eq_mul_inv]
    ring
  have hdiff : T.eval (y:ℂ)-T.eval (x:ℂ)=
      (p.natDegree:ℂ)*(g.leadingCoeff/p.leadingCoeff)*((y:ℂ)-(x:ℂ)) := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hT]
    simp only [eval_add,eval_mul,eval_C,eval_X,hcoeff]
    ring
  have htrace (v : ℝ) : (T.eval (v:ℂ)).re=comparableTrace p g v := by
    rw [hEval,actualFibreTrace_eq_sum]
    unfold comparableTrace
    simp only [fibrePolynomial,pow_zero,mul_one]
    change Complex.reCLM (∑ a∈(p-C (v:ℂ)).roots.toFinset,
      (rootMultiplicity a (p-C (v:ℂ)):ℂ)*g.eval a)=_
    rw [map_sum]
    simp
  have e := congrArg Complex.re hdiff
  rw [Complex.sub_re,htrace,htrace] at e
  simpa [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im] using e

/-- A complete fibre whose real trace attains its pointwise lower
bound consists solely of the minimum value. -/
theorem comparableTrace_lower_saturation (p g : ℂ[X]) (hp : 0<p.natDegree)
    (x L : ℝ) (hlo : ∀ a∈(p-C (x:ℂ)).roots.toFinset,L≤(g.eval a).re) :
    (p.natDegree:ℝ)*L≤comparableTrace p g x ∧
    (comparableTrace p g x=(p.natDegree:ℝ)*L →
      ∀ a∈(p-C (x:ℂ)).roots.toFinset,(g.eval a).re=L) := by
  let S := (p-C (x:ℂ)).roots.toFinset
  let w := fun a : ℂ=>(rootMultiplicity a (p-C (x:ℂ)):ℝ)
  have hsum : ∑ a∈S,w a=(p.natDegree:ℝ) := by
    dsimp only [S,w]
    rw [← Nat.cast_sum,polynomialFiber_degree]
  have hterm (a : ℂ) (ha : a∈S) : 0≤w a*((g.eval a).re-L) :=
    mul_nonneg (by dsimp [w]; positivity) (sub_nonneg.mpr (hlo a ha))
  have hd : ∑ a∈S,w a*((g.eval a).re-L)=comparableTrace p g x-(p.natDegree:ℝ)*L := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hsum,comparableTrace,S,w]
  constructor
  · have h := Finset.sum_nonneg (s:=S) hterm
    rw [hd] at h
    linarith
  · intro he a ha
    have ht := Finset.single_le_sum hterm ha
    rw [hd,he,sub_self] at ht
    have hne : p-C (x:ℂ)≠0 := by
      intro hz
      have hh := congrArg natDegree hz
      rw [natDegree_sub_C,natDegree_zero] at hh
      omega
    have hw : 0<w a := by
      dsimp [w]
      exact_mod_cast (rootMultiplicity_pos hne).mpr
        ((mem_roots hne).mp (Multiset.mem_toFinset.mp ha))
    have heq : w a*((g.eval a).re-L)=0 := le_antisymm ht (hterm a ha)
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hw.ne')

/-- The dual upper-bound saturation follows by negating the value map. -/
theorem comparableTrace_upper_saturation (p g : ℂ[X]) (hp : 0<p.natDegree)
    (x U : ℝ) (hhi : ∀ a∈(p-C (x:ℂ)).roots.toFinset,(g.eval a).re≤U) :
    comparableTrace p g x≤(p.natDegree:ℝ)*U ∧
    (comparableTrace p g x=(p.natDegree:ℝ)*U →
      ∀ a∈(p-C (x:ℂ)).roots.toFinset,(g.eval a).re=U) := by
  have h := comparableTrace_lower_saturation p (-g) hp x (-U)
    (by intro a ha; simpa using neg_le_neg (hhi a ha))
  have hn : comparableTrace p (-g) x= -comparableTrace p g x := by
    simp [comparableTrace,Finset.sum_neg_distrib]
  rw [hn,mul_neg] at h
  refine ⟨by linarith [h.1],?_⟩
  intro he a ha
  have e := h.2 (by linarith) a ha
  simpa using e

/-- Complete extreme fibres give the exact slope-width inequality;
if equality holds, all their marked values attain the corresponding
extreme. This is the saturation argument in the equal-growth proof. -/
theorem comparable_complete_extremes (p g : ℂ[X]) (hp : 0<p.natDegree)
    (hdeg : g.natDegree=p.natDegree) (x y L U : ℝ)
    (hlo : ∀ a∈(p-C (x:ℂ)).roots.toFinset,L≤(g.eval a).re)
    (hhi : ∀ a∈(p-C (y:ℂ)).roots.toFinset,(g.eval a).re≤U) :
    (g.leadingCoeff/p.leadingCoeff).re*(y-x)≤U-L ∧
    ((g.leadingCoeff/p.leadingCoeff).re*(y-x)=U-L →
      (∀ a∈(p-C (x:ℂ)).roots.toFinset,(g.eval a).re=L)∧
      (∀ a∈(p-C (y:ℂ)).roots.toFinset,(g.eval a).re=U)) := by
  obtain ⟨hleft,hl⟩ := comparableTrace_lower_saturation p g hp x L hlo
  obtain ⟨hright,hu⟩ := comparableTrace_upper_saturation p g hp y U hhi
  have hd := comparableTrace_affine_diff p g hp hdeg x y
  have hm : 0<(p.natDegree:ℝ) := by exact_mod_cast hp
  have H : (p.natDegree:ℝ)*((g.leadingCoeff/p.leadingCoeff).re*(y-x)) ≤
    (p.natDegree:ℝ)*(U-L) := by linarith only [hleft,hright,hd]
  refine ⟨le_of_mul_le_mul_left H hm,?_⟩
  intro he
  have hE : (p.natDegree:ℝ)*((g.leadingCoeff/p.leadingCoeff).re*(y-x)) =
    (p.natDegree:ℝ)*(U-L) := congrArg ((p.natDegree:ℝ)*·) he
  exact ⟨hl (by linarith only [hleft,hright,hd,hE]),hu (by linarith only [hleft,hright,hd,hE])⟩

/-- If the extreme early fibres are entirely shared, comparable
polynomial growth forces equal lengths and identical coordinates. -/
theorem comparable_full_extremes_rigid (p g : ℂ[X])
    (hp : 0<p.natDegree) (hdeg : g.natDegree=p.natDegree)
    (k l : ℕ) (hl : 3≤l) (hkl : l≤k)
    (hc : 1≤(g.leadingCoeff/p.leadingCoeff).re)
    (hlo : ∀ a∈(p-C (0:ℂ)).roots.toFinset,0≤(g.eval a).re ∧ (g.eval a).im=0)
    (hhi : ∀ a∈(p-C ((k:ℂ)-1)).roots.toFinset,(g.eval a).re≤(l:ℝ)-1 ∧ (g.eval a).im=0) :
    k=l ∧ g=p := by
  have hlo' : ∀ a∈(p-C ((0:ℝ):ℂ)).roots.toFinset,(0:ℝ)≤(g.eval a).re := by
    intro a ha
    exact (hlo a (by simpa using ha)).1
  have hhi' : ∀ a∈(p-C (Complex.ofReal ((k:ℝ)-1))).roots.toFinset,(g.eval a).re≤(l:ℝ)-1 := by
    intro a ha
    exact (hhi a (by simpa using ha)).1
  obtain ⟨hwidth,hsat⟩ := comparable_complete_extremes p g hp hdeg 0 ((k:ℝ)-1) 0 ((l:ℝ)-1) hlo' hhi'
  simp only [sub_zero] at hwidth hsat
  have hk' : (0:ℝ)<(k:ℝ)-1 := by
    have hk : 3≤k := hl.trans hkl
    have hcast : (1:ℝ)<k := by exact_mod_cast (show (1:ℕ)<k by omega)
    linarith
  have hkl' : (l:ℝ)≤k := by exact_mod_cast hkl
  have H : (k:ℝ)-1≤(g.leadingCoeff/p.leadingCoeff).re*((k:ℝ)-1) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hk'.le
  have heq : k=l := by
    have h : (k:ℝ)≤l := by linarith only [hwidth,H]
    exact le_antisymm (by exact_mod_cast h) hkl
  have hs := hsat (by rw [heq] at hwidth H ⊢; exact le_antisymm hwidth H)
  have hx : ∀ a∈(p-C (0:ℂ)).roots, g.eval a=0+0 := by
    intro a ha
    apply Complex.ext
    · simpa using hs.1 a (by simpa using Multiset.mem_toFinset.mpr ha)
    · simpa using (hlo a (Multiset.mem_toFinset.mpr ha)).2
  have hy : ∀ a∈(p-C ((k:ℂ)-1)).roots,g.eval a=((k:ℂ)-1)+0 := by
    intro a ha
    apply Complex.ext
    · simpa [heq] using hs.2 a (by simpa using Multiset.mem_toFinset.mpr ha)
    · simpa using (hhi a (Multiset.mem_toFinset.mpr ha)).2
  have hxy : (0:ℂ)≠(k:ℂ)-1 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  exact ⟨heq,by simpa using equal_degree_two_fibre_affine p g hp hdeg.le 0 ((k:ℂ)-1) 0 hxy hx hy⟩

/-- Equal-width complete extreme fibres force an affine translation,
including the shortened early interval in the unique extreme-exclusive
one-pole case. -/
theorem comparable_equal_width_rigid (p g : ℂ[X]) (hp : 0<p.natDegree)
    (hdeg : g.natDegree=p.natDegree) (x y L U : ℝ)
    (hxy : x<y) (hwidth : y-x=U-L)
    (hc : 1≤(g.leadingCoeff/p.leadingCoeff).re)
    (hlo : ∀ a∈(p-C (x:ℂ)).roots.toFinset,L≤(g.eval a).re ∧ (g.eval a).im=0)
    (hhi : ∀ a∈(p-C (y:ℂ)).roots.toFinset,(g.eval a).re≤U ∧ (g.eval a).im=0) :
    g=p+C ((L-x:ℝ):ℂ) := by
  obtain ⟨hineq,hsat⟩ := comparable_complete_extremes p g hp hdeg x y L U
    (fun a ha=>(hlo a ha).1) (fun a ha=>(hhi a ha).1)
  have H : y-x≤(g.leadingCoeff/p.leadingCoeff).re*(y-x) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hxy.le)
  obtain ⟨hl,hu⟩ := hsat (le_antisymm hineq (by rw [← hwidth]; exact H))
  have hxc : (x:ℂ)≠(y:ℂ) := fun he=>hxy.ne (Complex.ofReal_injective he)
  apply equal_degree_two_fibre_affine p g hp hdeg.le (x:ℂ) (y:ℂ) (((L-x:ℝ):ℂ)) hxc
  · intro a ha
    apply Complex.ext
    · simp only [Complex.add_re,Complex.ofReal_re]
      linarith only [hl a (Multiset.mem_toFinset.mpr ha)]
    · simpa using (hlo a (Multiset.mem_toFinset.mpr ha)).2
  · intro a ha
    apply Complex.ext
    · simp only [Complex.add_re,Complex.ofReal_re]
      linarith only [hu a (Multiset.mem_toFinset.mpr ha),hwidth]
    · simpa using (hhi a (Multiset.mem_toFinset.mpr ha)).2

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparableTrace_affine_diff
#print axioms Conjectures.Erdos.P931.comparableTrace_lower_saturation
#print axioms Conjectures.Erdos.P931.comparableTrace_upper_saturation
#print axioms Conjectures.Erdos.P931.comparable_complete_extremes
#print axioms Conjectures.Erdos.P931.comparable_full_extremes_rigid
#print axioms Conjectures.Erdos.P931.comparable_equal_width_rigid
