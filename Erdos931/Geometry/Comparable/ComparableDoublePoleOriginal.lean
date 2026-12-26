module
public import Erdos931.Geometry.Comparable.ComparableDoublePoleProjective

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint UpperEndpoint ProjectiveTransport
open scoped BigOperators

/-- Original starting coordinates on a nonpolar unbounded set,
with the true nonoverlap condition on the earlier block. -/
@[expose] def comparableOriginalEscape (f g : RatFunc ℂ) (k : ℕ) : Prop :=
  ∀ K : ℝ, ∃ z : ℂ,∃ u v : ℝ,
    0≤u ∧ u+k≤v ∧ K<v ∧ f.denom.eval z≠0 ∧ g.denom.eval z≠0 ∧
    normalizedMapAt f z=(u:ℂ) ∧ normalizedMapAt g z=(v:ℂ)

/-- A constant shift has no new finite poles at an actual regular
point, and its normalized map value is the shifted original value. -/
theorem comparableShift_eval (f : RatFunc ℂ) (z c : ℂ)
    (h : f.denom.eval z≠0) :
    (affine 1 c f).denom.eval z≠0 ∧
      normalizedMapAt (affine 1 c f) z=normalizedMapAt f z+c := by
  have he : affine 1 c f=f+RatFunc.C c := by simp [affine]
  rw [he]
  constructor
  · intro hz
    have h' := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (RingHom.id ℂ) z
      (RatFunc.denom_add_dvd f (RatFunc.C c)) hz
    rw [eval₂_id,eval_mul,RatFunc.denom_C,eval_one,mul_one] at h'
    exact h h'
  · change RatFunc.eval (RingHom.id ℂ) z (f+RatFunc.C c)=_
    rw [RatFunc.eval_add _ _ h (by simp),RatFunc.eval_C,RingHom.id_apply]
    rfl

/-- Positive ordered nonoverlapping starts remain positive and
strictly ordered after independent centering of their marked labels. -/
theorem comparableOriginalEscape_centered (f g : RatFunc ℂ) (k l : ℕ)
    (hk : 3≤k) (hl : 3≤l) (hgo : comparableOriginalEscape f g k) :
    comparableOrderedEscape (affine 1 (comparableOuter k:ℂ) f)
      (affine 1 (comparableOuter l:ℂ) g) := by
  intro K
  obtain ⟨z,u,v,hu,huv,hv,hf,hg,hU,hV⟩ := hgo K
  have hr := comparableOuter_ge_one k hk
  have hs := comparableOuter_ge_one l hl
  have hu' : 0≤u+comparableOuter k := by linarith
  have huv' : u+comparableOuter k<v+comparableOuter l := by
    have hk' : (3:ℝ)≤(k:ℝ) := by exact_mod_cast hk
    have hl' : (3:ℝ)≤(l:ℝ) := by exact_mod_cast hl
    dsimp only [comparableOuter]
    linarith only [huv,hk',hl']
  have hv' : K<v+comparableOuter l := by linarith
  obtain ⟨hf',hFu⟩ := comparableShift_eval f z (comparableOuter k:ℂ) hf
  obtain ⟨hg',hGv⟩ := comparableShift_eval g z (comparableOuter l:ℂ) hg
  exact ⟨z,u+comparableOuter k,v+comparableOuter l,hu',huv',hv',hf',hg',
    by rw [hFu,hU,Complex.ofReal_add],by rw [hGv,hV,Complex.ofReal_add]⟩

/-- Equal-degree double-pole exclusion directly on the original
negative integer labels. The two pole positions have already been
sent to infinity and zero; the targets have not been centered. -/
theorem noComparableDoublePole_projective_original
    (f g : RatFunc ℂ) (k l : ℕ) (hl : 3≤l) (hkl : l≤k)
    (hPF : pPoles f={none,some (0:ℂ)})
    (hPG : pPoles g=pPoles f)
    (hpartF : polePart none f=polePart (some (0:ℂ)) f)
    (hpartG : polePart none g=polePart (some (0:ℂ)) g)
    (hdeg : pDegree f=pDegree g)
    (hFre : conjRat f=f) (hGre : conjRat g=g)
    (hmark : pMarks f ((Finset.range k).image (fun v : ℕ=> -(v:ℂ))) =
      pMarks g ((Finset.range l).image (fun v : ℕ=> -(v:ℂ))))
    (hgo : comparableOriginalEscape f g k) : False := by
  obtain ⟨hFM,hm,_⟩ := comparableDoublePole_projective_shape f hPF hpartF
  obtain ⟨hGM,hn,_⟩ := comparableDoublePole_projective_shape g (hPG.trans hPF) hpartG
  have hf : f.denom.natDegree<f.num.natDegree := by omega
  have hg : g.denom.natDegree<g.num.natDegree := by omega
  have hfn : ∀ c : ℂ,f≠RatFunc.C c := TripleProjective.infinityMap_nonConstant ⟨f,hf⟩
  have hgn : ∀ c : ℂ,g≠RatFunc.C c := TripleProjective.infinityMap_nonConstant ⟨g,hg⟩
  let F := affine 1 (comparableOuter k:ℂ) f
  let G := affine 1 (comparableOuter l:ℂ) g
  have hpF : pPoles F=pPoles f := affine_pPoles _ _ one_ne_zero f hfn
  have hpG : pPoles G=pPoles g := affine_pPoles _ _ one_ne_zero g hgn
  have hpoF (P : Point ℂ) : polePart P F=polePart P f := affine_polePart _ _ one_ne_zero f hfn P
  have hpoG (P : Point ℂ) : polePart P G=polePart P g := affine_polePart _ _ one_ne_zero g hgn P
  have hdF : pDegree F=pDegree f := affine_pDegree _ _ one_ne_zero f hfn
  have hdG : pDegree G=pDegree g := affine_pDegree _ _ one_ne_zero g hgn
  have hmkF : pMarks F ((comparableCentered k).image (fun x : ℝ=>(x:ℂ))) =
      pMarks f ((Finset.range k).image (fun v : ℕ=> -(v:ℂ))) := by
    rw [← comparableCentered_image_negative]
    simpa only [one_mul] using affine_pMarks (1:ℂ) (comparableOuter k:ℂ) one_ne_zero f hfn
      ((Finset.range k).image (fun v : ℕ=> -(v:ℂ)))
  have hmkG : pMarks G ((comparableCentered l).image (fun x : ℝ=>(x:ℂ))) =
      pMarks g ((Finset.range l).image (fun v : ℕ=> -(v:ℂ))) := by
    rw [← comparableCentered_image_negative]
    simpa only [one_mul] using affine_pMarks (1:ℂ) (comparableOuter l:ℂ) one_ne_zero g hgn
      ((Finset.range l).image (fun v : ℕ=> -(v:ℂ)))
  exact noComparableDoublePole_projective F G k l hl hkl (hpF.trans hPF)
    (hpG.trans (hPG.trans hpF.symm))
    ((hpoF none).trans (hpartF.trans (hpoF _).symm))
    ((hpoG none).trans (hpartG.trans (hpoG _).symm))
    (hdF.trans (hdeg.trans hdG.symm))
    (affine_fixed _ _ (by simp) (by simp) f hFre)
    (affine_fixed _ _ (by simp) (by simp) g hGre)
    (hmkF.trans (hmark.trans hmkG.symm))
    (comparableOriginalEscape_centered f g k l (hl.trans hkl) hl hgo)

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparableShift_eval
#print axioms Conjectures.Erdos.P931.comparableOriginalEscape_centered
#print axioms Conjectures.Erdos.P931.noComparableDoublePole_projective_original
