module
public import Conjectures.Erdos.P931.UpperEndpointRealProjective

/-! Independently chosen real arithmetic progressions on both
targets reduce to consecutive labels via actual affine maps. -/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial FiberNewtonTrace LowerEndpoint ProjectiveTransport
noncomputable section

def upperAPLabels (q : ℕ) (a h : ℂ) : Finset ℂ :=
  (Finset.range q).image (fun i : ℕ=>a+h*(i:ℂ))

def upperAPShift (a h : ℂ) : ℂ := -(h⁻¹*a)

theorem upperAP_image (q : ℕ) (a h : ℂ) (hh : h≠0) :
    (upperAPLabels q a h).image (fun c=>h⁻¹*c+upperAPShift a h)=
      consecutiveLabels (K:=ℂ) q := by
  unfold upperAPLabels consecutiveLabels
  rw [Finset.image_image]
  have he (i : ℕ) : h⁻¹*(a+h*(i:ℂ))+upperAPShift a h=(i:ℂ) := by
    unfold upperAPShift
    field_simp [hh]; ring
  change (Finset.range q).image (fun i : ℕ=>h⁻¹*(a+h*(i:ℂ))+upperAPShift a h)=
    (Finset.range q).image (fun i : ℕ=>(i:ℂ))
  exact congrArg (fun f : ℕ→ℂ=>(Finset.range q).image f) (funext he)

theorem noUpperRealProjectiveAP
    (f g : RatFunc ℂ) (n r : ℕ) (hr : 2≤r) (hn : r≤n)
    (hf : ∀ c : ℂ,f≠RatFunc.C c) (hg : ∀ c : ℂ,g≠RatFunc.C c)
    (hfre : conjRat f=f) (hgre : conjRat g=g)
    (a h b j : ℂ) (ha : a.im=0) (hhre : h.im=0) (hb : b.im=0) (hjre : j.im=0)
    (hh : h≠0) (hj : j≠0)
    (hp : pPoles f=pPoles g)
    (hbase : ∃ base : Point ℂ,realPoint base ∧ base∈pPoles f)
    (hForders : ∀ P∈pPoles f,∀ Q∈pPoles f,polePart P f=polePart Q f)
    (hGorders : ∀ P∈pPoles g,∀ Q∈pPoles g,polePart P g=polePart Q g)
    (hbudget : (pPoles f).card+(upperExclusive f g
      (upperAPLabels (n+1) a h) (upperAPLabels (r+1) b j)).card≤2)
    (hRatio : ∀ P∈pPoles f,(r:ℤ)*polePart P g=(n+1:ℤ)*polePart P f) :
    False := by
  let F := affine h⁻¹ (upperAPShift a h) f
  let G := affine j⁻¹ (upperAPShift b j) g
  have hhi : h⁻¹≠0 := inv_ne_zero hh
  have hji : j⁻¹≠0 := inv_ne_zero hj
  have hhire : (h⁻¹).im=0 := by
    apply (conjAe_fixed_iff _).mp
    rw [map_inv₀,(conjAe_fixed_iff h).mpr hhre]
  have hjire : (j⁻¹).im=0 := by
    apply (conjAe_fixed_iff _).mp
    rw [map_inv₀,(conjAe_fixed_iff j).mpr hjre]
  have hsF : (upperAPShift a h).im=0 := by
    apply (conjAe_fixed_iff _).mp
    unfold upperAPShift
    rw [map_neg,map_mul,(conjAe_fixed_iff h⁻¹).mpr hhire,(conjAe_fixed_iff a).mpr ha]
  have hsG : (upperAPShift b j).im=0 := by
    apply (conjAe_fixed_iff _).mp
    unfold upperAPShift
    rw [map_neg,map_mul,(conjAe_fixed_iff j⁻¹).mpr hjire,(conjAe_fixed_iff b).mpr hb]
  have hpF : pPoles F=pPoles f := affine_pPoles _ _ hhi f hf
  have hpG : pPoles G=pPoles g := affine_pPoles _ _ hji g hg
  have hpartF (P : Point ℂ) : polePart P F=polePart P f := affine_polePart _ _ hhi f hf P
  have hpartG (P : Point ℂ) : polePart P G=polePart P g := affine_polePart _ _ hji g hg P
  have hmarkF : pMarks F (consecutiveLabels (K:=ℂ) (n+1))=pMarks f (upperAPLabels (n+1) a h) := by
    rw [← upperAP_image (n+1) a h hh]
    exact affine_pMarks _ _ hhi f hf _
  have hmarkG : pMarks G (consecutiveLabels (K:=ℂ) (r+1))=pMarks g (upperAPLabels (r+1) b j) := by
    rw [← upperAP_image (r+1) b j hj]
    exact affine_pMarks _ _ hji g hg _
  apply noUpperRealProjective F G n r hr hn (affine_nonConstant _ _ hhi f hf)
    (affine_nonConstant _ _ hji g hg) (affine_fixed _ _ hhire hsF f hfre)
    (affine_fixed _ _ hjire hsG g hgre) (hpF.trans (hp.trans hpG.symm))
  · simpa only [hpF] using hbase
  · intro P hP Q hQ
    rw [hpartF P,hpartF Q]
    exact hForders P (hpF ▸ hP) Q (hpF ▸ hQ)
  · intro P hP Q hQ
    rw [hpartG P,hpartG Q]
    exact hGorders P (hpG ▸ hP) Q (hpG ▸ hQ)
  · simpa only [upperExclusive,hpF,hmarkF,hmarkG] using hbudget
  · intro P hP
    rw [hpartF P,hpartG P]
    exact hRatio P (hpF ▸ hP)

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.noUpperRealProjectiveAP
