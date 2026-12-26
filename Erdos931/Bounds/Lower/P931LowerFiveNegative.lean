module
public import Erdos931.Bounds.Lower.P931LowerFiveDiscriminant

public section
noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931.FiberNewtonTrace
open Conjectures.Erdos.P931.LowerEndpoint Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.UpperEndpoint

/-- Negating both target coordinates does not change the generated field. -/
theorem neg_affine_generates (f g : RatFunc ℂ)
    (hgen : IntermediateField.adjoin ℂ ({f,g} : Set (RatFunc ℂ))=⊤) :
    IntermediateField.adjoin ℂ ({affine (-1) 0 f,affine (-1) 0 g} : Set (RatFunc ℂ))=⊤ := by
  let A := IntermediateField.adjoin ℂ ({affine (-1) 0 f,affine (-1) 0 g} : Set (RatFunc ℂ))
  have hf : affine (-1) 0 f∈A := IntermediateField.subset_adjoin _ _ (by simp)
  have hg : affine (-1) 0 g∈A := IntermediateField.subset_adjoin _ _ (by simp)
  have hneg (z : RatFunc ℂ) : affine (-1) 0 z=-z := by simp [affine]
  have hF : f∈A := by rw [hneg] at hf; simpa using A.neg_mem hf
  have hG : g∈A := by rw [hneg] at hg; simpa using A.neg_mem hg
  apply top_unique
  rw [← hgen]
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl|hx
  · exact hF
  · rw [Set.mem_singleton_iff] at hx
    rwa [hx]

/-- The signed labels used in the original shared-prime curve reduction
are transported to the positive labels without losing primitivity. -/
theorem lowerFive_negative_projective_of_discriminant_inputs
    (f g : RatFunc ℂ)
    (hf : ∀ c : ℂ,f≠RatFunc.C c) (hg : ∀ c : ℂ,g≠RatFunc.C c)
    (hfre : conjRat f=f) (hgre : conjRat g=g)
    (hp : pPoles f=pPoles g)
    (hbase : ∃ base : Point ℂ,realPoint base ∧ base∈pPoles f)
    (hForders : ∀ P∈pPoles f,∀ Q∈pPoles f,polePart P f=polePart Q f)
    (hGorders : ∀ P∈pPoles g,∀ Q∈pPoles g,polePart P g=polePart Q g)
    (hbudget : (pPoles f).card+(upperExclusive f g
      ((Finset.range 5).image (fun a : ℕ => -(a:ℂ)))
      ((Finset.range 3).image (fun a : ℕ => -(a:ℂ)))).card≤2)
    (hRatio : ∀ P∈pPoles f,(4:ℤ)*polePart P f=(3:ℤ)*polePart P g)
    (hgen : IntermediateField.adjoin ℂ ({f,g} : Set (RatFunc ℂ))=⊤)
    (hcritical : ∀ F G : RatFunc ℂ, F.denom=1 → G.denom=1 →
      0<F.num.natDegree → 0<G.num.natDegree →
      IntermediateField.adjoin ℂ ({F,G} : Set (RatFunc ℂ))=⊤ →
      ∀ y∈criticalValues G.num,
      criticalCharge G.num y≤rootMultiplicity y (fibreCollisionResultant F.num G.num))
    (hinfty : ∀ F G : RatFunc ℂ, F.denom=1 → G.denom=1 →
      0<F.num.natDegree → 0<G.num.natDegree →
      IntermediateField.adjoin ℂ ({F,G} : Set (RatFunc ℂ))=⊤ →
      5*F.num.natDegree=3*G.num.natDegree+F.num.natDegree →
      (fibreCollisionResultant F.num G.num).natDegree≤
        F.num.natDegree*(G.num.natDegree-1)-(F.num.natDegree/3-1)) : False := by
  let F := affine (-1) 0 f
  let G := affine (-1) 0 g
  have hne : (-1:ℂ)≠0 := by norm_num
  have hpF : pPoles F=pPoles f := affine_pPoles _ _ hne f hf
  have hpG : pPoles G=pPoles g := affine_pPoles _ _ hne g hg
  have hpartF (P : Point ℂ) : polePart P F=polePart P f := affine_polePart _ _ hne f hf P
  have hpartG (P : Point ℂ) : polePart P G=polePart P g := affine_polePart _ _ hne g hg P
  have himage (r : ℕ) : ((Finset.range r).image (fun a : ℕ => -(a:ℂ))).image
      (fun c => (-1:ℂ)*c+0) = consecutiveLabels (K:=ℂ) r := by
    rw [Finset.image_image]
    simp [consecutiveLabels,Function.comp_def]
  have hmarkF : pMarks F (consecutiveLabels (K:=ℂ) 5)=
      pMarks f ((Finset.range 5).image (fun a : ℕ => -(a:ℂ))) := by
    rw [← himage]
    exact affine_pMarks _ _ hne f hf _
  have hmarkG : pMarks G (consecutiveLabels (K:=ℂ) 3)=
      pMarks g ((Finset.range 3).image (fun a : ℕ => -(a:ℂ))) := by
    rw [← himage]
    exact affine_pMarks _ _ hne g hg _
  apply lowerFive_real_projective_of_discriminant_inputs F G
    (affine_nonConstant _ _ hne f hf)
    (affine_nonConstant _ _ hne g hg) (affine_fixed _ _ (by simp) (by simp) f hfre)
    (affine_fixed _ _ (by simp) (by simp) g hgre) (hpF.trans (hp.trans hpG.symm))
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
  · exact neg_affine_generates f g hgen
  · exact hcritical
  · exact hinfty
end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.neg_affine_generates
#print axioms P931.UpstreamCurve.lowerFive_negative_projective_of_discriminant_inputs
