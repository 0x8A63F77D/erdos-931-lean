module
public import Erdos931.Geometry.Projective.P931RealProjectivePrimitive
public import Erdos931.Bounds.Lower.P931LowerFivePartial
public import Erdos931.Bounds.Lower.LowerEndpointDiscriminantClosure

public section
noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931.FiberNewtonTrace
open Conjectures.Erdos.P931.LowerEndpoint Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.UpperEndpoint

/-- The normalized polynomial case consumes exactly the two remaining
discriminant estimates; the other lower-endpoint cases are already closed. -/
theorem actualFive_excludes_of_discriminant_inputs
    (F G : RatFunc ℂ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hGre : conjRat G=G)
    (hgen : IntermediateField.adjoin ℂ ({F,G} : Set (RatFunc ℂ))=⊤)
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) 5,a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) 3,a∈(G.num-C i*G.denom).roots)
    (hend : 5*F.num.natDegree=3*G.num.natDegree+F.num.natDegree)
    (hcritical : ∀ y∈criticalValues G.num,
      criticalCharge G.num y≤rootMultiplicity y (fibreCollisionResultant F.num G.num))
    (hinfty : (fibreCollisionResultant F.num G.num).natDegree≤
      F.num.natDegree*(G.num.natDegree-1)-(F.num.natDegree/3-1)) : False := by
  apply actualFive_excludes_of_collision_budget F G hFroots hGroots hF hG hmode hGre hshare hend
  intro hfd hgd
  have hfpos : 0<F.num.natDegree := by omega
  have hgpos : 0<G.num.natDegree := by omega
  exact fiveCollision_budget_of_degree F G hfpos hend
    (fiveCollision_add_ramification_le_degree F G hfd hgd hfpos hgpos hgen hshare hend hcritical) hinfty

/-- Actual real projective 5+3 endpoint, keeping primitive generation
through both parameter changes. The hypotheses on critical values
and infinity are the two pending polynomial lemmas, not a geometry
or finite witness assumption. -/
theorem lowerFive_real_projective_of_discriminant_inputs
    (f g : RatFunc ℂ)
    (hf : ∀ c : ℂ,f≠RatFunc.C c) (hg : ∀ c : ℂ,g≠RatFunc.C c)
    (hfre : conjRat f=f) (hgre : conjRat g=g)
    (hp : pPoles f=pPoles g)
    (hbase : ∃ base : Point ℂ,realPoint base ∧ base∈pPoles f)
    (hForders : ∀ P∈pPoles f,∀ Q∈pPoles f,polePart P f=polePart Q f)
    (hGorders : ∀ P∈pPoles g,∀ Q∈pPoles g,polePart P g=polePart Q g)
    (hbudget : (pPoles f).card+(upperExclusive f g
      (consecutiveLabels (K:=ℂ) 5) (consecutiveLabels (K:=ℂ) 3)).card≤2)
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
  have hre (r : ℕ) : ∀ c∈consecutiveLabels (K:=ℂ) r,c.im=0 := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    exact Complex.natCast_im i
  obtain ⟨F,G,e,hF,hG,hFre,hGre,hp',hi,hFord,hGord,hshape,heF,hpartF,heG,hpartG,hgen'⟩ :=
    normalizeRealProjectivePrimitivePair f g _ _ (hre _) (hre _) hf hg hfre hgre hp hbase hForders hGorders hgen hbudget
  have hr : (4:ℤ)*polePart none F=(3:ℤ)*polePart none G := by
    rw [hpartF,hpartG]
    exact hRatio _ ((heF none).mp hi)
  obtain ⟨hFr,hGr,hFd,hGd,hm,hshare,hend⟩ :=
    lowerNormalizedProjectiveData F G 4 3 (by decide) hF hG hp' hi hFord hGord hshape hr
  apply actualFive_excludes_of_collision_budget F G hFr hGr hFd hGd hm hGre hshare hend
  intro hfd hgd
  have hfpos : 0<F.num.natDegree := by omega
  have hgpos : 0<G.num.natDegree := by omega
  exact fiveCollision_budget_of_degree F G hfpos hend
    (fiveCollision_add_ramification_le_degree F G hfd hgd hfpos hgpos hgen' hshare hend
      (hcritical F G hfd hgd hfpos hgpos hgen'))
    (hinfty F G hfd hgd hfpos hgpos hgen' hend)

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.actualFive_excludes_of_discriminant_inputs
#print axioms P931.UpstreamCurve.lowerFive_real_projective_of_discriminant_inputs
