module
public import Conjectures.Erdos.P931.UpperEndpointProjectiveShape

public section
noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931.FiberNewtonTrace
open Conjectures.Erdos.P931.LowerEndpoint Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.UpperEndpoint

/-! The already-verified real chart/shift from the upper endpoint,
factored out for arbitrary real marked sets and both endpoint ratios. -/
theorem normalizeRealProjectivePair (f g : RatFunc ℂ) (S T : Finset ℂ)
    (hS : ∀ c∈S,c.im=0) (hT : ∀ c∈T,c.im=0)
    (hf : ∀ c : ℂ,f≠RatFunc.C c) (hg : ∀ c : ℂ,g≠RatFunc.C c)
    (hfre : conjRat f=f) (hgre : conjRat g=g)
    (hp : pPoles f=pPoles g)
    (hbase : ∃ base : Point ℂ,realPoint base ∧ base∈pPoles f)
    (hForders : ∀ P∈pPoles f,∀ Q∈pPoles f,polePart P f=polePart Q f)
    (hGorders : ∀ P∈pPoles g,∀ Q∈pPoles g,polePart P g=polePart Q g)
    (hbudget : (pPoles f).card+(upperExclusive f g S T).card≤2) :
    ∃ F G : RatFunc ℂ, ∃ e : Point ℂ → Point ℂ,
      (∀ c, F≠RatFunc.C c) ∧ (∀ c, G≠RatFunc.C c) ∧ conjRat F=F ∧ conjRat G=G ∧
      pPoles F=pPoles G ∧ none∈pPoles F ∧
      (∀ P∈pPoles F,∀ Q∈pPoles F,polePart P F=polePart Q F) ∧
      (∀ P∈pPoles G,∀ Q∈pPoles G,polePart P G=polePart Q G) ∧
      upperSpecial F G S T⊆{none,some 0} ∧
      (∀ P, P∈pPoles F↔e P∈pPoles f) ∧
      (∀ P, polePart P F=polePart (e P) f) ∧
      (∀ P, P∈pPoles G↔e P∈pPoles g) ∧
      (∀ P, polePart P G=polePart (e P) g) := by
  classical
  obtain ⟨base,hreal,hb⟩ := hbase
  let f' := parameterChange base f
  let g' := parameterChange base g
  have hf0 : f≠0 := by simpa only [map_zero] using hf 0
  have hg0 : g≠0 := by simpa only [map_zero] using hg 0
  have hf'0 : f'≠0 := (_root_.map_ne_zero (parameterChange base)).mpr hf0
  have hg'0 : g'≠0 := (_root_.map_ne_zero (parameterChange base)).mpr hg0
  have hfnc : ∀ c : ℂ,f'≠RatFunc.C c := parameterChange_nonConstant base f hf
  have hgnc : ∀ c : ℂ,g'≠RatFunc.C c := parameterChange_nonConstant base g hg
  have hf're : conjRat f'=f' := parameterChange_fixed base hreal f hfre
  have hg're : conjRat g'=g' := parameterChange_fixed base hreal g hgre
  have pf : (pPoles f').map (pointChange base).toEmbedding=pPoles f := pPoles_change base hf0
  have pg : (pPoles g').map (pointChange base).toEmbedding=pPoles g := pPoles_change base hg0
  have hp' : pPoles f'=pPoles g' :=
    (Finset.map_injective (pointChange base).toEmbedding) (pf.trans (hp.trans pg.symm))
  have hspecial := upperSpecial_change base f g hf hg S T
  have hcard : (upperSpecial f' g' S T).card≤2 := by
    have hh := congrArg Finset.card hspecial
    rw [Finset.card_map] at hh
    rw [hh]
    exact (Finset.card_union_le _ _).trans hbudget
  have hi' : none∈pPoles f' := by
    apply (mem_map_equiv_iff _ _ _ pf none).mpr
    rwa [pointChange_infinity]
  obtain ⟨t,ht,htshape⟩ := selectRealSecond (upperSpecial f' g' S T)
    (Finset.mem_union.mpr (Or.inl hi')) hcard
    (upperSpecial_stable f' g' hf're hg're hfnc hgnc S T hS hT)
  let F := upperShift t f'
  let G := upperShift t g'
  have hpF : (pPoles F).map (upperShiftPoint t).toEmbedding=pPoles f' := upperShift_poles t f' hf'0
  have hpG : (pPoles G).map (upperShiftPoint t).toEmbedding=pPoles g' := upperShift_poles t g' hg'0
  have hpFG : pPoles F=pPoles G :=
    (Finset.map_injective (upperShiftPoint t).toEmbedding) (hpF.trans (hp'.trans hpG.symm))
  have hFnc : ∀ c : ℂ,F≠RatFunc.C c := upperShift_nonconstant t f' hfnc
  have hGnc : ∀ c : ℂ,G≠RatFunc.C c := upperShift_nonconstant t g' hgnc
  have hFre : conjRat F=F := upperShift_fixed t ht f' hf're
  have hGre : conjRat G=G := upperShift_fixed t ht g' hg're
  have hshape : upperSpecial F G S T⊆{none,some 0} :=
    upperShift_special_zero t f' g' hfnc hgnc S T htshape
  let e (P : Point ℂ) := pointChange base (upperShiftPoint t P)
  have heF (P : Point ℂ) : P∈pPoles F↔e P∈pPoles f :=
    (mem_map_equiv_iff _ _ _ hpF P).trans (mem_map_equiv_iff _ _ _ pf (upperShiftPoint t P))
  have heG (P : Point ℂ) : P∈pPoles G↔e P∈pPoles g :=
    (mem_map_equiv_iff _ _ _ hpG P).trans (mem_map_equiv_iff _ _ _ pg (upperShiftPoint t P))
  have hpartF (P : Point ℂ) : polePart P F=polePart (e P) f :=
    (upperShift_polePart t P f' hf'0).trans (polePart_change base (upperShiftPoint t P) hf0)
  have hpartG (P : Point ℂ) : polePart P G=polePart (e P) g :=
    (upperShift_polePart t P g' hg'0).trans (polePart_change base (upperShiftPoint t P) hg0)
  have hinf : none∈pPoles F := by
    apply (heF none).mpr
    simpa only [e,upperShiftPoint_infty,pointChange_infinity] using hb
  have hFord : ∀ P∈pPoles F,∀ Q∈pPoles F,polePart P F=polePart Q F := by
    intro P hP Q hQ
    rw [hpartF P,hpartF Q]
    exact hForders _ ((heF P).mp hP) _ ((heF Q).mp hQ)
  have hGord : ∀ P∈pPoles G,∀ Q∈pPoles G,polePart P G=polePart Q G := by
    intro P hP Q hQ
    rw [hpartG P,hpartG Q]
    exact hGorders _ ((heG P).mp hP) _ ((heG Q).mp hQ)
  exact ⟨F,G,e,hFnc,hGnc,hFre,hGre,hpFG,hinf,hFord,hGord,hshape,heF,hpartF,heG,hpartG⟩

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.normalizeRealProjectivePair
