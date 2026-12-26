module
public import Erdos931.Geometry.Comparable.ComparableDoublePoleEscape

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint UpperEndpoint ProjectiveTransport

/-- Actual equal-degree exclusion for two common real poles in any
parameter chart and the original negative integer labels. Only one
real pole needs to be specified; the other follows from conjugation
and the two-pole budget. -/
theorem noComparableDoublePole_real_projective
    (f g : RatFunc ℂ) (k l : ℕ) (hl : 3≤l) (hkl : l≤k)
    (hf : ∀ c : ℂ,f≠RatFunc.C c) (hg : ∀ c : ℂ,g≠RatFunc.C c)
    (hfre : conjRat f=f) (hgre : conjRat g=g)
    (hp : pPoles f=pPoles g)
    (hbase : ∃ base : Point ℂ,realPoint base ∧ base∈pPoles f)
    (hForders : ∀ P∈pPoles f,∀ Q∈pPoles f,polePart P f=polePart Q f)
    (hGorders : ∀ P∈pPoles g,∀ Q∈pPoles g,polePart P g=polePart Q g)
    (hcard : (pPoles f).card=2)
    (hdeg : pDegree f=pDegree g)
    (hm : pMarks f ((Finset.range k).image (fun v : ℕ=> -(v:ℂ))) =
      pMarks g ((Finset.range l).image (fun v : ℕ=> -(v:ℂ))))
    (hgo : comparableProjectiveEscape f g k) : False := by
  classical
  obtain ⟨base,hreal,hb⟩ := hbase
  let S := (Finset.range k).image (fun v : ℕ=> -(v:ℂ))
  let T := (Finset.range l).image (fun v : ℕ=> -(v:ℂ))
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
  have hi' : none∈pPoles f' := by
    apply (mem_map_equiv_iff _ _ _ pf none).mpr
    rwa [pointChange_infinity]
  have hc' : (pPoles f').card=2 := by
    rw [← hcard,← pf,Finset.card_map]
  obtain ⟨t,ht,htshape⟩ := selectRealSecond (pPoles f') hi' hc'.le
    (conjPoles_stable f' hf're)
  have hshape' : pPoles f'={none,some t} :=
    Finset.eq_of_subset_of_card_le htshape (by rw [hc']; simp)
  let F := upperShift t f'
  let G := upperShift t g'
  have hpF : (pPoles F).map (upperShiftPoint t).toEmbedding=pPoles f' := upperShift_poles t f' hf'0
  have hpG : (pPoles G).map (upperShiftPoint t).toEmbedding=pPoles g' := upperShift_poles t g' hg'0
  have hpFG : pPoles F=pPoles G :=
    (Finset.map_injective (upperShiftPoint t).toEmbedding) (hpF.trans (hp'.trans hpG.symm))
  have hFnc : ∀ c : ℂ,F≠RatFunc.C c := upperShift_nonconstant t f' hfnc
  have hGnc : ∀ c : ℂ,G≠RatFunc.C c := upperShift_nonconstant t g' hgnc
  have hF0 : F≠0 := by simpa only [map_zero] using hFnc 0
  have hFre : conjRat F=F := upperShift_fixed t ht f' hf're
  have hGre : conjRat G=G := upperShift_fixed t ht g' hg're
  have hshape : pPoles F={none,some 0} := by
    apply (Finset.map_injective (upperShiftPoint t).toEmbedding)
    rw [hpF,hshape',Finset.map_insert,Finset.map_singleton]
    simp only [Equiv.coe_toEmbedding,upperShiftPoint_infty,upperShiftPoint_zero]
  let e (P : Point ℂ) := pointChange base (upperShiftPoint t P)
  have heF (P : Point ℂ) : P∈pPoles F↔e P∈pPoles f :=
    (mem_map_equiv_iff _ _ _ hpF P).trans (mem_map_equiv_iff _ _ _ pf (upperShiftPoint t P))
  have heG (P : Point ℂ) : P∈pPoles G↔e P∈pPoles g :=
    (mem_map_equiv_iff _ _ _ hpG P).trans (mem_map_equiv_iff _ _ _ pg (upperShiftPoint t P))
  have hpartF (P : Point ℂ) : polePart P F=polePart (e P) f :=
    (upperShift_polePart t P f' hf'0).trans (polePart_change base (upperShiftPoint t P) hf0)
  have hpartG (P : Point ℂ) : polePart P G=polePart (e P) g :=
    (upperShift_polePart t P g' hg'0).trans (polePart_change base (upperShiftPoint t P) hg0)
  have hinf : none∈pPoles F := by rw [hshape]; simp
  have hzero : some (0:ℂ)∈pPoles F := by rw [hshape]; simp
  have hFord : polePart none F=polePart (some 0) F := by
    rw [hpartF,hpartF]
    exact hForders _ ((heF _).mp hinf) _ ((heF _).mp hzero)
  have hGord : polePart none G=polePart (some 0) G := by
    rw [hpartG,hpartG]
    exact hGorders _ ((heG _).mp (hpFG ▸ hinf)) _ ((heG _).mp (hpFG ▸ hzero))
  have hdegF : pDegree F=pDegree f := by
    change pDegree (parameterChange (some (0:ℂ)) (parameterChange (some t) f'))=_
    rw [pDegree_change _ ((_root_.map_ne_zero (parameterChange (some t))).mpr hf'0),
      pDegree_change _ hf'0,pDegree_change _ hf0]
  have hdegG : pDegree G=pDegree g := by
    change pDegree (parameterChange (some (0:ℂ)) (parameterChange (some t) g'))=_
    rw [pDegree_change _ ((_root_.map_ne_zero (parameterChange (some t))).mpr hg'0),
      pDegree_change _ hg'0,pDegree_change _ hg0]
  have hm' : pMarks f' S=pMarks g' T :=
    (Finset.map_injective (pointChange base).toEmbedding)
      ((pMarks_change base hf S).trans (hm.trans (pMarks_change base hg T).symm))
  have hm'' : pMarks F S=pMarks G T :=
    (Finset.map_injective (upperShiftPoint t).toEmbedding)
      ((upperShift_marks t f' hfnc S).trans (hm'.trans (upperShift_marks t g' hgnc T).symm))
  have hgo' := comparableProjectiveEscape_parameterChange base f g k hf hg hgo
  have hgo'' := comparableProjectiveEscape_upperShift t f' g' k hfnc hgnc hgo'
  exact noComparableDoublePole_projective_original F G k l hl hkl hshape hpFG.symm
    hFord hGord (hdegF.trans (hdeg.trans hdegG.symm)) hFre hGre hm''
    (comparableProjectiveEscape_finite F G k hFnc hGnc ((mem_pPoles _ hF0 _).mp hinf) hgo'')

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.noComparableDoublePole_real_projective
