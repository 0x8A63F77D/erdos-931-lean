module
public import Erdos931.Geometry.Comparable.ComparableSinglePoleProjective
public import Erdos931.Geometry.Comparable.ComparableDoublePoleDispatch

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint UpperEndpoint ProjectiveTransport

/-- The one-pole comparable branch is independent of the chosen
parameter chart. Move its unique real pole to infinity and transport the
original arithmetic marks and nonoverlapping positive escape. -/
theorem noComparableSinglePole_real_projective
    (f g : RatFunc ℂ) (k l : ℕ) (hl : 3≤l) (hkl : l≤k)
    (hf : ∀ c : ℂ,f≠RatFunc.C c) (hg : ∀ c : ℂ,g≠RatFunc.C c)
    (hp : pPoles f=pPoles g)
    (hbase : ∃ base : Point ℂ,realPoint base ∧ base∈pPoles f)
    (hcard : (pPoles f).card=1)
    (hdeg : pDegree f=pDegree g)
    (hb : ((pMarks f ((Finset.range k).image (fun j : ℕ=> -(j:ℂ))) \ pMarks g ((Finset.range l).image (fun j : ℕ=> -(j:ℂ)))) ∪
      (pMarks g ((Finset.range l).image (fun j : ℕ=> -(j:ℂ))) \ pMarks f ((Finset.range k).image (fun j : ℕ=> -(j:ℂ))))).card≤1)
    (hgo : comparableProjectiveEscape f g k) : False := by
  classical
  obtain ⟨base,hreal,hb'⟩ := hbase
  let S := (Finset.range k).image (fun j : ℕ=> -(j:ℂ))
  let T := (Finset.range l).image (fun j : ℕ=> -(j:ℂ))
  let F := parameterChange base f
  let G := parameterChange base g
  have hf0 : f≠0 := by simpa only [map_zero] using hf 0
  have hg0 : g≠0 := by simpa only [map_zero] using hg 0
  have hF0 : F≠0 := (_root_.map_ne_zero (parameterChange base)).mpr hf0
  have hG0 : G≠0 := (_root_.map_ne_zero (parameterChange base)).mpr hg0
  have hFnc : ∀ c : ℂ,F≠RatFunc.C c := parameterChange_nonConstant base f hf
  have hGnc : ∀ c : ℂ,G≠RatFunc.C c := parameterChange_nonConstant base g hg
  have pf : (pPoles F).map (pointChange base).toEmbedding=pPoles f := pPoles_change base hf0
  have pg : (pPoles G).map (pointChange base).toEmbedding=pPoles g := pPoles_change base hg0
  have hp' : pPoles G=pPoles F :=
    (Finset.map_injective (pointChange base).toEmbedding) (pg.trans (hp.symm.trans pf.symm))
  have hi' : none∈pPoles F := by
    apply (mem_map_equiv_iff _ _ _ pf none).mpr
    rwa [pointChange_infinity]
  have hcard' : (pPoles F).card=1 := by rw [← hcard,← pf,Finset.card_map]
  have hPF : pPoles F={none} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hi')
    rw [hcard',Finset.card_singleton]
  have hdeg' : pDegree F=pDegree G := by
    change pDegree (parameterChange base f)=pDegree (parameterChange base g)
    rw [pDegree_change _ hf0,pDegree_change _ hg0,hdeg]
  have hmarksF : (pMarks F S).map (pointChange base).toEmbedding=pMarks f S :=
    pMarks_change base hf S
  have hmarksG : (pMarks G T).map (pointChange base).toEmbedding=pMarks g T :=
    pMarks_change base hg T
  have hbF : ((pMarks F S \ pMarks G T)∪(pMarks G T \ pMarks F S)).card≤1 := by
    rw [← Finset.card_map (f:=(pointChange base).toEmbedding),Finset.map_union,
      Finset.map_sdiff,Finset.map_sdiff,hmarksF,hmarksG]
    exact hb
  have hgo' := comparableProjectiveEscape_parameterChange base f g k hf hg hgo
  exact noComparableSinglePole_projective_original F G k l hF0 hG0 hl hkl hPF hp' hdeg' hbF
    (comparableProjectiveEscape_finite F G k hFnc hGnc ((mem_pPoles _ hF0 _).mp hi') hgo')

/-- Both pole configurations are excluded at equal degree. The one/two
pole choice and absence of unmatched marks in the two-pole case follow
from the actual common-pole-plus-exclusive budget. -/
theorem noComparable_real_projective
    (f g : RatFunc ℂ) (k l : ℕ) (hl : 3≤l) (hkl : l≤k)
    (hf : ∀ c : ℂ,f≠RatFunc.C c) (hg : ∀ c : ℂ,g≠RatFunc.C c)
    (hfre : conjRat f=f) (hgre : conjRat g=g)
    (hp : pPoles f=pPoles g)
    (hbase : ∃ base : Point ℂ,realPoint base ∧ base∈pPoles f)
    (hForders : ∀ P∈pPoles f,∀ Q∈pPoles f,polePart P f=polePart Q f)
    (hGorders : ∀ P∈pPoles g,∀ Q∈pPoles g,polePart P g=polePart Q g)
    (hbudget : (pPoles f).card+((pMarks f ((Finset.range k).image (fun j : ℕ=> -(j:ℂ))) \ pMarks g ((Finset.range l).image (fun j : ℕ=> -(j:ℂ)))) ∪
      (pMarks g ((Finset.range l).image (fun j : ℕ=> -(j:ℂ))) \ pMarks f ((Finset.range k).image (fun j : ℕ=> -(j:ℂ))))).card≤2)
    (hdeg : pDegree f=pDegree g)
    (hgo : comparableProjectiveEscape f g k) : False := by
  classical
  have hc : 0<(pPoles f).card := Finset.card_pos.mpr (by
    obtain ⟨a,_,ha⟩ := hbase
    exact ⟨a,ha⟩)
  by_cases h1 : (pPoles f).card=1
  · exact noComparableSinglePole_real_projective f g k l hl hkl hf hg hp hbase h1 hdeg (by omega) hgo
  · have h2 : (pPoles f).card=2 := by omega
    let A := pMarks f ((Finset.range k).image (fun j : ℕ=> -(j:ℂ)))
    let B := pMarks g ((Finset.range l).image (fun j : ℕ=> -(j:ℂ)))
    have hc : ((A\B)∪(B\A)).card=0 := by dsimp [A,B]; omega
    have he := Finset.card_eq_zero.mp hc
    have hAB : A=B := by
      ext a
      constructor
      · intro ha
        by_contra hn
        have h : a∈(A\B)∪(B\A) := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha,hn⟩)
        rw [he] at h
        exact Finset.notMem_empty _ h
      · intro hb
        by_contra hn
        have h : a∈(A\B)∪(B\A) := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hb,hn⟩)
        rw [he] at h
        exact Finset.notMem_empty _ h
    exact noComparableDoublePole_real_projective f g k l hl hkl hf hg hfre hgre hp hbase
      hForders hGorders h2 hdeg hAB hgo

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.noComparableSinglePole_real_projective
#print axioms Conjectures.Erdos.P931.noComparable_real_projective
