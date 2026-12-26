module
public import Erdos931.Geometry.Projective.P931RealProjectiveNormalization
public import Erdos931.Bounds.Lower.LowerEndpointSixClosure
public import Erdos931.Bounds.Lower.LowerEndpointProjectionCutoff
public import Erdos931.Bounds.Lower.LowerEndpointInterpolation
public import Erdos931.Bounds.Lower.LowerEndpointNearScalar
public import Erdos931.Bounds.Lower.LowerEndpointSevenClosure

public section
noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931.FiberNewtonTrace
open Conjectures.Erdos.P931.LowerEndpoint Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.UpperEndpoint

/-- Precisely the six verified lower-endpoint exclusions.
The exceptional small cases are not hidden in this predicate. -/
def lowerCovered (L q : ℕ) : Prop :=
    (6≤L ∧ L≤9 ∧ 3≤q ∧ q<L ∧ (L,q)≠(6,3)) ∨
    (L=5 ∧ (q=3 ∨ q=4)) ∨
    (3≤q ∧ 0<L ∧ ((11≤q ∧ 2*q≤L) ∨ ∃ L₀,(q,L₀)∈cutoffRows ∧ L₀≤L)) ∨
    (∃ r : InterpRow, r∈interpRows ∧ r.q=q ∧ interpStart r≤L ∧ L<r.cutoff ∧ 3≤r.q) ∨
    (10≤L ∧ q<L ∧ L<2*q) ∨
    (L,q)=(6,3)

theorem lowerCovered_long (L q : ℕ) (hL : 10≤L) (hq : 3≤q) (hprop : 2*q≤L) :
    lowerCovered L q := by
  by_cases hlarge : 11≤q
  · exact Or.inr (Or.inr (Or.inl ⟨hq,by omega,Or.inl ⟨hlarge,hprop⟩⟩))
  · have hmem : q ∈ interpRows.map InterpRow.q := by
      interval_cases q <;> decide +kernel
    obtain ⟨r,hr,hqr⟩ := List.mem_map.mp hmem
    by_cases hcut : r.cutoff≤L
    · right; right; left
      refine ⟨hq,by omega,Or.inr ⟨r.cutoff,?_,hcut⟩⟩
      unfold cutoffRows
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨r,hr,by rw [hqr]⟩
    · right; right; right; left
      refine ⟨r,hr,hqr,?_,by omega,by omega⟩
      unfold interpStart
      omega


theorem lowerCovered_large (L q : ℕ) (hL : 10≤L) (hq : 3≤q) (hql : q<L) :
    lowerCovered L q := by
  by_cases h : 2*q≤L
  · exact lowerCovered_long L q hL hq h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hL,hql,by omega⟩))))

theorem lowerCovered_except (L q : ℕ) (hq : 3≤q) (hql : q<L)
    (hfour : (L,q) ≠ (4,3)) (hsix : (L,q) ≠ (6,3)) :
    lowerCovered L q := by
  by_cases h10 : 10≤L
  · exact lowerCovered_large L q h10 hq hql
  by_cases h6 : 6≤L
  · exact Or.inl ⟨h6,by omega,hq,hql,hsix⟩
  have h5 : L=5 := by
    by_contra! hne
    apply hfour
    congr <;> omega
  exact Or.inr (Or.inl ⟨h5,by omega⟩)

/-- All strict L>q≥3 cases now covered except the five-three
length pair, whose odd exclusive-point discriminant is separate. -/
theorem lowerCovered_except_five (L q : ℕ) (hq : 3≤q) (hql : q<L)
    (hfour : (L,q) ≠ (4,3)) : lowerCovered L q := by
  by_cases hsix : (L,q)=(6,3)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hsix))))
  · exact lowerCovered_except L q hq hql hfour hsix


theorem noLowerNormalizedCovered
    (F G : RatFunc ℂ) (L q : ℕ) (hc : lowerCovered L q)
    (hFre : conjRat F=F) (hGre : conjRat G=G)
    (hFroots : ∀ a∈F.denom.roots,a=0) (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree) (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) (L+1), a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) q, a∈(G.num-C i*G.denom).roots)
    (hend : (L+1)*F.num.natDegree=q*G.num.natDegree+F.num.natDegree) : False := by
  rcases hc with ⟨hL6,hL9,hq3,hql,hne⟩|⟨hL,hq⟩|⟨hq,hL,hcut⟩|⟨r,hr,hq,hL,hcut,hq3⟩|⟨hL,hql,hnear⟩|hseven
  · exact actualRatFunc_lowerEndpoint_shortRows F G L q hL6 hL9 hq3 hql hne
      hFroots hGroots hF hG hmode hshare hend
  · subst L
    exact actualRatFunc_lowerEndpoint_six F G q hq hFroots hGroots hF hG hmode hshare hend
  · exact actualRatFunc_lowerEndpoint_longCutoff F G L q hq hL hcut
      hFroots hGroots hF hG hmode hshare hend
  · subst q
    exact actualRatFunc_lowerEndpoint_interpolation F G r hr L hL hcut hq3
      hFroots hGroots hF hG hmode hshare hend
  · exact actualRatFunc_lowerEndpoint_near F G L q hL hql hnear
      hFroots hGroots hF hG hmode hshare hend
  · have hL : L=6 := congrArg Prod.fst hseven
    have hq : q=3 := congrArg Prod.snd hseven
    subst L
    subst q
    exact actualRatFunc_lowerEndpoint_seven F G hFre hGre hFroots hGroots hF hG hmode hshare hend

theorem noLowerNormalizedProjectiveCovered
    (F G : RatFunc ℂ) (L q : ℕ) (hq : 0<q) (hc : lowerCovered L q)
    (hFre : conjRat F=F) (hGre : conjRat G=G)
    (hFnc : ∀ c : ℂ,F≠RatFunc.C c)
    (hGnc : ∀ c : ℂ,G≠RatFunc.C c)
    (hp : pPoles F=pPoles G) (hi : none∈pPoles F)
    (hForders : ∀ P∈pPoles F, ∀ Q∈pPoles F,polePart P F=polePart Q F)
    (hGorders : ∀ P∈pPoles G, ∀ Q∈pPoles G,polePart P G=polePart Q G)
    (hs : upperSpecial F G (consecutiveLabels (K:=ℂ) (L+1))
      (consecutiveLabels (K:=ℂ) q)⊆{none,some 0})
    (hRatio : (L:ℤ)*polePart none F=(q:ℤ)*polePart none G) : False := by
  have hF0 : F≠0 := by simpa only [map_zero] using hFnc 0
  have hG0 : G≠0 := by simpa only [map_zero] using hGnc 0
  have hFdeg := infinityDegree_lt F hi hF0
  have hGdeg := infinityDegree_lt G (hp ▸ hi) hG0
  have hFroots : ∀ a∈F.denom.roots,a=0 := by
    intro a ha
    have h : some a∈pPoles F := (some_mem_pPoles_iff F a).mpr (Multiset.mem_toFinset.mpr ha)
    have hh := hs (Finset.mem_union.mpr (Or.inl h))
    simpa using hh
  have hGroots : ∀ a∈G.denom.roots,a=0 := by
    intro a ha
    have h : some a∈pPoles G := (some_mem_pPoles_iff G a).mpr (Multiset.mem_toFinset.mpr ha)
    have hh := hs (Finset.mem_union.mpr (Or.inl (hp.symm ▸ h)))
    simpa using hh
  have hm := normalizedPoleMode F G hF0 hG0 hFroots hGroots hFdeg hGdeg hp hForders hGorders
  have hms : (G.denom.natDegree=0 ∧ F.denom.natDegree=0) ∨
      (G.num.natDegree=2*G.denom.natDegree ∧ F.num.natDegree=2*F.denom.natDegree) :=
    hm.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  have heq' : (L:ℤ)*polePart none F = (↑(q-1)+1:ℤ)*polePart none G := by
    have H : (↑(q-1)+1:ℤ) = (q:ℤ) := by omega
    simpa only [H] using hRatio
  have hend := normalizedUpperDegree G F (q-1) L hGdeg hFdeg hms heq'
  rw [show q-1+1=q by omega] at hend
  have hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) (L+1), a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) q, a∈(G.num-C i*G.denom).roots := by
    intro a ha hearly
    have he := (normalizedMarked_iff F _ a hFnc hFroots hFdeg).mpr hearly
    apply (normalizedMarked_iff G _ a hGnc hGroots hGdeg).mp
    by_contra hl
    have hh := hs (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
      (Or.inl (Finset.mem_sdiff.mpr ⟨he,hl⟩)))))
    have hzero : a=0 := by simpa using hh
    exact ha hzero
  exact noLowerNormalizedCovered F G L q hc hFre hGre hFroots hGroots hFdeg hGdeg hm hshare hend

theorem noLowerRealProjectiveCovered
    (f g : RatFunc ℂ) (L q : ℕ) (hq : 0<q) (hc : lowerCovered L q)
    (hf : ∀ c : ℂ,f≠RatFunc.C c) (hg : ∀ c : ℂ,g≠RatFunc.C c)
    (hfre : conjRat f=f) (hgre : conjRat g=g)
    (hp : pPoles f=pPoles g)
    (hbase : ∃ base : Point ℂ,realPoint base ∧ base∈pPoles f)
    (hForders : ∀ P∈pPoles f,∀ Q∈pPoles f,polePart P f=polePart Q f)
    (hGorders : ∀ P∈pPoles g,∀ Q∈pPoles g,polePart P g=polePart Q g)
    (hbudget : (pPoles f).card+(upperExclusive f g
      (consecutiveLabels (K:=ℂ) (L+1)) (consecutiveLabels (K:=ℂ) q)).card≤2)
    (hRatio : ∀ P∈pPoles f,(L:ℤ)*polePart P f=(q:ℤ)*polePart P g) : False := by
  have hre (r : ℕ) : ∀ c∈consecutiveLabels (K:=ℂ) r,c.im=0 := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    exact Complex.natCast_im i
  obtain ⟨F,G,e,hF,hG,hFre,hGre,hp',hi,hFord,hGord,hshape,heF,hpartF,heG,hpartG⟩ :=
    normalizeRealProjectivePair f g _ _ (hre _) (hre _) hf hg hfre hgre hp hbase hForders hGorders hbudget
  apply noLowerNormalizedProjectiveCovered F G L q hq hc hFre hGre hF hG hp' hi hFord hGord hshape
  rw [hpartF,hpartG]
  exact hRatio _ ((heF none).mp hi)

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.noLowerNormalizedCovered
#print axioms P931.UpstreamCurve.noLowerNormalizedProjectiveCovered
#print axioms P931.UpstreamCurve.noLowerRealProjectiveCovered

#print axioms P931.UpstreamCurve.lowerCovered_long

#print axioms P931.UpstreamCurve.lowerCovered_large
#print axioms P931.UpstreamCurve.lowerCovered_except

#print axioms P931.UpstreamCurve.lowerCovered_except_five
