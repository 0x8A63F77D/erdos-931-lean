module
public import Erdos931.Geometry.Projective.P931RealProjectiveNormalization
public import Erdos931.Bounds.Lower.LowerEndpointFiveEvenClosure

public section
noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931.FiberNewtonTrace
open Conjectures.Erdos.P931.LowerEndpoint Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.UpperEndpoint

theorem lowerNormalizedProjectiveData
    (F G : RatFunc ℂ) (L q : ℕ) (hq : 0<q)
    (hFnc : ∀ c : ℂ,F≠RatFunc.C c)
    (hGnc : ∀ c : ℂ,G≠RatFunc.C c)
    (hp : pPoles F=pPoles G) (hi : none∈pPoles F)
    (hForders : ∀ P∈pPoles F, ∀ Q∈pPoles F,polePart P F=polePart Q F)
    (hGorders : ∀ P∈pPoles G, ∀ Q∈pPoles G,polePart P G=polePart Q G)
    (hs : upperSpecial F G (consecutiveLabels (K:=ℂ) (L+1))
      (consecutiveLabels (K:=ℂ) q)⊆{none,some 0})
    (hRatio : (L:ℤ)*polePart none F=(q:ℤ)*polePart none G) :
    (∀ a∈F.denom.roots,a=0) ∧ (∀ a∈G.denom.roots,a=0) ∧
    F.denom.natDegree<F.num.natDegree ∧ G.denom.natDegree<G.num.natDegree ∧
    ((F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree)) ∧
    (∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) (L+1), a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) q, a∈(G.num-C i*G.denom).roots) ∧
    (L+1)*F.num.natDegree=q*G.num.natDegree+F.num.natDegree := by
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
  exact ⟨hFroots,hGroots,hFdeg,hGdeg,hm,hshare,hend⟩

theorem lowerFive_forces_odd_exclusive
    (f g : RatFunc ℂ)
    (hf : ∀ c : ℂ,f≠RatFunc.C c) (hg : ∀ c : ℂ,g≠RatFunc.C c)
    (hfre : conjRat f=f) (hgre : conjRat g=g)
    (hp : pPoles f=pPoles g)
    (hbase : ∃ base : Point ℂ,realPoint base ∧ base∈pPoles f)
    (hForders : ∀ P∈pPoles f,∀ Q∈pPoles f,polePart P f=polePart Q f)
    (hGorders : ∀ P∈pPoles g,∀ Q∈pPoles g,polePart P g=polePart Q g)
    (hbudget : (pPoles f).card+(upperExclusive f g
      (consecutiveLabels (K:=ℂ) 5) (consecutiveLabels (K:=ℂ) 3)).card≤2)
    (hRatio : ∀ P∈pPoles f,(4:ℤ)*polePart P f=(3:ℤ)*polePart P g) :
    ∃ F G : RatFunc ℂ,
      (∀ a∈F.denom.roots,a=0) ∧ (∀ a∈G.denom.roots,a=0) ∧
      F.denom.natDegree<F.num.natDegree ∧ G.denom.natDegree<G.num.natDegree ∧
      ((F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
        (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree)) ∧
      conjRat F=F ∧ conjRat G=G ∧
      (∀ a, a≠0 →
        (∃ j∈consecutiveLabels (K:=ℂ) 5, a∈(F.num-C j*F.denom).roots) →
        ∃ i∈consecutiveLabels (K:=ℂ) 3, a∈(G.num-C i*G.denom).roots) ∧
      5*F.num.natDegree=3*G.num.natDegree+F.num.natDegree ∧
      (∃ j≤4, ∃ a∈endpointExclusiveCell F G 3 j, j%2≠0) := by
  have hre (r : ℕ) : ∀ c∈consecutiveLabels (K:=ℂ) r,c.im=0 := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    exact Complex.natCast_im i
  obtain ⟨F,G,e,hF,hG,hFre,hGre,hp',hi,hFord,hGord,hshape,heF,hpartF,heG,hpartG⟩ :=
    normalizeRealProjectivePair f g _ _ (hre _) (hre _) hf hg hfre hgre hp hbase hForders hGorders hbudget
  have hr : (4:ℤ)*polePart none F=(3:ℤ)*polePart none G := by
    rw [hpartF,hpartG]
    exact hRatio _ ((heF none).mp hi)
  obtain ⟨hFr,hGr,hFd,hGd,hm,hshare,hend⟩ :=
    lowerNormalizedProjectiveData F G 4 3 (by decide) hF hG hp' hi hFord hGord hshape hr
  refine ⟨F,G,hFr,hGr,hFd,hGd,hm,hFre,hGre,hshare,hend,?_⟩
  by_contra! h
  exact actualRatFunc_lowerEndpoint_five_even F G hFr hGr hFd hGd hm hGre hshare hend h

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.lowerNormalizedProjectiveData
#print axioms P931.UpstreamCurve.lowerFive_forces_odd_exclusive
