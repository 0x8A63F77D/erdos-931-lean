module
public import Conjectures.Erdos.P931.UpperEndpointProjectiveShape

/-! Invoke the complete concrete upper endpoint on real normalized
projective data. Transfer both full fibre supports, both poles, and
their true multiplicities. -/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial FiberNewtonTrace LowerEndpoint ProjectiveTransport
noncomputable section

theorem noUpperNormalizedProjective
    (F G : RatFunc ℂ) (n r : ℕ) (hr : 2≤r) (hn : r≤n)
    (hFnc : ∀ c : ℂ,F≠RatFunc.C c)
    (hGnc : ∀ c : ℂ,G≠RatFunc.C c)
    (hFre : conjRat F=F) (hGre : conjRat G=G)
    (hp : pPoles F=pPoles G) (hi : none∈pPoles F)
    (hForders : ∀ P∈pPoles F, ∀ Q∈pPoles F,polePart P F=polePart Q F)
    (hGorders : ∀ P∈pPoles G, ∀ Q∈pPoles G,polePart P G=polePart Q G)
    (hs : upperSpecial F G (consecutiveLabels (K:=ℂ) (n+1))
      (consecutiveLabels (K:=ℂ) (r+1))⊆{none,some 0})
    (hRatio : (r:ℤ)*polePart none G=(n+1:ℤ)*polePart none F) :
    False := by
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
  have hend := normalizedUpperDegree F G n r hFdeg hGdeg hm hRatio
  have hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) (r+1), a∈(G.num-C j*G.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) (n+1), a∈(F.num-C i*F.denom).roots := by
    intro a ha hlate
    have hl := (normalizedMarked_iff G _ a hGnc hGroots hGdeg).mpr hlate
    apply (normalizedMarked_iff F _ a hFnc hFroots hFdeg).mp
    by_contra he
    have hh := hs (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr
      (Or.inr (Finset.mem_sdiff.mpr ⟨hl,he⟩)))))
    have hzero : a=0 := by simpa using hh
    exact ha hzero
  exact noUpperNormalized F G n r hr hn hFroots hGroots hFdeg hGdeg hm
    (conjFixed_leading F hFre) (conjFixed_leading G hGre)
    ((conjFixed_realCoeffs F hFre).1 0) hshare hend

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.noUpperNormalizedProjective
