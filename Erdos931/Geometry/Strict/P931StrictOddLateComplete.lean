module
public import Erdos931.Geometry.Interior.StrictInteriorPoleRatios
public import Erdos931.Geometry.Strict.StrictOddLinearComplete
public import Erdos931.Geometry.Strict.StrictOddLinearPrime
public import Erdos931.Geometry.Strict.StrictOddLogProjection
public import Erdos931.Geometry.Strict.StrictOddLogOrder

@[expose] public section

namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder
noncomputable section

def strictOddJetOrder (j : Fin 3) : ℕ := ![3,3,4] j

/-- All three short odd late lengths, all strict slopes, all early
lengths k≥25. Only the exact p-adic disk inequality remains a
hypothesis; all interpolation, multiplicative trace, rank and shift
geometry is proved on the actual normalized maps. No Nagura,
Sabatino, or matrix certificates. -/
theorem strictInterior_lateOdd_complete
    (F G : InfinityPoleMap ℂ) (k : ℕ) (j : Fin 3) (hk : 25≤k)
    (hgeom : StrictInteriorGeometry F G k (strictOddLogLength j))
    (hDisk : strictSmallPrimeDiskInequality k (strictOddLogLength j) F.M G.M) : False := by
  let l := strictOddLogLength j
  let q := strictOddJetOrder j
  have hl : 5≤l := by fin_cases j <;> decide
  have hl9 : l≤9 := by fin_cases j <;> decide
  have hq : 3≤q := by fin_cases j <;> decide
  have hq4 : q≤4 := by fin_cases j <;> decide
  have hM := strictOdd_projection_degree_lower k l q F.M G.M hk hl hl9 hq4 F.M_pos
    hgeom.lowerWindow hgeom.upperWindow hDisk
  have hM2 : 2<F.M := by
    have hprod : 24≤2*q*(l-1) := by
      dsimp [l,q]; fin_cases j <;> decide
    omega
  have hD : q<G.M := by
    have hprod : 4≤2*q*(l-1) := by dsimp [l,q]; fin_cases j <;> decide
    have h := hgeom.strictDegree
    omega
  have hF : ¬∃ c : ℂ,F.map=RatFunc.C c := by
    rintro ⟨c,hc⟩
    have hp := F.degree_lt
    simp [hc] at hp
  have hG : ¬∃ c : ℂ,G.map=RatFunc.C c := by
    rintro ⟨c,hc⟩
    have hp := G.degree_lt
    simp [hc] at hp
  have hmode : F.Q≠0→G.Q≠0 := by
    intro hf hg
    rcases hgeom.sameMode with h|h
    · exact hf h.1
    · have hp := G.M_pos
      omega
  have hj : (exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1 := by
    have hk' : comparableCenterGrid k=strictAPLabels k :=
      StrictInteriorGeometry.centeredLabels_eq k (by omega)
    have hl' : comparableCenterGrid l=strictAPLabels l :=
      StrictInteriorGeometry.centeredLabels_eq l (by omega)
    have he := hgeom.exceptional_subset F G k l
    rw [hk',hl'] at he
    exact (Finset.card_le_card he).trans (by simp)
  have hNo : strictOddNoProjection q F.map (strictAPRationalRatio k l F.map G.map) hF :=
    strictOddLog_noProjection k q F G hF hG hgeom.denominatorF hgeom.denominatorG
      hmode hgeom.primitive j hM (strictOddLog_order j)
  have hlo : ((k:ℤ)-1)*F.M<(l:ℤ)*G.M := by
    have h := hgeom.lowerWindow
    change (k-1)*F.M<l*G.M at h
    have he : ((k-1:ℕ):ℤ)=(k:ℤ)-1 := by omega
    rw [← he]
    exact_mod_cast h
  have hhi : ((l:ℤ)-1)*G.M<(k:ℤ)*F.M := by
    have h := hgeom.upperWindow
    change (l-1)*G.M<k*F.M at h
    have he : ((l-1:ℕ):ℤ)=(l:ℤ)-1 := by omega
    rw [← he]
    exact_mod_cast h
  have hLower : q*q<Module.finrank ℂ (strictOddSpace (K:=ℂ) k l q F.M G.M 0) := by
    dsimp [q,l]
    fin_cases j
    · exact strictOddSpace_strong_lower_3 k 5 F.M G.M hk (Or.inl rfl) F.M_pos hlo
    · exact strictOddSpace_strong_lower_3 k 7 F.M G.M hk (Or.inr rfl) F.M_pos hlo
    · exact strictOddSpace_strong_lower_4 k F.M G.M hk F.M_pos hlo hhi
  exact strictOddKernel_exclusion k l q hq F G hF hG hgeom.samePoles hj
    (hgeom.infinity_ratio F G k l) (hgeom.finite_ratio F G k l)
    hgeom.primitive hM2 hD hNo hLower

theorem strictInterior_lateOdd_bound
    (F G : InfinityPoleMap ℂ) (k l : ℕ) (hl : l=5∨l=7∨l=9)
    (hgeom : StrictInteriorGeometry F G k l)
    (hDisk : strictSmallPrimeDiskInequality k l F.M G.M) : k≤24 := by
  by_contra! hk
  rcases hl with rfl|rfl|rfl
  · exact strictInterior_lateOdd_complete F G k 0 hk hgeom hDisk
  · exact strictInterior_lateOdd_complete F G k 1 hk hgeom hDisk
  · exact strictInterior_lateOdd_complete F G k 2 hk hgeom hDisk

end
end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictInterior_lateOdd_complete
#print axioms P931.UpstreamCurve.strictInterior_lateOdd_bound
