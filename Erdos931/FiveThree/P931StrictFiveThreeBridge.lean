module
public import Erdos931.Geometry.Interior.StrictInteriorPoleRatios
public import Erdos931.FiveThree.FiveThreeFirstOrder

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931

theorem strictInterior_fiveThree (F G : InfinityPoleMap ℂ)
    (hgeom : StrictInteriorGeometry F G 5 3)
    (hNonint : (G.M:ℚ)/(F.M:ℚ) ≠ 2)
    (hw : ∀ c ∈ fiveThreeCases, FiveThreeWitness ℂ c) : False := by
  classical
  have h5 : comparableCenterGrid 5 = labelsFive ℂ := by
    rw [StrictInteriorGeometry.centeredLabels_eq 5 (by decide)]
    rw [show Finset.range 5 = ({0,1,2,3,4}:Finset ℕ) by decide]
    ext x
    norm_num [labelsFive]
  have h3 : comparableCenterGrid 3 = labelsThree ℂ := by
    rw [StrictInteriorGeometry.centeredLabels_eq 3 (by decide)]
    rw [show Finset.range 3 = ({0,1,2}:Finset ℕ) by decide]
    ext x
    norm_num [labelsThree]
  have he := hgeom.exceptional_subset F G 5 3
  rw [h5,h3] at he
  have hE : (((F.marks (labelsFive ℂ) \ G.marks (labelsThree ℂ)).card +
      (G.marks (labelsThree ℂ) \ F.marks (labelsFive ℂ)).card : ℕ) : ℤ) ≤ 2 - (F.b : ℤ) := by
    by_cases hq : F.Q=0
    · have hp : F.poles=∅ := by simp [InfinityPoleMap.poles,hgeom.denominatorF,hq]
      rw [hp,Finset.empty_union] at he
      have hc := (Finset.card_le_card he).trans (by simp : ({0}:Finset ℂ).card ≤ 1)
      have hd : Disjoint (F.marks (labelsFive ℂ) \ G.marks (labelsThree ℂ))
          (G.marks (labelsThree ℂ) \ F.marks (labelsFive ℂ)) := by
        apply Finset.disjoint_left.mpr
        intro a ha hb
        exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
      rw [Finset.card_union_of_disjoint hd] at hc
      simp only [InfinityPoleMap.b,hp,Finset.card_empty,zero_add,Nat.cast_one]
      omega
    · have hmarks := hgeom.sharedBipolar hq
      rw [h5,h3] at hmarks
      rw [hmarks]
      have hc := (Finset.card_le_card hgeom.polesAtZero).trans (by simp : ({0}:Finset ℂ).card ≤ 1)
      simp only [Finset.sdiff_self,Finset.card_empty,zero_add,Nat.cast_zero,InfinityPoleMap.b]
      omega
  let z : ℚ := (G.M:ℚ)/(F.M:ℚ)
  have hM : 0 < (F.M:ℚ) := by exact_mod_cast F.M_pos
  have hInf : (((G.M-G.Q:ℕ):ℚ)/((F.M-F.Q:ℕ):ℚ))=z := by
    dsimp [z]
    have hm : 0 < (F.M:ℤ)-F.Q := by
      have h := F.degree_lt
      change F.Q<F.M at h
      omega
    have hmq : ((F.M-F.Q:ℕ):ℚ)≠0 := by
      have h := F.degree_lt
      change F.Q<F.M at h
      exact_mod_cast (Nat.sub_pos_of_lt h).ne'
    apply (div_eq_div_iff hmq hM.ne').2
    have h := hgeom.infinity_ratio F G 5 3
    have hf : F.Q≤F.M := F.degree_lt.le
    have hg : G.Q≤G.M := G.degree_lt.le
    push_cast [Nat.cast_sub hf,Nat.cast_sub hg]
    exact_mod_cast h
  have hFin : ∀ q∈F.poles, (rootMultiplicity q G.map.denom:ℚ)/
      (rootMultiplicity q F.map.denom:ℚ)=z := by
    intro q hq
    have hm := (rootMultiplicity_pos F.map.denom_ne_zero).mpr
      ((mem_roots F.map.denom_ne_zero).mp (Multiset.mem_toFinset.mp hq))
    dsimp [z]
    apply (div_eq_div_iff (by exact_mod_cast hm.ne') hM.ne').2
    exact_mod_cast hgeom.finite_ratio F G 5 3 q hq
  have hl : (4:ℚ)/3 < z := by
    dsimp [z]
    apply (lt_div_iff₀ hM).2
    have h := hgeom.lowerWindow
    norm_num at h
    have ht : (4:ℚ)*F.M<3*G.M := by exact_mod_cast h
    linarith
  have hr : z < (5:ℚ)/2 := by
    dsimp [z]
    apply (div_lt_iff₀ hM).2
    have h := hgeom.upperWindow
    norm_num at h
    have ht : (2:ℚ)*G.M<5*F.M := by exact_mod_cast h
    linarith
  exact fiveThree_no_nonint_slope_of_witnesses hw F G hgeom.samePoles hE z hFin hInf hl hr hNonint

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictInterior_fiveThree
