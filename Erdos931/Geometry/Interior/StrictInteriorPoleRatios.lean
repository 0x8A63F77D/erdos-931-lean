module
public import Erdos931.Geometry.Interior.StrictInteriorCentered

public section
noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931

theorem StrictInteriorGeometry.exceptional_subset (F G : InfinityPoleMap ℂ) (k l : ℕ)
    (h : StrictInteriorGeometry F G k l) :
    F.poles ∪ ((F.marks (comparableCenterGrid k) \ G.marks (comparableCenterGrid l)) ∪
      (G.marks (comparableCenterGrid l) \ F.marks (comparableCenterGrid k))) ⊆ {0} := by
  intro a ha
  rw [Finset.mem_singleton]
  rcases Finset.mem_union.mp ha with hf|hm
  · exact Finset.mem_singleton.mp (h.polesAtZero hf)
  · by_contra hn
    rcases Finset.mem_union.mp hm with hm|hm
    · obtain ⟨hF,hG⟩ := Finset.mem_sdiff.mp hm
      exact hG ((h.outsideZero a hn).mp hF)
    · obtain ⟨hG,hF⟩ := Finset.mem_sdiff.mp hm
      exact hF ((h.outsideZero a hn).mpr hG)

theorem StrictInteriorGeometry.infinity_ratio (F G : InfinityPoleMap ℂ) (k l : ℕ)
    (h : StrictInteriorGeometry F G k l) :
    ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q) := by
  rcases h.sameMode with ⟨hf,hg⟩|⟨hf,hg⟩
  · rw [hf,hg]; simp
  · have hF : (F.M:ℤ)=2*(F.Q:ℤ) := by exact_mod_cast hf
    have hG : (G.M:ℤ)=2*(G.Q:ℤ) := by exact_mod_cast hg
    rw [hF,hG]
    ring

theorem StrictInteriorGeometry.finite_ratio (F G : InfinityPoleMap ℂ) (k l : ℕ)
    (h : StrictInteriorGeometry F G k l) :
    ∀ a∈F.poles,(rootMultiplicity a G.map.denom:ℤ)*F.M=
      (G.M:ℤ)*rootMultiplicity a F.map.denom := by
  intro a ha
  have hz := Finset.mem_singleton.mp (h.polesAtZero ha)
  subst a
  have hroot (q : ℕ) : rootMultiplicity (0:ℂ) (X^q) = q := by
    rw [← count_roots,roots_pow]
    rw [roots_X]
    simp
  rw [h.denominatorF,h.denominatorG,hroot,hroot]
  rcases h.sameMode with ⟨hf,hg⟩|⟨hf,hg⟩
  · simp [hf,hg]
  · have hF : (F.M:ℤ)=2*(F.Q:ℤ) := by exact_mod_cast hf
    have hG : (G.M:ℤ)=2*(G.Q:ℤ) := by exact_mod_cast hg
    rw [hF,hG]
    ring

theorem StrictInteriorGeometry.centeredLabels_eq (k : ℕ) (hk : 1≤k) :
    comparableCenterGrid k=(Finset.range k).image (fun i : ℕ => 2*(i:ℂ)+1-(k:ℂ)) := by
  unfold comparableCenterGrid
  apply Finset.image_congr
  intro a _
  rw [Nat.cast_sub hk,Nat.cast_one]
  ring

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.StrictInteriorGeometry.exceptional_subset
#print axioms P931.UpstreamCurve.StrictInteriorGeometry.infinity_ratio
#print axioms P931.UpstreamCurve.StrictInteriorGeometry.finite_ratio
#print axioms P931.UpstreamCurve.StrictInteriorGeometry.centeredLabels_eq
