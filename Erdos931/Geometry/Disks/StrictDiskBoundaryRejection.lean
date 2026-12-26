module
public import Erdos931.Geometry.Disks.StrictDiskSmallDirection

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial ProjectiveTransport
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
attribute [local instance] Classical.decEq

/-- Actual G-boundary rejection, for all literal affine disks,
from the true original centered marks and precise small classes. -/
theorem strictDisk_lateBoundaryReject_actual (O : ValuationSubring K) (p k l cq : ℕ)
    [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]
    (hp : 3≤p)
    (F G : InfinityPoleMap K) (E : Finset K)
    (hE : G.poles⊆E) (hEcard : E.card+1≤2)
    (hshared : ∀ a∉E,a∈F.marks (strictDiskLabelSet O (strictDiskCenteredLabels O k)) ↔
      a∈G.marks (strictDiskLabelSet O (strictDiskCenteredLabels O l)))
    (hclasses : strictThreeSmallClasses l p cq)
    (hcq : p*cq<k) (hD : G.M<p*p) :
    StrictDiskLateBoundaryReject O F.map.num F.map.denom G.map.num G.map.denom := by
  intro x τ c hτ hc U V hU hV hUr hVr g hg hd
  obtain ⟨R,hR,hRsub,hm⟩ := strictDisk_three_residual_labels O p hp l cq hclasses
  have hdeg := strictDisk_reduced_degree_le O G x τ c hτ hc U V hU hV hUr hVr g hg
  have hcap : p*cq<(strictDiskCenteredLabels O k).card := by rw [strictDisk_centeredLabels_card];exact hcq
  exact strictDisk_reject_small_classes O p F G _ _ E hE hEcard hshared R hR hRsub cq
    (fun a ha=>(hm a ha).2) x τ c hτ hc U V hU hV hUr hVr g hg hd
    (Or.inr ⟨hdeg.trans_lt hD,hcap⟩)

/-- At a prime-to-p F-boundary the same argument reverses roles:
the early reduction is separable, so one actual early label
class of size≤cp rejects a high G disk. -/
theorem strictDisk_earlyBoundaryReject_actual (O : ValuationSubring K) (p k l cp : ℕ)
    [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]
    (hp : 3≤p)
    (F G : InfinityPoleMap K) (E : Finset K)
    (hE : F.poles⊆E) (hEcard : E.card+1≤2)
    (hshared : ∀ a∉E,a∈F.marks (strictDiskLabelSet O (strictDiskCenteredLabels O k)) ↔
      a∈G.marks (strictDiskLabelSet O (strictDiskCenteredLabels O l)))
    (hclasses : strictThreeSmallClasses k p cp) (hcp : cp<l)
    (x τ c : K) (hτ : τ≠0) (hc : c≠0)
    (U V : O[X])
    (hU : U.map O.subtype=Polynomial.C c*(F.map.num.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hV : V.map O.subtype=Polynomial.C c*(F.map.denom.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hUr : U.map (IsLocalRing.residue O)≠0) (hVr : V.map (IsLocalRing.residue O)≠0)
    (f : RatFunc (IsLocalRing.ResidueField O))
    (hf : f=algebraMap _ _ (U.map (IsLocalRing.residue O)) /
      algebraMap _ _ (V.map (IsLocalRing.residue O)))
    (hd : 0<max f.num.natDegree f.denom.natDegree)
    (hprime : ¬p∣max f.num.natDegree f.denom.natDegree) :
    strictDiskGaussRat O x (O.valuation τ) G.map.num G.map.denom≤1 := by
  let _ : IsAlgClosed (IsLocalRing.ResidueField O) := strictDisk_residue_algClosed O
  have hnon := strictDisk_nonconstant_of_pos_degree f hd
  have hprime' : ¬(p:ℤ)∣pDegree f := by
    rw [show pDegree f=(max f.num.natDegree f.denom.natDegree:ℕ) from by simp [pDegree]]
    exact_mod_cast hprime
  have hW := strictDisk_primeDegree_separable p f (by simpa only [map_zero] using hnon 0) hprime'
  obtain ⟨R,hR,hRsub,hm⟩ := strictDisk_three_residual_labels O p hp k cp hclasses
  have hcap : cp<(strictDiskCenteredLabels O l).card := by rw [strictDisk_centeredLabels_card];exact hcp
  exact strictDisk_reject_small_classes O p G F _ _ E hE hEcard
    (fun a ha=>(hshared a ha).symm) R hR hRsub cp
    (fun a ha=>(hm a ha).2) x τ c hτ hc U V hU hV hUr hVr f hf hd
    (Or.inl ⟨hW,hcap⟩)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_lateBoundaryReject_actual
#print axioms Conjectures.Erdos.P931.strictDisk_earlyBoundaryReject_actual
