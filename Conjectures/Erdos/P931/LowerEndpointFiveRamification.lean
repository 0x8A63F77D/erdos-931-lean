module
public import Conjectures.Erdos.P931.LowerEndpointFiveReduction

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

/-- In the polynomial mode all D-1 finite ramification multiplicities
are outside the marked late fibres. This is the distinct contribution
that is subtracted from the discriminant degree budget. -/
theorem actualFive_unmarked_ramification (F G : RatFunc ℂ)
    (hFden : F.denom=1) (hGden : G.denom=1)
    (hF : 0<F.num.natDegree) (hG : 0<G.num.natDegree)
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) 5,a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) 3,a∈(G.num-C i*G.denom).roots)
    (hend : 5*F.num.natDegree=3*G.num.natDegree+F.num.natDegree) :
    (∀ a∈G.num.derivative.roots,∀ i : ℕ,i<3→
      a∉(G.num-C (i:ℂ)*G.denom).roots) ∧
    (∑ a∈G.num.derivative.roots.toFinset,
      rootMultiplicity a G.num.derivative)=G.num.natDegree-1 := by
  obtain ⟨c,hc,hID,hW,hLate,hzero⟩ := actualEndpointMarkerGeometry F G 4 3 (by decide)
    (by simp [hFden]) (by simp [hGden]) (by simpa [hFden] using hF)
    (by simpa [hGden] using hG) (Or.inl ⟨by simp [hFden],by simp [hGden]⟩) hshare hend
  refine ⟨?_,?_⟩
  · intro a ha i hi hai
    have hm := (hLate i hi a hai).2.1
    let p := G.num-C (i:ℂ)*G.denom
    have hp0 : p≠0 := by
      have hd : p.natDegree=G.num.natDegree := by dsimp only [p]; rw [hGden,mul_one,natDegree_sub_C]
      intro he
      rw [he,natDegree_zero] at hd
      omega
    have hd0 : G.num.derivative≠0 := derivative_ne_zero.mpr (by omega)
    have hd : p.derivative=G.num.derivative := by simp [p,hGden]
    have hp : p.IsRoot a := (mem_roots hp0).mp hai
    have hpd : p.derivative.IsRoot a := by
      rw [hd]
      exact (mem_roots hd0).mp ha
    have hlt := (one_lt_rootMultiplicity_iff_isRoot hp0).mpr ⟨hp,hpd⟩
    change 1<p.rootMultiplicity a at hlt
    change p.rootMultiplicity a=1 at hm
    omega
  · simp only [← count_roots]
    rw [Multiset.toFinset_sum_count_eq,IsAlgClosed.card_roots_eq_natDegree,natDegree_derivative]

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualFive_unmarked_ramification
