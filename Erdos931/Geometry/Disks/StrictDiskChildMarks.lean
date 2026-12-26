module
public import Erdos931.Geometry.Disks.StrictDiskChildDegree

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]
attribute [local instance] Classical.decEq

omit [IsAlgClosed K] in
/-- A reduced rational map can have nonpolar infinity in the
original disc coordinates. Positive degree still guarantees that
none of its finite-label polynomials vanishes identically. -/
theorem strictDisk_nonconstant_fiber (f : RatFunc K)
    (hf : 0<max f.num.natDegree f.denom.natDegree) (a : K) :
    f.num-C a*f.denom≠0 := by
  intro he
  have hh : f=RatFunc.C a := by
    rw [←RatFunc.num_div_denom f,sub_eq_zero.mp he,map_mul,RatFunc.algebraMap_C,
      mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero f.denom_ne_zero)]
  rw [hh,RatFunc.num_C,RatFunc.denom_C,natDegree_C,natDegree_one,max_self] at hf
  omega

/-- True cancellation identity for any residual map, without moving
a pole to infinity. In a pole-free direction the original roots of
the label polynomial have exactly its residual multiplicity. -/
theorem strictDisk_generic_boundary_count (O : ValuationSubring K) (U V : O[X])
    (i : O) (z : IsLocalRing.ResidueField O)
    (f : RatFunc (IsLocalRing.ResidueField O))
    (hf : f=algebraMap _ _ (U.map (IsLocalRing.residue O)) /
      algebraMap _ _ (V.map (IsLocalRing.residue O)))
    (hd : 0<max f.num.natDegree f.denom.natDegree)
    (hV : V.map (IsLocalRing.residue O)≠0)
    (hn : strictDiskDirectionCount O z (V.map O.subtype).roots=0) :
    strictDiskDirectionCount O z ((U-C i*V).map O.subtype).roots =
      rootMultiplicity z (f.num-C (IsLocalRing.residue O i)*f.denom) := by
  let a := IsLocalRing.residue O i
  have hfc : f-RatFunc.C a=
    algebraMap _ _ (f.num-C a*f.denom) / algebraMap _ _ f.denom := by
    rw [map_sub,map_mul,RatFunc.algebraMap_C,sub_div,RatFunc.num_div_denom,
      mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero f.denom_ne_zero)]
  have hU' : (U-C i*V).map (IsLocalRing.residue O)≠0 := by
    intro he
    simp only [Polynomial.map_sub,Polynomial.map_mul,map_C,sub_eq_zero] at he
    have hconst : f=RatFunc.C a := by
      rw [hf,he,map_mul,RatFunc.algebraMap_C,mul_div_cancel_right₀ _
        (RatFunc.algebraMap_ne_zero hV)]
    exact strictDisk_nonconstant_fiber f hd a (by simp [hconst])
  have hb := strictDisk_actual_fiber_balance O U V i hU' hV
      (IsAlgClosed.splits _) (IsAlgClosed.splits _) z
  dsimp only at hb
  rw [←hf,hfc] at hb
  have hc : IsCoprime (f.num-C a*f.denom) f.denom := by
    obtain ⟨u,v,huv⟩:=RatFunc.isCoprime_num_denom f
    exact ⟨u,v+u*C a,by linear_combination huv⟩
  obtain ⟨hnorm,hden⟩ := strictDisk_normalized_div (f.num-C a*f.denom) f.denom
    (RatFunc.monic_denom f) hc
  have hzero : rootMultiplicity z (V.map (IsLocalRing.residue O))=0 := by
    rw [strictDisk_actual_polynomial_count O V hV (IsAlgClosed.splits _) z,hn]
  have hdiv : f.denom∣V.map (IsLocalRing.residue O) := by rw [hf]; exact RatFunc.denom_div_dvd _ _
  have hpole : rootMultiplicity z f.denom=0 := by
    have hh := rootMultiplicity_le_rootMultiplicity_of_dvd hV hdiv z
    omega
  rw [hnorm,hden,hpole,hn] at hb
  change (rootMultiplicity z (f.num-C a*f.denom):ℤ)-0 = _ at hb
  change _ = rootMultiplicity z (f.num-C a*f.denom)
  omega

/-- Actual original label transfer, including arbitrary residue value classes. -/
theorem strictDisk_child_mark_mass (O : ValuationSubring K) (A C B : Finset K)
    (F : InfinityPoleMap K) (i : O) (hP : ∀ a∈(F.fiberPoly (i:K)).roots,a∈A)
    (hQ : ∀ a∈F.map.denom.roots,a∈A)
    (x τ c : K) (hτ : τ≠0) (hc : c≠0)
    (r : O.ValueGroup) (hrs : r<O.valuation τ)
    (hC : C∈strictDiskLevel O A (O.valuation τ)) (hx : x∈C)
    (hB : B∈strictDiskLevelChildren O A C r)
    (hgap : ∀ a∈A,∀ b∈A,strictDiskDist O a b≤r ∨ O.valuation τ≤strictDiskDist O a b)
    (U V : O[X])
    (hU : U.map O.subtype=Polynomial.C c*(F.map.num.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hV : V.map O.subtype=Polynomial.C c*(F.map.denom.comp (Polynomial.C τ*X+Polynomial.C x)))
    (f : RatFunc (IsLocalRing.ResidueField O))
    (hf : f=algebraMap _ _ (U.map (IsLocalRing.residue O)) /
      algebraMap _ _ (V.map (IsLocalRing.residue O)))
    (hd : 0<max f.num.natDegree f.denom.natDegree)
    (hVr : V.map (IsLocalRing.residue O)≠0)
    (hn : strictDiskAnchorCount F.map.denom.roots B=0) :
    strictDiskAnchorCount (F.fiberPoly (i:K)).roots B =
      rootMultiplicity (strictDiskChildResidue O x τ B) (f.num-Polynomial.C (IsLocalRing.residue O i)*f.denom) := by
  classical
  have hUV : (U-Polynomial.C i*V).map O.subtype=
    Polynomial.C c*((F.fiberPoly (i:K)).comp (Polynomial.C τ*X+Polynomial.C x)) := by
    simp only [Polynomial.map_sub,Polynomial.map_mul,map_C,hU,hV,InfinityPoleMap.fiberPoly,
      sub_comp,mul_comp,C_comp,ValuationSubring.subtype_apply]
    ring
  rw [←strictDisk_child_count_residue O A C B _ hP x τ c hτ hc r hrs hC hx hB hgap _ hUV]
  apply strictDisk_generic_boundary_count O U V i _ f hf hd hVr
  rw [strictDisk_child_count_residue O A C B _ hQ x τ c hτ hc r hrs hC hx hB hgap V hV,hn]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_nonconstant_fiber
#print axioms Conjectures.Erdos.P931.strictDisk_generic_boundary_count
#print axioms Conjectures.Erdos.P931.strictDisk_child_mark_mass
