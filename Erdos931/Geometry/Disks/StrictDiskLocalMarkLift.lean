module
public import Erdos931.Geometry.Disks.StrictDiskLocalDirections
public import Erdos931.Geometry.Disks.StrictDiskChildHighExclusion

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial ProjectiveTransport
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]
attribute [local instance] Classical.decEq

omit [IsAlgClosed K] in
theorem strictDisk_nonconstant_of_pos_degree (f : RatFunc K)
    (h : 0<max f.num.natDegree f.denom.natDegree) : ∀ c : K,f≠RatFunc.C c := by
  intro c he
  rw [he,RatFunc.num_C,RatFunc.denom_C,natDegree_C,natDegree_one,max_self] at h
  omega

/-- Exact finite projective order of a label in the literal
residue direction, with the actual normalization scalar. -/
theorem strictDisk_actual_label_order (O : ValuationSubring K) (U V : O[X]) (i : O)
    (f : RatFunc (IsLocalRing.ResidueField O))
    (hf : f=algebraMap _ _ (U.map (IsLocalRing.residue O)) /
      algebraMap _ _ (V.map (IsLocalRing.residue O)))
    (hd : 0<max f.num.natDegree f.denom.natDegree)
    (hVr : V.map (IsLocalRing.residue O)≠0)
    (z : IsLocalRing.ResidueField O) :
    pOrder (some z) (f-RatFunc.C (IsLocalRing.residue O i)) =
      ((strictDiskDirectionCount O z ((U-Polynomial.C i*V).map O.subtype).roots):ℤ)-
      strictDiskDirectionCount O z (V.map O.subtype).roots := by
  have hUr : (U-Polynomial.C i*V).map (IsLocalRing.residue O)≠0 := by
    intro he
    simp only [Polynomial.map_sub,Polynomial.map_mul,map_C,sub_eq_zero] at he
    have hconst : f=RatFunc.C (IsLocalRing.residue O i) := by
      rw [hf,he,map_mul,RatFunc.algebraMap_C,mul_div_cancel_right₀ _
        (RatFunc.algebraMap_ne_zero hVr)]
    exact strictDisk_nonconstant_of_pos_degree f hd _ hconst
  have he := strictDisk_actual_fiber_balance O U V i hUr hVr (IsAlgClosed.splits _) (IsAlgClosed.splits _) z
  dsimp only at he
  rw [←hf] at he
  exact he

/-- A genuine reduced mark at a finite direction has an actual
child direction; the map-chart choice does not enter this lemma. -/
theorem strictDisk_mark_child_lift (O : ValuationSubring K) (A C : Finset K)
    (G : InfinityPoleMap K) (i : O) (hGP : ∀ a∈(G.fiberPoly (i:K)).roots,a∈A)
    (x τ c : K) (hτ : τ≠0) (hc : c≠0)
    (r : O.ValueGroup) (hrs : r<O.valuation τ)
    (hC : C∈strictDiskLevel O A (O.valuation τ)) (hx : x∈C)
    (U V : O[X])
    (hU : U.map O.subtype=Polynomial.C c*(G.map.num.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hV : V.map O.subtype=Polynomial.C c*(G.map.denom.comp (Polynomial.C τ*X+Polynomial.C x)))
    (g : RatFunc (IsLocalRing.ResidueField O))
    (hg : g=algebraMap _ _ (U.map (IsLocalRing.residue O)) /
      algebraMap _ _ (V.map (IsLocalRing.residue O)))
    (hd : 0<max g.num.natDegree g.denom.natDegree)
    (hVr : V.map (IsLocalRing.residue O)≠0)
    (z : IsLocalRing.ResidueField O)
    (hm : 0<pOrder (some z) (g-RatFunc.C (IsLocalRing.residue O i))) :
    ∃ B∈strictDiskLevelChildren O A C r,strictDiskChildResidue O x τ B=z := by
  classical
  have hb := strictDisk_actual_label_order O U V i g hg hd hVr z
  rw [hb] at hm
  have hpos : 0<strictDiskDirectionCount O z ((U-Polynomial.C i*V).map O.subtype).roots := by omega
  have hUV : (U-Polynomial.C i*V).map O.subtype=
    Polynomial.C c*((G.fiberPoly (i:K)).comp (Polynomial.C τ*X+Polynomial.C x)) := by
    simp only [Polynomial.map_sub,Polynomial.map_mul,map_C,hU,hV,InfinityPoleMap.fiberPoly,
      sub_comp,mul_comp,C_comp,ValuationSubring.subtype_apply]
    ring
  exact Finset.mem_image.mp (strictDisk_positive_direction_child O A C _ hGP x τ c hτ hc r hrs
    hC hx _ hUV z hpos)

/-- Original marks provide the actual chart-independent residue
label condition required by the separable contradiction. -/
theorem strictDisk_shared_child_residual_value (O : ValuationSubring K) (A C B : Finset K)
    (F : InfinityPoleMap K) (S : Finset O)
    (hP : ∀ i∈S,∀ a∈(F.fiberPoly (i:K)).roots,a∈A)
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
    (hQ : ∀ a∈F.map.denom.roots,a∈A)
    (hn : strictDiskAnchorCount F.map.denom.roots B=0)
    (b : K) (hb : b∈B) (hmark : b∈F.marks (strictDiskLabelSet O S)) :
    ∃ a∈S.image (IsLocalRing.residue O),
      0<pOrder (some (strictDiskChildResidue O x τ B)) (f-RatFunc.C a) := by
  classical
  obtain ⟨i,hi,hpos⟩:=strictDisk_child_mark_positive O F S B b hb hmark
  let z := strictDiskChildResidue O x τ B
  have hUV : (U-Polynomial.C i*V).map O.subtype=
    Polynomial.C c*((F.fiberPoly (i:K)).comp (Polynomial.C τ*X+Polynomial.C x)) := by
    simp only [Polynomial.map_sub,Polynomial.map_mul,map_C,hU,hV,InfinityPoleMap.fiberPoly,
      sub_comp,mul_comp,C_comp,ValuationSubring.subtype_apply]
    ring
  have h1 := strictDisk_child_count_residue O A C B _ (hP i hi) x τ c hτ hc r hrs hC hx hB hgap _ hUV
  have h2 := strictDisk_child_count_residue O A C B _ hQ x τ c hτ hc r hrs hC hx hB hgap _ hV
  refine ⟨IsLocalRing.residue O i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,?_⟩
  rw [strictDisk_actual_label_order O U V i f hf hd hVr, h1,h2,hn]
  omega

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_actual_label_order
#print axioms Conjectures.Erdos.P931.strictDisk_mark_child_lift
#print axioms Conjectures.Erdos.P931.strictDisk_shared_child_residual_value
