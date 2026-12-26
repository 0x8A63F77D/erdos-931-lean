module
public import Erdos931.Geometry.Disks.StrictDiskSelectedLateUnit
public import Erdos931.Geometry.Disks.StrictDiskBoundarySlopeCompare
public import Erdos931.Geometry.Disks.StrictDiskProjectiveSlope

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial ProjectiveTransport
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]
attribute [local instance] Classical.decEq

/-- At the actual common unit vertex, the global normalized comparison
forces every genuine early residue pole to be a late residue pole,
with the same inequality of normalized local pole orders. -/
theorem strictDisk_selected_poles_compare (O : ValuationSubring K) (A C : Finset K)
    (ρ : ℕ→O.ValueGroup) (n i : ℕ) (P Q U V : K[X]) (M D : ℕ) (hD : 0<D)
    (H : StrictDiskGlobalData O A ρ n P Q U V M D) (hi : i+1<n)
    (hC : C∈strictDiskLevel O A (ρ (i+1)))
    (hFunit : strictDiskLevelValue O (ρ (i+1)) C P Q=1)
    (hGunit : strictDiskLevelValue O (ρ (i+1)) C U V=1)
    (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (hU : ∀ a∈U.roots,a∈A) (hV : ∀ a∈V.roots,a∈A)
    (x τ cF cG : K) (hτ : τ≠0) (hτv : O.valuation τ=ρ (i+1))
    (hx : x∈C) (hcF : cF≠0) (hcG : cG≠0) (F₀ F₁ G₀ G₁ : O[X])
    (hF₀ : F₀.map O.subtype=Polynomial.C cF*(P.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hF₁ : F₁.map O.subtype=Polynomial.C cF*(Q.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hG₀ : G₀.map O.subtype=Polynomial.C cG*(U.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hG₁ : G₁.map O.subtype=Polynomial.C cG*(V.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hFr₀ : F₀.map (IsLocalRing.residue O)≠0) (hFr₁ : F₁.map (IsLocalRing.residue O)≠0)
    (hGr₀ : G₀.map (IsLocalRing.residue O)≠0) (hGr₁ : G₁.map (IsLocalRing.residue O)≠0)
    (f g : RatFunc (IsLocalRing.ResidueField O))
    (hf : f=algebraMap _ _ (F₀.map (IsLocalRing.residue O))/algebraMap _ _ (F₁.map (IsLocalRing.residue O)))
    (hg : g=algebraMap _ _ (G₀.map (IsLocalRing.residue O))/algebraMap _ _ (G₁.map (IsLocalRing.residue O))) :
    let _ : IsAlgClosed (IsLocalRing.ResidueField O) := strictDisk_residue_algClosed O
    ∀ Z∈pPoles f, Z∈pPoles g ∧ (D:ℤ)*polePart Z f≤(M:ℤ)*polePart Z g := by
  classical
  let _ : IsAlgClosed (IsLocalRing.ResidueField O) := strictDisk_residue_algClosed O
  dsimp only
  have hf0 : f≠0 := by rw [hf];exact div_ne_zero (RatFunc.algebraMap_ne_zero hFr₀) (RatFunc.algebraMap_ne_zero hFr₁)
  have hg0 : g≠0 := by rw [hg];exact div_ne_zero (RatFunc.algebraMap_ne_zero hGr₀) (RatFunc.algebraMap_ne_zero hGr₁)
  have hi' : i<n := by omega
  have hρ := H.grid.strict i hi'
  have hrs : ρ i<O.valuation τ := by rwa [hτv]
  have hC' : C∈strictDiskLevel O A (O.valuation τ) := by rwa [hτv]
  have hgap : ∀ x∈A,∀ y∈A,strictDiskDist O x y≤ρ i ∨ O.valuation τ≤strictDiskDist O x y := by
    simpa only [hτv] using H.grid.gap i hi'
  intro Z hZ
  have hFneg := (mem_pPoles f hf0 Z).mp hZ
  have horder : pOrder Z g<0 ∧ (D:ℤ)*(-pOrder Z f)≤(M:ℤ)*(-pOrder Z g) := by
    cases Z with
    | none =>
      have heF := strictDisk_outer_projective_order O A C P Q hP hQ x τ cF hτ hcF (ρ i) hrs hC' hx hgap F₀ F₁ hF₀ hF₁ hFr₀ hFr₁ f hf
      have heG := strictDisk_outer_projective_order O A C U V hU hV x τ cG hτ hcG (ρ i) hrs hC' hx hgap G₀ G₁ hG₀ hG₁ hGr₀ hGr₁ g hg
      rw [heF] at hFneg
      have hpos : 0<strictDiskClusterSlope P Q C := by omega
      have hPar := (strictDisk_parentAt O A C _ _ (H.grid.strict (i+1) hi).le hC).1
      have hcmp := H.compareLevel (i+1+1) (by omega) _ hPar
      obtain ⟨hGpos,hbound⟩:=strictDisk_boundary_up_slope O A C (ρ (i+1)) (ρ (i+1+1))
        (H.grid.nz (i+1) hi.le) (H.grid.strict (i+1) hi) hC (H.grid.gap (i+1) hi)
        P Q U V hP hQ hU hV M D hD hFunit hGunit hpos hcmp
      rw [heF,heG,neg_neg,neg_neg]
      exact ⟨neg_neg_of_pos hGpos,hbound⟩
    | some z =>
      have hzroot : z∈f.denom.roots := by
        change (rootMultiplicity z f.num:ℤ)-rootMultiplicity z f.denom<0 at hFneg
        have hzpos : 0<rootMultiplicity z f.denom := by omega
        exact (mem_roots f.denom_ne_zero).mpr ((rootMultiplicity_pos f.denom_ne_zero).mp hzpos)
      have hroot := (strictDisk_reduced_root_child O A C P Q hP hQ x τ cF hτ hcF (ρ i) hrs hC' hx F₀ F₁ hF₀ hF₁ hFr₀ hFr₁ f hf).2 z hzroot
      obtain ⟨B,hB,hres⟩:=Finset.mem_image.mp hroot
      have heF := strictDisk_child_projective_order O A C B P Q hP hQ x τ cF hτ hcF (ρ i) hrs hC' hx hB hgap F₀ F₁ hF₀ hF₁ hFr₀ hFr₁ f hf
      have heG := strictDisk_child_projective_order O A C B U V hU hV x τ cG hτ hcG (ρ i) hrs hC' hx hB hgap G₀ G₁ hG₀ hG₁ hGr₀ hGr₁ g hg
      rw [hres] at heF heG
      rw [heF] at hFneg
      have hB' := (Finset.mem_filter.mp hB).1
      have hBC := (Finset.mem_filter.mp hB).2
      have hpar := (strictDisk_parentAt_eq_iff O A B C (ρ i) (ρ (i+1)) hρ.le hB' hC).mpr hBC
      obtain ⟨hgneg,hbound⟩:=strictDisk_boundary_down_slope O A B (ρ i) (ρ (i+1))
        (H.grid.nz i hi'.le) hρ hB' (H.grid.gap i hi') P Q U V hP hQ hU hV M D hD
        (by rwa [hpar]) (by rwa [hpar]) hFneg (H.compareLevel i hi'.le B hB')
      rw [heF,heG]
      exact ⟨hgneg,hbound⟩
  refine ⟨(mem_pPoles g hg0 Z).mpr horder.1,?_⟩
  rw [polePart,polePart,max_eq_right (by omega : 0≤-pOrder Z f),max_eq_right (by omega : 0≤-pOrder Z g)]
  exact horder.2

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_selected_poles_compare
