module
public import Erdos931.Geometry.Disks.StrictDiskSelectedLateUnit
public import Erdos931.Geometry.Disks.StrictDiskUnitLevel

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]

theorem strictDisk_selected_common (O : ValuationSubring K) (A C : Finset K)
    (ρ : ℕ→O.ValueGroup) (n p i : ℕ) (P Q U V : K[X]) (M D : ℕ) (hD : 0<D)
    (G : StrictDiskGlobalData O A ρ n P Q U V M D)
    (hPn : P≠0) (hQn : Q≠0) (hUn : U≠0) (hVn : V≠0)
    (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (hU : ∀ a∈U.roots,a∈A) (hV : ∀ a∈V.roots,a∈A)
    (hSel : (i,C)∈strictDiskSelected O A ρ n p P Q)
    (hReject : ∀ (x τ c : K), τ≠0 → c≠0 → ∀ (F₀ F₁ : O[X]),
      F₀.map O.subtype=Polynomial.C c*(P.comp (Polynomial.C τ*X+Polynomial.C x)) →
      F₁.map O.subtype=Polynomial.C c*(Q.comp (Polynomial.C τ*X+Polynomial.C x)) →
      F₀.map (IsLocalRing.residue O)≠0 → F₁.map (IsLocalRing.residue O)≠0 →
      ∀ f : RatFunc (IsLocalRing.ResidueField O),
      f=algebraMap _ _ (F₀.map (IsLocalRing.residue O))/algebraMap _ _ (F₁.map (IsLocalRing.residue O)) →
      0<max f.num.natDegree f.denom.natDegree → ¬p∣max f.num.natDegree f.denom.natDegree →
      strictDiskGaussRat O x (O.valuation τ) U V≤1) :
    ∃ x∈C, ∃ τ : K, τ≠0 ∧ O.valuation τ=ρ (i+1) ∧ ∃ cF cG : K, cF≠0 ∧ cG≠0 ∧
      ∃ F₀ F₁ G₀ G₁ : O[X],
      F₀.map O.subtype=Polynomial.C cF*(P.comp (Polynomial.C τ*X+Polynomial.C x)) ∧
      F₁.map O.subtype=Polynomial.C cF*(Q.comp (Polynomial.C τ*X+Polynomial.C x)) ∧
      G₀.map O.subtype=Polynomial.C cG*(U.comp (Polynomial.C τ*X+Polynomial.C x)) ∧
      G₁.map O.subtype=Polynomial.C cG*(V.comp (Polynomial.C τ*X+Polynomial.C x)) ∧
      F₀.map (IsLocalRing.residue O)≠0 ∧ F₁.map (IsLocalRing.residue O)≠0 ∧
      G₀.map (IsLocalRing.residue O)≠0 ∧ G₁.map (IsLocalRing.residue O)≠0 ∧
      ∃ f g : RatFunc (IsLocalRing.ResidueField O),
      f=algebraMap _ _ (F₀.map (IsLocalRing.residue O))/algebraMap _ _ (F₁.map (IsLocalRing.residue O)) ∧
      g=algebraMap _ _ (G₀.map (IsLocalRing.residue O))/algebraMap _ _ (G₁.map (IsLocalRing.residue O)) ∧
      max f.num.natDegree f.denom.natDegree=strictDiskVertexDegree O A ρ P Q (i,C) ∧
      max g.num.natDegree g.denom.natDegree=strictDiskVertexDegree O A ρ U V (i,C) := by
  classical
  obtain ⟨hi,hC,hFunit,hpos,hprime⟩ := strictDisk_selected_facts O A ρ n p P Q i C hSel
  obtain ⟨x,hx,τ,hτ,hτv,cF,hcF,F₀,F₁,hF₀,hF₁,hFr₀,hFr₁,f,hf,hfd⟩ :=
    strictDisk_unit_level_reduced O A C P Q hPn hQn hP hQ (ρ i) (ρ (i+1)) (G.grid.strict i (by omega)) hC (G.grid.gap i (by omega)) hFunit
  have hdF : max f.num.natDegree f.denom.natDegree=strictDiskVertexDegree O A ρ P Q (i,C) := by
    unfold strictDiskVertexDegree strictDiskBoundaryDegreeAt
    simp only [hFunit,ite_true]
    exact hfd.symm
  have hGlo := hReject x τ cF hτ hcF F₀ F₁ hF₀ hF₁ hFr₀ hFr₁ f hf (by rw [hdF]; exact hpos) (by rw [hdF]; exact hprime)
  have hGlo' : strictDiskLevelValue O (ρ (i+1)) C U V≤1 := by
    rw [strictDisk_levelValue_center O A C _ hC x hx U V,←hτv]
    exact hGlo
  have hGunit := strictDisk_selected_late_unit O A C ρ n p i P Q U V M D hD G hP hQ hSel hGlo'
  have hGunit' : strictDiskGaussRat O x (O.valuation τ) U V=1 := by
    rw [hτv,←strictDisk_levelValue_center O A C _ hC x hx U V]
    exact hGunit
  obtain ⟨cG,hcG,G₀,G₁,hG₀,hG₁,hGr₀,hGr₁⟩ := strictDisk_unit_boundary_normalize O U V hUn hVn x τ hτ hGunit'
  let g : RatFunc (IsLocalRing.ResidueField O) := algebraMap _ _ (G₀.map (IsLocalRing.residue O))/algebraMap _ _ (G₁.map (IsLocalRing.residue O))
  have hgd := strictDisk_level_boundary_degree O A C U V hU hV x τ cG hτ hcG (ρ i) (by rw [hτv]; exact G.grid.strict i (by omega)) (by rwa [hτv]) hx (by rw [hτv]; exact G.grid.gap i (by omega)) G₀ G₁ hG₀ hG₁ hGr₀ hGr₁ g rfl
  refine ⟨x,hx,τ,hτ,hτv,cF,cG,hcF,hcG,F₀,F₁,G₀,G₁,hF₀,hF₁,hG₀,hG₁,hFr₀,hFr₁,hGr₀,hGr₁,f,g,hf,rfl,hdF,?_⟩
  unfold strictDiskVertexDegree strictDiskBoundaryDegreeAt
  simp only [hGunit,ite_true]
  exact hgd.symm
end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_selected_common
