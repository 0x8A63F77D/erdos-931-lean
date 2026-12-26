module
public import Erdos931.Geometry.Disks.StrictDiskEdgeFlux
public import Erdos931.Geometry.Disks.StrictDiskGlobalTelescoping

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

def strictDiskUpCharge (O : ValuationSubring K) (A : Finset K)
    (r : O.ValueGroup) (P Q : K[X]) : ℤ :=
  ∑ B∈strictDiskLevel O A r,if strictDiskLevelValue O r B P Q=1 then
    max (strictDiskClusterSlope P Q B) 0 else 0

def strictDiskDownCharge (O : ValuationSubring K) (A : Finset K)
    (r s : O.ValueGroup) (P Q : K[X]) : ℤ :=
  ∑ C∈strictDiskLevel O A s,if strictDiskLevelValue O s C P Q=1 then
    ∑ B∈strictDiskLevelChildren O A C r,max (-strictDiskClusterSlope P Q B) 0 else 0

/-- All boundary charges at the two endpoints of one actual grid
layer exactly account for its signed positive flux. -/
theorem strictDisk_layer_boundary_flux (O : ValuationSubring K)
    (A : Finset K) (r s : O.ValueGroup) (hr : r≠0) (hrs : r<s)
    (P Q : K[X]) (hP : P≠0) (hQ : Q≠0)
    (hp : ∀ a∈P.roots,a∈A) (hq : ∀ a∈Q.roots,a∈A)
    (hgap : ∀ x∈A,∀ y∈A,strictDiskDist O x y≤r ∨ s≤strictDiskDist O x y)
    (hcross : ∀ x∈A,¬(strictDiskGaussRat O x r P Q<1 ∧ 1<strictDiskGaussRat O x s P Q ∨
      strictDiskGaussRat O x s P Q<1 ∧ 1<strictDiskGaussRat O x r P Q)) :
    (∑ B∈strictDiskLevel O A r,
      (strictDiskHighIndicator O (strictDiskLevelValue O s (strictDiskParentAt O A s B) P Q)-
       strictDiskHighIndicator O (strictDiskLevelValue O r B P Q))*strictDiskClusterSlope P Q B)=
    strictDiskUpCharge O A r P Q+strictDiskDownCharge O A r s P Q := by
  classical
  have hw : 1<s/r := by rw [lt_div_iff₀ (pos_iff_ne_zero.mpr hr),one_mul];exact hrs
  have he (B : Finset K) (hB : B∈strictDiskLevel O A r) :
      (strictDiskHighIndicator O (strictDiskLevelValue O s (strictDiskParentAt O A s B) P Q)-
       strictDiskHighIndicator O (strictDiskLevelValue O r B P Q))*strictDiskClusterSlope P Q B=
      (if strictDiskLevelValue O r B P Q=1 then max (strictDiskClusterSlope P Q B) 0 else 0)+
      (if strictDiskLevelValue O s (strictDiskParentAt O A s B) P Q=1 then
        max (-strictDiskClusterSlope P Q B) 0 else 0) := by
    obtain ⟨x,hx⟩:=strictDisk_level_nonempty O A B r hB
    have hxA := strictDisk_level_subset O A B r hB hx
    obtain ⟨hpar,hBp⟩:=strictDisk_parentAt O A B r s hrs.le hB
    have h₁ := strictDisk_levelValue_center O A B r hB x hx P Q
    have h₂ := strictDisk_levelValue_center O A _ s hpar x (hBp hx) P Q
    have h0 : strictDiskLevelValue O r B P Q≠0 := by
      rw [h₁]
      exact div_ne_zero (strictDisk_gaussPoly_ne_zero O x r hr P hP)
        (strictDisk_gaussPoly_ne_zero O x r hr Q hQ)
    apply strictDisk_crossing_edge_flux O _ _ _ hw h0 _
      (strictDisk_levelValue_edge O A B r s hr hrs.le hB hgap P Q hp hq)
    rw [h₁,h₂]
    exact hcross x hxA
  unfold strictDiskUpCharge strictDiskDownCharge
  rw [Finset.sum_congr rfl he,Finset.sum_add_distrib]
  congr 1
  let par := strictDiskParentAt O A s
  have hpar : ∀ B∈strictDiskLevel O A r,par B∈strictDiskLevel O A s :=
    fun B hB=>(strictDisk_parentAt O A B r s hrs.le hB).1
  rw [←Finset.sum_fiberwise_of_maps_to hpar]
  apply Finset.sum_congr rfl
  intro C hC
  have he' : ((strictDiskLevel O A r).filter (fun B=>par B=C))=
       strictDiskLevelChildren O A C r := by
    ext B
    simp only [Finset.mem_filter,strictDiskLevelChildren]
    constructor
    · rintro ⟨hB,hBC⟩
      exact ⟨hB,(strictDisk_parentAt_eq_iff O A B C r s hrs.le hB hC).mp hBC⟩
    · rintro ⟨hB,hBC⟩
      exact ⟨hB,(strictDisk_parentAt_eq_iff O A B C r s hrs.le hB hC).mpr hBC⟩
  calc
    _ = ∑ B∈(strictDiskLevel O A r).filter (fun B=>par B=C),
      if strictDiskLevelValue O s C P Q=1 then max (-strictDiskClusterSlope P Q B) 0 else 0 := by
      apply Finset.sum_congr rfl
      intro B hB
      change (if strictDiskLevelValue O s (par B) P Q=1 then _ else 0)=_
      rw [(Finset.mem_filter.mp hB).2]
    _ = _ := by
      rw [he']
      split_ifs <;> simp

/-- A genuinely finite global radius grid with no omitted distance or
strict crossing has exact equality between sum of all unit-boundary
positive branch orders and the signed terminal high flux. This is
the global conservation law before identifying each internal node's
charge with reduced degree. -/
theorem strictDisk_grid_global_charge (O : ValuationSubring K) (A : Finset K)
    (ρ : ℕ→O.ValueGroup) (n : ℕ)
    (hρ : ∀ i<n,ρ i<ρ (i+1)) (hnz : ∀ i<n,ρ i≠0)
    (P Q : K[X]) (hP : P≠0) (hQ : Q≠0)
    (hp : ∀ a∈P.roots,a∈A) (hq : ∀ a∈Q.roots,a∈A)
    (hgap : ∀ i<n,∀ x∈A,∀ y∈A,strictDiskDist O x y≤ρ i ∨ ρ (i+1)≤strictDiskDist O x y)
    (hcross : ∀ i<n,∀ x∈A,¬(strictDiskGaussRat O x (ρ i) P Q<1 ∧
        1<strictDiskGaussRat O x (ρ (i+1)) P Q ∨
        strictDiskGaussRat O x (ρ (i+1)) P Q<1 ∧ 1<strictDiskGaussRat O x (ρ i) P Q)) :
    (∑ i∈Finset.range n,(strictDiskUpCharge O A (ρ i) P Q+
      strictDiskDownCharge O A (ρ i) (ρ (i+1)) P Q)) =
      (∑ C∈strictDiskLevel O A (ρ n),strictDiskHighIndicator O
        (strictDiskLevelValue O (ρ n) C P Q)*strictDiskClusterSlope P Q C) -
      (∑ B∈strictDiskLevel O A (ρ 0),strictDiskHighIndicator O
        (strictDiskLevelValue O (ρ 0) B P Q)*strictDiskClusterSlope P Q B) := by
  rw [←strictDisk_global_telescoping O A ρ n (fun i hi=>(hρ i hi).le) P Q
    (fun i C=>strictDiskHighIndicator O (strictDiskLevelValue O (ρ i) C P Q))]
  apply Finset.sum_congr rfl
  intro i hi
  exact (strictDisk_layer_boundary_flux O A (ρ i) (ρ (i+1)) (hnz i (Finset.mem_range.mp hi))
    (hρ i (Finset.mem_range.mp hi)) P Q hP hQ hp hq (hgap i (Finset.mem_range.mp hi))
    (hcross i (Finset.mem_range.mp hi))).symm

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_layer_boundary_flux
#print axioms Conjectures.Erdos.P931.strictDisk_grid_global_charge
