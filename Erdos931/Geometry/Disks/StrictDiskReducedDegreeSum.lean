module
public import Erdos931.Geometry.Disks.StrictDiskBoundaryFluxSum
public import Erdos931.Geometry.Disks.StrictDiskUnitLevel

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Actual boundary degree data at the upper node of a layer. When
the norm is a unit this is exactly the reduced rational degree
(StrictDiskUnitLevel); otherwise the node is not a boundary. -/
def strictDiskBoundaryDegreeAt (O : ValuationSubring K) (A C : Finset K)
    (r s : O.ValueGroup) (P Q : K[X]) : ℕ :=
  if strictDiskLevelValue O s C P Q=1 then
    (strictDiskClusterSlope P Q C).toNat+
      ∑ B∈strictDiskLevelChildren O A C r,(-strictDiskClusterSlope P Q B).toNat
  else 0

private theorem strictDisk_toNat_cast (z : ℤ) : (z.toNat:ℤ)=max z 0 := by omega

/-- The two actual directional charges at each internal level
assemble to the sum of actual reduced degrees. -/
theorem strictDisk_level_degree_cast (O : ValuationSubring K) (A : Finset K)
    (r s : O.ValueGroup) (P Q : K[X]) :
    ((∑ C∈strictDiskLevel O A s,strictDiskBoundaryDegreeAt O A C r s P Q:ℕ):ℤ)=
      strictDiskUpCharge O A s P Q+strictDiskDownCharge O A r s P Q := by
  unfold strictDiskBoundaryDegreeAt strictDiskUpCharge strictDiskDownCharge
  rw [Nat.cast_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro C hC
  split_ifs <;> simp [Nat.cast_sum]

private theorem strictDisk_sum_shift (f g : ℕ→ℤ) (n : ℕ) :
    (∑ i∈Finset.range (n+1),(f i+g i))=
      f 0+g n+(∑ i∈Finset.range n,(f (i+1)+g i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (∑ i∈Finset.range (n+1),(f i+g i))+(f (n+1)+g (n+1)) := by
        rw [Finset.sum_range_succ]
      _ = f 0+g (n+1)+((∑ i∈Finset.range n,(f (i+1)+g i))+(f (n+1)+g n)) := by
        rw [ih]
        ring
      _ = _ := by rw [Finset.sum_range_succ]

/-- Global degree conservation from actual finite grid geometry:
provided lower/upper cut have no omitted boundary charge and their
actual terminal flux is the map degree, the sum of the genuine
reduced boundary degrees over every interior level equals that map
degree. Terminal flux is established from the actual pole
multiplicities in StrictDiskTailTerminalFlux. -/
theorem strictDisk_reduced_degree_sum (O : ValuationSubring K) (A : Finset K)
    (ρ : ℕ→O.ValueGroup) (n : ℕ) (hn : 0<n)
    (hρ : ∀ i<n,ρ i<ρ (i+1)) (hnz : ∀ i<n,ρ i≠0)
    (P Q : K[X]) (hP : P≠0) (hQ : Q≠0)
    (hp : ∀ a∈P.roots,a∈A) (hq : ∀ a∈Q.roots,a∈A)
    (hgap : ∀ i<n,∀ x∈A,∀ y∈A,strictDiskDist O x y≤ρ i ∨ ρ (i+1)≤strictDiskDist O x y)
    (hcross : ∀ i<n,∀ x∈A,¬(strictDiskGaussRat O x (ρ i) P Q<1 ∧
        1<strictDiskGaussRat O x (ρ (i+1)) P Q ∨
        strictDiskGaussRat O x (ρ (i+1)) P Q<1 ∧ 1<strictDiskGaussRat O x (ρ i) P Q))
    (hlo : strictDiskUpCharge O A (ρ 0) P Q=0)
    (hhi : strictDiskDownCharge O A (ρ (n-1)) (ρ n) P Q=0)
    (hterm : (∑ C∈strictDiskLevel O A (ρ n),strictDiskHighIndicator O
        (strictDiskLevelValue O (ρ n) C P Q)*strictDiskClusterSlope P Q C) -
      (∑ B∈strictDiskLevel O A (ρ 0),strictDiskHighIndicator O
        (strictDiskLevelValue O (ρ 0) B P Q)*strictDiskClusterSlope P Q B)=(P.natDegree:ℤ)) :
    (∑ i∈Finset.range (n-1),∑ C∈strictDiskLevel O A (ρ (i+1)),
      strictDiskBoundaryDegreeAt O A C (ρ i) (ρ (i+1)) P Q)=P.natDegree := by
  have hsum := strictDisk_grid_global_charge O A ρ n hρ hnz P Q hP hQ hp hq hgap hcross
  rw [hterm] at hsum
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  subst n
  have hs := strictDisk_sum_shift (fun i=>strictDiskUpCharge O A (ρ i) P Q)
    (fun i=>strictDiskDownCharge O A (ρ i) (ρ (i+1)) P Q) k
  rw [show k.succ-1=k by omega] at hhi
  rw [hlo,hhi,add_zero,zero_add] at hs
  rw [hs] at hsum
  rw [show k.succ-1=k by omega]
  apply Int.ofNat.inj
  change ((∑ i∈Finset.range k,∑ C∈strictDiskLevel O A (ρ (i+1)),strictDiskBoundaryDegreeAt O A C (ρ i) (ρ (i+1)) P Q:ℕ):ℤ)=(P.natDegree:ℤ)
  rw [Nat.cast_sum]
  simp_rw [strictDisk_level_degree_cast]
  exact hsum

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_level_degree_cast
#print axioms Conjectures.Erdos.P931.strictDisk_reduced_degree_sum
