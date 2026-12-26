module
public import Conjectures.Erdos.P931.StrictDiskConstructGrid
public import Conjectures.Erdos.P931.StrictDiskGlobalComparison
public import Conjectures.Erdos.P931.StrictDiskComparisonRange
public import Conjectures.Erdos.P931.StrictDiskUnitLevel

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

/-- Local geometric assertion still needed from the marked-fiber
argument: a genuine nonconstant unit reduction of the late map
forces the early map's Gauss value to be at most one. The hypothesis
mentions only a single actual affine disk and its actual reduced
late map, never a global comparison. -/
def StrictDiskLateBoundaryReject (O : ValuationSubring K) (P Q U V : K[X]) : Prop :=
  ∀ (x τ c : K),τ≠0→c≠0→∀ (A B : O[X]),
    A.map O.subtype=Polynomial.C c*(U.comp (Polynomial.C τ*X+Polynomial.C x))→
    B.map O.subtype=Polynomial.C c*(V.comp (Polynomial.C τ*X+Polynomial.C x))→
    A.map (IsLocalRing.residue O)≠0→B.map (IsLocalRing.residue O)≠0→
    ∀ f : RatFunc (IsLocalRing.ResidueField O),
    f=algebraMap _ _ (A.map (IsLocalRing.residue O)) /
      algebraMap _ _ (B.map (IsLocalRing.residue O))→
    0<max f.num.natDegree f.denom.natDegree→
    strictDiskGaussRat O x (O.valuation τ) P Q≤1

/-- A convenient equivalent formulation with the literal Gauss
value, rather than the singleton-anchor level value. -/
theorem strictDisk_lateBoundaryReject_gauss (O : ValuationSubring K) (P Q U V : K[X])
    (H : StrictDiskLateBoundaryReject O P Q U V)
    (x τ c : K) (hτ : τ≠0) (hc : c≠0) (A B : O[X])
    (hA : A.map O.subtype=Polynomial.C c*(U.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hB : B.map O.subtype=Polynomial.C c*(V.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hAr : A.map (IsLocalRing.residue O)≠0) (hBr : B.map (IsLocalRing.residue O)≠0)
    (f : RatFunc (IsLocalRing.ResidueField O))
    (hf : f=algebraMap _ _ (A.map (IsLocalRing.residue O)) /
      algebraMap _ _ (B.map (IsLocalRing.residue O)))
    (hdeg : 0<max f.num.natDegree f.denom.natDegree) :
    strictDiskGaussRat O x (O.valuation τ) P Q≤1 := by
  exact H x τ c hτ hc A B hA hB hAr hBr f hf hdeg

variable [IsAlgClosed K]

/-- An actual unit vertex with a positive outgoing branch has a
nonconstant reduced late map, hence the local rejection hypothesis
bounds the actual early Gauss value. -/
theorem strictDisk_reject_unit_vertex (O : ValuationSubring K) (A C : Finset K)
    (P Q U V : K[X]) (hU : U≠0) (hV : V≠0)
    (hu : ∀ a∈U.roots,a∈A) (hv : ∀ a∈V.roots,a∈A)
    (r s : O.ValueGroup) (hrs : r<s) (hC : C∈strictDiskLevel O A s)
    (hgap : ∀ a∈A,∀ b∈A,strictDiskDist O a b≤r ∨ s≤strictDiskDist O a b)
    (hunit : strictDiskLevelValue O s C U V=1)
    (hpositive : 0<(strictDiskClusterSlope U V C).toNat+
        ∑ B∈strictDiskLevelChildren O A C r,(-strictDiskClusterSlope U V B).toNat)
    (H : StrictDiskLateBoundaryReject O P Q U V) :
    strictDiskLevelValue O s C P Q≤1 := by
  obtain ⟨x,hx,τ,hτ,hτv,c,hc,A',B',hA',hB',hAr,hBr,f,hf,hdeg⟩:=
    strictDisk_unit_level_reduced O A C U V hU hV hu hv r s hrs hC hgap hunit
  have hpos : 0<max f.num.natDegree f.denom.natDegree := hdeg ▸ hpositive
  have hb := strictDisk_lateBoundaryReject_gauss O P Q U V H x τ c hτ hc A' B' hA' hB'
    hAr hBr f hf hpos
  rw [hτv,←strictDisk_levelValue_center O A C s hC x hx P Q] at hb
  exact hb

/-- Instantiate the local boundary input of the global comparison
grid using actual unit normalization, actual reduced degree, and
positive branch slopes. Lower unit tails have zero late radial
slope; upper tails are strictly positive in late norm. -/
theorem strictDisk_comparison_grid_boundary (O : ValuationSubring K) (A : Finset K)
    (ρ : ℕ→O.ValueGroup) (n : ℕ)
    (P Q U V : K[X]) (hU : U≠0) (hV : V≠0)
    (hu : ∀ a∈U.roots,a∈A) (hv : ∀ a∈V.roots,a∈A)
    (G : StrictDiskActualGrid O A ρ n P Q U V)
    (hlo : ∀ B∈strictDiskLevel O A (ρ 0),strictDiskLevelValue O (ρ 0) B U V=1→
      strictDiskClusterSlope U V B=0)
    (_hhi : ∀ B∈strictDiskLevel O A (ρ n),1<strictDiskLevelValue O (ρ n) B U V)
    (H : StrictDiskLateBoundaryReject O P Q U V) :
    ∀ i<n,∀ B∈strictDiskLevel O A (ρ i),
    (strictDiskLevelValue O (ρ i) B U V=1→
      1<strictDiskLevelValue O (ρ (i+1)) (strictDiskParentAt O A (ρ (i+1)) B) U V→
      strictDiskLevelValue O (ρ i) B P Q≤1) ∧
    (strictDiskLevelValue O (ρ (i+1)) (strictDiskParentAt O A (ρ (i+1)) B) U V=1→
      1<strictDiskLevelValue O (ρ i) B U V→
      strictDiskLevelValue O (ρ (i+1)) (strictDiskParentAt O A (ρ (i+1)) B) P Q≤1) := by
  classical
  intro i hi B hB
  let C := strictDiskParentAt O A (ρ (i+1)) B
  obtain ⟨hC,hBC⟩:=strictDisk_parentAt O A B (ρ i) (ρ (i+1)) (G.strict i hi).le hB
  have he := strictDisk_levelValue_edge O A B (ρ i) (ρ (i+1)) (G.nz i hi.le)
    (G.strict i hi).le hB (G.gap i hi) U V hu hv
  have hw : 1<ρ (i+1)/ρ i := by
    rw [lt_div_iff₀ (pos_iff_ne_zero.mpr (G.nz i hi.le)),one_mul]
    exact G.strict i hi
  constructor
  · intro hBunit hCpos
    have hq : 0<strictDiskClusterSlope U V B := by
      by_contra! h
      have hpow : (ρ (i+1)/ρ i)^(strictDiskClusterSlope U V B)≤1 := by
        simpa only [zpow_zero] using zpow_le_zpow_right₀ hw.le h
      rw [hBunit,mul_one] at he
      rw [he] at hCpos
      exact hCpos.not_ge hpow
    have hi0 : 0 < i := by
      by_contra! hz
      have hz' : i=0 := by omega
      subst i
      exact hq.ne' (hlo B hB hBunit)
    have hi' : i-1 < n := by omega
    have hlt := G.strict (i-1) hi'
    have hgap := G.gap (i-1) hi'
    rw [show i-1+1=i by omega] at hlt hgap
    apply strictDisk_reject_unit_vertex O A B P Q U V hU hV hu hv (ρ (i-1)) (ρ i)
      hlt hB hgap hBunit _ H
    have hpos : 0<(strictDiskClusterSlope U V B).toNat := by omega
    exact Nat.lt_of_lt_of_le hpos (Nat.le_add_right _ _)
  · intro hCunit hBpos
    have hq : strictDiskClusterSlope U V B<0 := by
      by_contra! h
      have hpow := one_le_zpow₀ hw.le h
      have hh := mul_le_mul_of_nonneg_right hpow
        (show 0≤strictDiskLevelValue O (ρ i) B U V from zero_le)
      rw [one_mul,←he,hCunit] at hh
      exact hBpos.not_ge hh
    have hchild : B∈strictDiskLevelChildren O A C (ρ i) := Finset.mem_filter.mpr ⟨hB,hBC⟩
    apply strictDisk_reject_unit_vertex O A C P Q U V hU hV hu hv (ρ i) (ρ (i+1))
      (G.strict i hi) hC (G.gap i hi) hCunit _ H
    have hpos : 0<(-strictDiskClusterSlope U V B).toNat := by omega
    have hs := Finset.single_le_sum (f:=fun B=>(-strictDiskClusterSlope U V B).toNat)
      (fun _ _=>Nat.zero_le _) hchild
    omega

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_lateBoundaryReject_gauss
#print axioms Conjectures.Erdos.P931.strictDisk_reject_unit_vertex
#print axioms Conjectures.Erdos.P931.strictDisk_comparison_grid_boundary
