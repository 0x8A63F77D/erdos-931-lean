module
public import Erdos931.Geometry.Disks.StrictDiskActualComparison
public import Erdos931.Geometry.Disks.StrictDiskReducedDegreeSum
public import Erdos931.Geometry.Disks.StrictDiskAllCentres

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]

/-- All actual global disk-tree data required by the finite prime
charge: exact grid, genuine terminal cuts, actual normalized
comparison, and sums of reduced degrees. -/
structure StrictDiskGlobalData (O : ValuationSubring K) (A : Finset K)
    (ρ : ℕ→O.ValueGroup) (n : ℕ) (P Q U V : K[X]) (M D : ℕ) : Prop where
  pos : 0<n
  grid : StrictDiskActualGrid O A ρ n P Q U V
  lower : strictDiskLowerRadius O A (ρ 0)
  upper : strictDiskUpperRadius O A (ρ n)
  lowerSigns : ∀ x∈A,∀ t : O.ValueGroup,0<t→t≤ρ 0→
    strictDiskLowerSign O x t P Q ∧ strictDiskLowerSign O x t U V
  upperSigns : ∀ x∈A,∀ t : O.ValueGroup,ρ n≤t→
    1<strictDiskGaussRat O x t P Q ∧ 1<strictDiskGaussRat O x t U V
  compareLevel : ∀ i≤n,∀ B∈strictDiskLevel O A (ρ i),
    strictDiskLevelCompare O (ρ i) B P Q U V M D≤1
  compareAll : ∀ x : K,∀ t : O.ValueGroup,0<t→strictDiskComparison O x t P Q U V M D≤1
  earlyDegreeSum : (∑ i∈Finset.range (n-1),∑ C∈strictDiskLevel O A (ρ (i+1)),
      strictDiskBoundaryDegreeAt O A C (ρ i) (ρ (i+1)) P Q)=P.natDegree
  lateDegreeSum : (∑ i∈Finset.range (n-1),∑ C∈strictDiskLevel O A (ρ (i+1)),
      strictDiskBoundaryDegreeAt O A C (ρ i) (ρ (i+1)) U V)=U.natDegree

/-- The global actual comparison extends from grid hull and tails
to every disk, including centers not in the finite anchor set. -/
theorem strictDisk_comparison_all_discs (O : ValuationSubring K) (A : Finset K)
    (hA : A.Nonempty) (ρ : ℕ→O.ValueGroup) (n : ℕ)
    (P Q U V : K[X]) (hPn : P≠0) (hQn : Q≠0) (hUn : U≠0) (hVn : V≠0)
    (hcopF : IsCoprime P Q) (hcopG : IsCoprime U V)
    (hcommon : ∀ x : K,x∈Q.roots ↔ x∈V.roots)
    (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (hU : ∀ a∈U.roots,a∈A) (hV : ∀ a∈V.roots,a∈A)
    (M D : ℕ)
    (hprop : ∀ x∈Q.roots,(D:ℤ)*strictDiskSingletonSlope P Q x=(M:ℤ)*strictDiskSingletonSlope U V x)
    (hpropInf : (D:ℤ)*((P.natDegree:ℤ)-Q.natDegree)=(M:ℤ)*((U.natDegree:ℤ)-V.natDegree))
    (G : StrictDiskActualGrid O A ρ n P Q U V)
    (hlo : strictDiskLowerRadius O A (ρ 0)) (hhi : strictDiskUpperRadius O A (ρ n))
    (hLow : ∀ x∈A,∀ t : O.ValueGroup,0<t→t≤ρ 0→
        strictDiskLowerSign O x t P Q ∧ strictDiskLowerSign O x t U V)
    (hHigh : ∀ x∈A,∀ t : O.ValueGroup,ρ n≤t→
        1<strictDiskGaussRat O x t P Q ∧ 1<strictDiskGaussRat O x t U V)
    (hlevel : ∀ i≤n,∀ B∈strictDiskLevel O A (ρ i),
      strictDiskLevelCompare O (ρ i) B P Q U V M D≤1) :
    ∀ x : K,∀ t : O.ValueGroup,0<t→strictDiskComparison O x t P Q U V M D≤1 := by
  have hcenter (x : K) (hx : x∈A) (t : O.ValueGroup) (ht : 0<t) :
      strictDiskComparison O x t P Q U V M D≤1 := by
    by_cases h₀ : t≤ρ 0
    · obtain ⟨hFr,hGr⟩:=hLow x hx t ht h₀
      obtain ⟨hFs,hGs⟩:=hLow x hx (ρ 0) hlo.1 le_rfl
      exact strictDisk_lower_tail_comparison_le O A x hx t (ρ 0) ht h₀ hlo P Q U V
        hPn hQn hUn hVn hcopF hcopG hcommon hP hQ hU hV M D hprop hFr hFs hGr hGs
        (strictDisk_center_comparison_of_level O A (ρ 0) P Q U V M D (hlevel 0 (Nat.zero_le _)) x hx)
    · by_cases hn : ρ n≤t
      · obtain ⟨hFr,hGr⟩:=hHigh x hx (ρ n) le_rfl
        obtain ⟨hFs,hGs⟩:=hHigh x hx t hn
        exact strictDisk_upper_tail_comparison_le O A x hx (ρ n) t hhi hn P Q U V
          hP hQ hU hV (IsAlgClosed.splits _) (IsAlgClosed.splits _) (IsAlgClosed.splits _) (IsAlgClosed.splits _)
          M D hFr.le hFs.le hGr.le hGs.le hpropInf
          (strictDisk_center_comparison_of_level O A (ρ n) P Q U V M D (hlevel n le_rfl) x hx)
      · exact strictDisk_comparison_on_grid_hull O A ρ n P Q U V M D hP hQ hU hV
          G hlevel x hx t (le_of_not_ge h₀) (le_of_not_ge hn)
  intro x t ht
  obtain ⟨a,ha,s,hts,hnorm⟩:=strictDisk_anchor_poly_norm O A hA x t
  unfold strictDiskComparison strictDiskPositiveNorm strictDiskGaussRat
  rw [hnorm P hP,hnorm Q hQ,hnorm U hU,hnorm V hV]
  exact hcenter a ha s (ht.trans_le hts)

/-- Construct the complete actual global disk geometry, with genuine
degree conservation. Only the single local late-boundary rejection
remains an arithmetic marked-fiber input. -/
theorem strictDisk_actual_global_data (O : ValuationSubring K) (A : Finset K) (hA : A.Nonempty)
    (β : O.ValueGroup) (hβ : 0<β) (hβ1 : β<1)
    (P Q U V : K[X]) (hPn : P≠0) (hQn : Q≠0) (hUn : U≠0) (hVn : V≠0)
    (hcopF : IsCoprime P Q) (hcopG : IsCoprime U V)
    (hcommon : ∀ x : K,x∈Q.roots ↔ x∈V.roots)
    (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (hU : ∀ a∈U.roots,a∈A) (hV : ∀ a∈V.roots,a∈A)
    (M D : ℕ) (hdegF : Q.natDegree<P.natDegree) (hdegG : V.natDegree<U.natDegree)
    (hprop : ∀ x∈Q.roots,(D:ℤ)*strictDiskSingletonSlope P Q x=(M:ℤ)*strictDiskSingletonSlope U V x)
    (hpropInf : (D:ℤ)*((P.natDegree:ℤ)-Q.natDegree)=(M:ℤ)*((U.natDegree:ℤ)-V.natDegree))
    (H : StrictDiskLateBoundaryReject O P Q U V) :
    ∃ ρ : ℕ→O.ValueGroup,∃ n : ℕ,StrictDiskGlobalData O A ρ n P Q U V M D := by
  obtain ⟨r,s,hr,hs,hrs,hLow,hHigh⟩:=strictDisk_both_tail_signs O A β hβ hβ1
    P Q U V hPn hQn hUn hVn hP hQ hU hV
    (IsAlgClosed.splits _) (IsAlgClosed.splits _) (IsAlgClosed.splits _) (IsAlgClosed.splits _) hdegF hdegG
  have hdist : ∀ x∈A,∀ y∈A,strictDiskDist O x y=0 ∨
      r≤strictDiskDist O x y ∧ strictDiskDist O x y≤s := by
    intro x hx y hy
    by_cases h : x=y
    · subst y
      exact Or.inl (by simp [strictDiskDist])
    · exact Or.inr ⟨(hr.2 x hx y hy h).le,(hs.2 x hx y hy).le⟩
  obtain ⟨ρ,n,hn,hρ0,hρn,G⟩:=strictDisk_construct_grid O A r s hr.1.ne' hrs hdist
    P Q U V hPn hQn hUn hVn hP hQ hU hV
  rw [←hρ0] at hr hLow
  rw [←hρn] at hs hHigh
  have hLow' := fun x hx=>hLow x hx (ρ 0) hr.1 le_rfl
  have hHigh' := fun x hx=>hHigh x hx (ρ n) le_rfl
  have hlevel := strictDisk_level_comparison_actual O A hA ρ n P Q U V
    hPn hQn hUn hVn hcopF hcopG hcommon hP hQ hU hV M D
    (Nat.zero_le _ |>.trans_lt hdegF) hprop hpropInf G hr hs hLow' hHigh' H
  have hcmp := strictDisk_comparison_all_discs O A hA ρ n P Q U V hPn hQn hUn hVn
    hcopF hcopG hcommon hP hQ hU hV M D hprop hpropInf G hr hs hLow hHigh hlevel
  have hrs' : ρ 0≤ρ n := by rw [hρ0,hρn];exact hrs.le
  have hsum (L R : K[X]) (hLn : L≠0) (hRn : R≠0) (hcop : IsCoprime L R)
      (hL : ∀ x∈L.roots,x∈A) (hR : ∀ x∈R.roots,x∈A)
      (hlo : ∀ x∈A,strictDiskLowerSign O x (ρ 0) L R)
      (hhi : ∀ x∈A,1<strictDiskGaussRat O x (ρ n) L R)
      (hcross : ∀ i<n,∀ x∈A,¬(strictDiskGaussRat O x (ρ i) L R<1 ∧
        1<strictDiskGaussRat O x (ρ (i+1)) L R ∨
        strictDiskGaussRat O x (ρ (i+1)) L R<1 ∧ 1<strictDiskGaussRat O x (ρ i) L R)) :
      (∑ i∈Finset.range (n-1),∑ C∈strictDiskLevel O A (ρ (i+1)),
      strictDiskBoundaryDegreeAt O A C (ρ i) (ρ (i+1)) L R)=L.natDegree := by
    exact strictDisk_reduced_degree_sum O A ρ n hn G.strict (fun i hi=>G.nz i hi.le)
      L R hLn hRn hL hR G.gap hcross
      (strictDisk_tail_upCharge_zero O A (ρ 0) hr L R hlo)
      (strictDisk_tail_downCharge_zero O A (ρ (n-1)) (ρ n) hs hA L R hhi)
      (strictDisk_tail_degree_flux O A (ρ 0) (ρ n) hr hs hrs' hA L R hLn hRn hcop hL hR
        (IsAlgClosed.splits _) (IsAlgClosed.splits _) hlo hhi)
  exact ⟨ρ,n,hn,G,hr,hs,hLow,hHigh,hlevel,hcmp,
    hsum P Q hPn hQn hcopF hP hQ (fun x hx=>(hLow' x hx).1) (fun x hx=>(hHigh' x hx).1) G.earlyCross,
    hsum U V hUn hVn hcopG hU hV (fun x hx=>(hLow' x hx).2) (fun x hx=>(hHigh' x hx).2) G.lateCross⟩

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_comparison_all_discs
#print axioms Conjectures.Erdos.P931.strictDisk_actual_global_data
