module
public import Erdos931.Geometry.Disks.StrictDiskTailPair
public import Erdos931.Geometry.Disks.StrictDiskLevelComparison

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

theorem strictDisk_lower_cluster (O : ValuationSubring K) (A : Finset K)
    (r : O.ValueGroup) (hr : strictDiskLowerRadius O A r) (x : K) (hx : x∈A) :
    strictDiskCluster O A x r={x} := by
  classical
  ext y
  rw [strictDisk_mem_cluster,Finset.mem_singleton]
  constructor
  · rintro ⟨hy,hxy⟩
    by_contra! hn
    exact (hr.2 x hx y hy (Ne.symm hn)).not_ge hxy
  · intro h
    subst y
    simp [hx,strictDiskDist]

theorem strictDisk_upper_cluster (O : ValuationSubring K) (A : Finset K)
    (r : O.ValueGroup) (hr : strictDiskUpperRadius O A r) (x : K) (hx : x∈A) :
    strictDiskCluster O A x r=A := by
  classical
  ext y
  rw [strictDisk_mem_cluster]
  exact ⟨And.left,fun hy=>⟨hy,(hr.2 x hx y hy).le⟩⟩

theorem strictDisk_lowerLevel_singleton (O : ValuationSubring K) (A B : Finset K)
    (r : O.ValueGroup) (hr : strictDiskLowerRadius O A r) (hB : B∈strictDiskLevel O A r) :
    ∃ x∈A,B={x} := by
  classical
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hB
  exact ⟨x,hx,strictDisk_lower_cluster O A r hr x hx⟩

theorem strictDisk_upperLevel_single (O : ValuationSubring K) (A : Finset K)
    (r : O.ValueGroup) (hr : strictDiskUpperRadius O A r) (hA : A.Nonempty) :
    strictDiskLevel O A r={A} := by
  classical
  ext B
  rw [strictDiskLevel,Finset.mem_image,Finset.mem_singleton]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact strictDisk_upper_cluster O A r hr x hx
  · intro h
    subst B
    obtain ⟨x,hx⟩ := hA
    exact ⟨x,hx,strictDisk_upper_cluster O A r hr x hx⟩

omit [Field K] in
theorem strictDisk_anchorCount_singleton (R : Multiset K) (x : K) :
    strictDiskAnchorCount R {x}=(by classical exact R.count x) := by
  classical
  rw [Multiset.count_eq_card_filter_eq]
  unfold strictDiskAnchorCount
  congr 1
  apply Multiset.filter_congr
  intro a _
  simp [eq_comm]

theorem strictDisk_clusterSlope_singleton (P Q : K[X]) (x : K) :
    strictDiskClusterSlope P Q {x}=strictDiskSingletonSlope P Q x := by
  classical
  unfold strictDiskClusterSlope strictDiskSingletonSlope
  rw [strictDisk_anchorCount_singleton,strictDisk_anchorCount_singleton,count_roots,count_roots]

omit [Field K] in
theorem strictDisk_anchorCount_all (R : Multiset K) (A : Finset K)
    (h : ∀x∈R,x∈A) : strictDiskAnchorCount R A=R.card := by
  classical
  unfold strictDiskAnchorCount
  rw [Multiset.filter_eq_self.mpr h]

theorem strictDisk_clusterSlope_all (P Q : K[X]) (A : Finset K)
    (hP : ∀x∈P.roots,x∈A) (hQ : ∀x∈Q.roots,x∈A)
    (hPs : P.Splits) (hQs : Q.Splits) :
    strictDiskClusterSlope P Q A=(P.natDegree:ℤ)-Q.natDegree := by
  unfold strictDiskClusterSlope
  rw [strictDisk_anchorCount_all P.roots A hP,strictDisk_anchorCount_all Q.roots A hQ,
    ←hPs.natDegree_eq_card_roots,←hQs.natDegree_eq_card_roots]

/-- At the actual lower terminal, any comparison>1 has zero outgoing
mode-dependent radial comparison slope. The missing degree terms are
the actual common finite poles, not hypothetical endpoints. -/
theorem strictDisk_comparison_terminal_lower (O : ValuationSubring K) (A B : Finset K)
    (r : O.ValueGroup) (hr : strictDiskLowerRadius O A r) (hB : B∈strictDiskLevel O A r)
    (P Q U V : K[X]) (hPn : P≠0) (hQn : Q≠0) (hUn : U≠0) (hVn : V≠0)
    (hcopF : IsCoprime P Q) (hcopG : IsCoprime U V)
    (hcommon : ∀ x : K,x∈Q.roots ↔ x∈V.roots)
    (M D : ℕ) (hprop : ∀ x∈Q.roots,
      (D:ℤ)*strictDiskSingletonSlope P Q x=(M:ℤ)*strictDiskSingletonSlope U V x)
    (hSigns : ∀ x∈A,strictDiskLowerSign O x r P Q∧strictDiskLowerSign O x r U V)
    (gHigh : Bool)
    (hCmp : 1<strictDiskLevelCompare O r B P Q U V M D)
    (hG : if gHigh then 1≤strictDiskLevelValue O r B U V else strictDiskLevelValue O r B U V≤1) :
    strictDiskCompareSlope P Q U V M D gHigh B=0 := by
  classical
  obtain ⟨x,hx,rfl⟩ := strictDisk_lowerLevel_singleton O A B r hr hB
  have hxb : x∈({x}:Finset K) := by simp
  have hFval := strictDisk_levelCompare_high_early O r {x} P Q U V M D hCmp
  rw [strictDisk_levelValue_center O A {x} r hB x hxb P Q] at hFval
  rw [strictDisk_levelValue_center O A {x} r hB x hxb U V] at hG
  have hF := (hSigns x hx).1
  have hGl := (hSigns x hx).2
  have hsF : strictDiskSingletonSlope P Q x≤0 := by
    by_contra! hn
    exact (hF.1 hn).not_ge hFval.le
  have hcF := strictDisk_singleton_coprime_slope P Q hPn hQn hcopF x
  have hcG := strictDisk_singleton_coprime_slope U V hUn hVn hcopG x
  unfold strictDiskCompareSlope
  rw [strictDisk_clusterSlope_singleton,strictDisk_clusterSlope_singleton]
  rcases lt_or_eq_of_le hsF with hneg|hz
  · have hq : x∈Q.roots := by by_contra hn; exact hneg.not_ge (hcF.2.1 hn)
    have hv := (hcommon x).mp hq
    have hgneg := hcG.1 hv
    have hgval := hGl.2 hgneg
    cases gHigh
    · exact False.elim (hgval.not_ge hG)
    · simp [hprop x hq]
  · have hq : x∉Q.roots := fun h=> (hcF.1 h).ne hz
    have hv : x∉V.roots := fun h=>hq ((hcommon x).mpr h)
    rw [hz,mul_zero]
    cases gHigh
    · simp
    · have hg0 : strictDiskSingletonSlope U V x=0 := by
        have hge := hcG.2.1 hv
        by_contra! hn
        have hh : 0<strictDiskSingletonSlope U V x := by omega
        exact (hGl.1 hh).not_ge hG
      simp [hg0]

/-- At the actual upper terminal the two maps have full degree slopes
and both are high, so their normalized comparison slope is zero. -/
theorem strictDisk_comparison_terminal_upper (O : ValuationSubring K) (A B : Finset K)
    (s : O.ValueGroup) (hs : strictDiskUpperRadius O A s) (hB : B∈strictDiskLevel O A s)
    (P Q U V : K[X])
    (hP : ∀ a∈P.roots,a∈A) (hQ : ∀ a∈Q.roots,a∈A)
    (hU : ∀ a∈U.roots,a∈A) (hV : ∀ a∈V.roots,a∈A)
    (hPs : P.Splits) (hQs : Q.Splits) (hUs : U.Splits) (hVs : V.Splits)
    (M D : ℕ) (hprop : (D:ℤ)*((P.natDegree:ℤ)-Q.natDegree)=
      (M:ℤ)*((U.natDegree:ℤ)-V.natDegree))
    (hSigns : ∀ x∈A,1<strictDiskGaussRat O x s P Q∧1<strictDiskGaussRat O x s U V)
    (gHigh : Bool)
    (hG : if gHigh then 1≤strictDiskLevelValue O s B U V else strictDiskLevelValue O s B U V≤1) :
    strictDiskCompareSlope P Q U V M D gHigh B=0 := by
  classical
  obtain ⟨x,hx⟩ := strictDisk_level_nonempty O A B s hB
  have hxA := strictDisk_level_subset O A B s hB hx
  rw [strictDisk_levelValue_center O A B s hB x hx U V] at hG
  have hA := strictDisk_upperLevel_single O A s hs ⟨x,hxA⟩
  have hBA : B=A := by rw [hA,Finset.mem_singleton] at hB; exact hB
  subst B
  cases gHigh
  · exact False.elim ((hSigns x hxA).2.not_ge hG)
  · unfold strictDiskCompareSlope
    rw [strictDisk_clusterSlope_all P Q A hP hQ hPs hQs,
      strictDisk_clusterSlope_all U V A hU hV hUs hVs]
    simp [hprop]

/-- At a genuine numerator root, the lower terminal provides a
comparison≤1 reference vertex (coprime denominator), not a postulate. -/
theorem strictDisk_lower_reference (O : ValuationSubring K) (A : Finset K)
    (r : O.ValueGroup) (_hr : strictDiskLowerRadius O A r)
    (P Q U V : K[X]) (hPn : P≠0) (hQn : Q≠0) (hcop : IsCoprime P Q)
    (hPs : P.Splits) (hdeg : 0<P.natDegree) (hP : ∀a∈P.roots,a∈A)
    (hSigns : ∀ x∈A,strictDiskLowerSign O x r P Q) (M D : ℕ) :
    ∃ B∈strictDiskLevel O A r,strictDiskLevelCompare O r B P Q U V M D≤1 := by
  classical
  have hcard : 0<P.roots.card := by rwa [←hPs.natDegree_eq_card_roots]
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  have hxA := hP x hx
  let B := strictDiskCluster O A x r
  have hB : B∈strictDiskLevel O A r := Finset.mem_image.mpr ⟨x,hxA,rfl⟩
  have hxb : x∈B := (strictDisk_mem_cluster O A x x r).mpr ⟨hxA,by simp [strictDiskDist,zero_le]⟩
  have hlow := (hSigns x hxA).1 ((strictDisk_singleton_coprime_slope P Q hPn hQn hcop x).2.2 hx)
  refine ⟨B,hB,?_⟩
  unfold strictDiskLevelCompare
  rw [strictDisk_levelValue_center O A B r hB x hxb P Q,max_eq_left hlow.le,one_pow]
  rw [div_le_iff₀ (pow_pos (zero_lt_one.trans_le (le_max_left _ _)) _),one_mul]
  exact one_le_pow₀ (le_max_left _ _)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_comparison_terminal_lower
#print axioms Conjectures.Erdos.P931.strictDisk_comparison_terminal_upper
#print axioms Conjectures.Erdos.P931.strictDisk_lower_reference
