module
public import Conjectures.Erdos.P931.UpperEndpointEqualReverseCapacity

/-! The unshared late point, if present, is uniquely zero. Affine
reverse traces mean that an interior exception cannot cost more
than D; an endpoint exception improves the endpoint average. -/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial FiberNewtonTrace LowerEndpoint
open scoped BigOperators
noncomputable section

theorem affineSharedOuter
    (n : ℕ) (hn : 0<n) (s L : ℕ→ℝ) (E C₀ D : ℝ)
    (hL : ∀ j≤n,L j=E*(j:ℝ)+C₀)
    (hs : ∀ j≤n,0≤s j ∧ s j≤D ∧ s j≤L j)
    (j₀ : ℕ) (hj₀ : j₀≤n)
    (honly : ∀ j≤n,j≠j₀→L j=s j) :
    (s 0+s n)/2≤((∑ j∈Finset.range (n+1),s j)+D)/((n:ℝ)+1) := by
  let H := L j₀-s j₀
  have hH : 0≤H := sub_nonneg.mpr (hs j₀ hj₀).2.2
  have hD : 0≤D := (hs 0 (by omega)).1.trans (hs 0 (by omega)).2.1
  have hnR : (1:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hSum : (∑ j∈Finset.range (n+1),L j)=
      (∑ j∈Finset.range (n+1),s j)+H := by
    calc
      _=∑ j∈Finset.range (n+1),(s j+(if j=j₀ then H else 0)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j≤n := by have := Finset.mem_range.mp hj; omega
        by_cases hh : j=j₀
        · subst j
          simp [H]
        · simp only [ite_eq_right hh,add_zero,honly j hj' hh]
      _=_ := by
        have hIndicator : (∑ j∈Finset.range (n+1),(if j=j₀ then H else 0))=H := by
          rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_range.mpr (by omega))]
          · simp
          · intro j _ hj
            exact ite_eq_right hj
        rw [Finset.sum_add_distrib,hIndicator]
  have hMean : (∑ j∈Finset.range (n+1),L j)=((n:ℝ)+1)*(L 0+L n)/2 := by
    calc
      _=∑ j∈Finset.range (n+1),(E*(j:ℝ)+C₀) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hL j (by have := Finset.mem_range.mp hj; omega)
      _=E*(∑ j∈Finset.range (n+1),(j:ℝ))+((n:ℝ)+1)*C₀ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_range]
        push_cast
        ring
      _=_ := by
        have hh := realSumId n
        have hsum : (∑ j∈Finset.range (n+1),(j:ℝ))=(n:ℝ)*((n:ℝ)+1)/2 := by linarith only [hh]
        rw [hsum,hL 0 (by omega),hL n le_rfl,Nat.cast_zero]
        ring
  rw [hSum] at hMean
  apply (le_div_iff₀ (by positivity)).2
  by_cases h0 : j₀=0
  · subst j₀
    have hn0 : n≠0 := by omega
    rw [honly n le_rfl hn0] at hMean
    have h0' : L 0=s 0+H := by unfold H; ring
    rw [h0'] at hMean
    have hh := mul_nonneg hH (by linarith : 0≤((n:ℝ)+1)/2-1)
    nlinarith only [hMean,hh,hD]
  by_cases hN : j₀=n
  · subst j₀
    have h0n : 0≠n := by omega
    rw [honly 0 (by omega) h0n] at hMean
    have hn' : L n=s n+H := by unfold H; ring
    rw [hn'] at hMean
    have hh := mul_nonneg hH (by linarith : 0≤((n:ℝ)+1)/2-1)
    nlinarith only [hMean,hh,hD]
  have h0' := honly 0 (by omega) (fun h=>h0 h.symm)
  have hN' := honly n le_rfl (fun h=>hN h.symm)
  have hjR : (j₀:ℝ)≤(n:ℝ) := by exact_mod_cast hj₀
  have hLD : L j₀≤D := by
    by_cases hE : 0≤E
    · have hh : L j₀≤L n := by
        rw [hL j₀ hj₀,hL n le_rfl]
        linarith only [mul_le_mul_of_nonneg_left hjR hE]
      exact hh.trans (by rw [hN']; exact (hs n le_rfl).2.1)
    · have hh : L j₀≤L 0 := by
        rw [hL j₀ hj₀,hL 0 (by omega),Nat.cast_zero,mul_zero,zero_add]
        linarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hE) (show 0≤(j₀:ℝ) by positivity)]
      exact hh.trans (by rw [h0']; exact (hs 0 (by omega)).2.1)
  have hHD : H≤D := by unfold H; linarith only [hLD,(hs j₀ hj₀).1]
  rw [h0',hN'] at hMean
  linarith only [hMean,hHD]

theorem sharedOuterReverseActual
    (F G : RatFunc ℂ) (n : ℕ) (hn : 0<n)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hExclusive : ∀ j≤n,∀ a∈markedFibre G j,
      (¬∃ i≤n,a∈markedFibre F i)→a=0)
    (E C₀ : ℝ)
    (hL : ∀ j≤n,fullReverse F G n j=E*(j:ℝ)+C₀) :
    (sharedReverse F G n 0+sharedReverse F G n n)/2≤
      ((∑ j∈Finset.range (n+1),sharedReverse F G n j)+(G.num.natDegree:ℝ))/((n:ℝ)+1) := by
  classical
  have hs : ∀ j≤n,0≤sharedReverse F G n j ∧
      sharedReverse F G n j≤(G.num.natDegree:ℝ) ∧ sharedReverse F G n j≤fullReverse F G n j := by
    intro j _
    refine ⟨?_ ,sharedReverse_le_degree F G n j hn hFroots hGroots hF hG,?_⟩
    · unfold sharedReverse
      apply Finset.sum_nonneg
      intro a _
      exact mul_nonneg (by positivity) (reverseRho_nonneg _ _)
    · unfold sharedReverse fullReverse
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        exact (Finset.mem_filter.mp ha).1
      · intro a _ _
        exact mul_nonneg (by positivity) (reverseRho_nonneg _ _)
  have hzero (j : ℕ) (hj : j≤n) :
      (∀ a∈markedFibre G j,a∈allEarly F n)→fullReverse F G n j=sharedReverse F G n j := by
    intro hall
    unfold fullReverse sharedReverse sharedLateSet
    rw [Finset.filter_true_of_mem hall]
  have hexcl (j : ℕ) (hj : j≤n) (a : ℂ) (ha : a∈markedFibre G j) (hna : a∉allEarly F n) :
      a=0 := by
    apply hExclusive j hj a ha
    rintro ⟨i,hi,hia⟩
    exact hna (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by omega),hia⟩)
  by_cases h₀ : ∃ j≤n, (0:ℂ)∈markedFibre G j ∧ (0:ℂ)∉allEarly F n
  · obtain ⟨j₀,hj₀,ha,_⟩ := h₀
    apply affineSharedOuter n hn (sharedReverse F G n) (fullReverse F G n) E C₀
      (G.num.natDegree:ℝ) hL hs j₀ hj₀
    intro j hj hne
    apply hzero j hj
    intro a ha'
    by_contra hn'
    have hzero' := hexcl j hj a ha' hn'
    subst a
    have hd : Disjoint (markedFibre G j) (markedFibre G j₀) :=
      allMarkedFibre_disjoint G n hGroots hG
        (show j∈(↑(Finset.range (n+1)):Set ℕ) from Finset.mem_range.mpr (by omega))
        (show j₀∈(↑(Finset.range (n+1)):Set ℕ) from Finset.mem_range.mpr (by omega)) hne
    exact Finset.disjoint_left.mp hd ha' ha
  · apply affineSharedOuter n hn (sharedReverse F G n) (fullReverse F G n) E C₀
      (G.num.natDegree:ℝ) hL hs 0 (by omega)
    intro j hj _
    apply hzero j hj
    intro a ha
    by_contra hna
    have hz := hexcl j hj a ha hna
    subst a
    exact h₀ ⟨j,hj,ha,hna⟩

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.affineSharedOuter
#print axioms Conjectures.Erdos.P931.UpperEndpoint.sharedOuterReverseActual
