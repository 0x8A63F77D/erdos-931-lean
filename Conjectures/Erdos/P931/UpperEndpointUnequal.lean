module
public import Conjectures.Erdos.P931.UpperEndpointCapacity

/-!
# Exclusion of every unequal-length upper endpoint

The endpoint binomial numerators are one at the two extreme early
labels. Hence both actual extreme moments are at most M; the
strictly convex quadratic yields the strict bound at every interior
label. Summing the tangent bounds gives M·2^n < D·2^r. The endpoint
degree identity contradicts this if n>r≥2.
-/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial FiberNewtonTrace LowerEndpoint
open scoped BigOperators
noncomputable section

theorem markedMoment_extremeBound
    (F G : RatFunc ℂ) (n r i : ℕ) (c : ℂ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hchoose : Nat.choose n i=1)
    (hEarly : ∀ a∈markedFibre F i, markedMultiplicity F i a=1 ∧
      ∃ j≤r,a∈markedFibre G j)
    (hW : ∀ j≤r, ∀ a∈markedFibre F i, a∈markedFibre G j →
      ((endpointNormalizedW r (n+1) c F a)^2).re =
        (Nat.choose n i:ℝ)^2/((markedMultiplicity G j a:ℝ)^2*(Nat.choose r j:ℝ)^2)) :
    markedMoment F n r c i≤(F.num.natDegree:ℝ) := by
  unfold markedMoment
  calc
    _ ≤ ∑ a∈markedFibre F i,(1:ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨_,j,hj,hja⟩ := hEarly a ha
      have hG0 : G.num-C (j:ℂ)*G.denom≠0 := by
        rw [ratFunc_denom_eq_X_pow G hGroots,← fibrePolynomial]
        exact fibrePolynomial_nonzero G.num G.denom.natDegree hG _
      have hm : 0<markedMultiplicity G j a := by
        unfold markedMultiplicity
        exact (rootMultiplicity_pos hG0).mpr
          ((mem_roots hG0).mp (Multiset.mem_toFinset.mp hja))
      have hmR : 1≤(markedMultiplicity G j a:ℝ) :=
        by exact_mod_cast (by omega : 1≤markedMultiplicity G j a)
      have hcR : 1≤(Nat.choose r j:ℝ) :=
        by exact_mod_cast (Nat.choose_pos hj)
      have hm2 : 1≤(markedMultiplicity G j a:ℝ)^2 := by
        nlinarith only [hmR,sq_nonneg ((markedMultiplicity G j a:ℝ)-1)]
      have hc2 : 1≤(Nat.choose r j:ℝ)^2 := by
        nlinarith only [hcR,sq_nonneg ((Nat.choose r j:ℝ)-1)]
      have hden : 1≤(markedMultiplicity G j a:ℝ)^2*(Nat.choose r j:ℝ)^2 := by
        calc
          (1:ℝ)=1*1 := by norm_num
          _≤_ := mul_le_mul hm2 hc2 (by norm_num) (by positivity)
      rw [hW j hj a ha hja,hchoose,Nat.cast_one,one_pow]
      exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden)).2
        (by simpa only [one_mul] using hden)
    _ = ((markedFibre F i).card:ℝ) := by simp
    _ = _ := markedFibre_cardReal F i hFroots hF (fun a ha => (hEarly a ha).1)

/-- The strict trace inequality uses the whole quadratic, not only
pointwise bounds at the marked roots. -/
theorem interiorMoment_lt
    (S : ℕ → ℝ) (A B C₀ M : ℝ) (n i : ℕ)
    (hA : 0 < A) (hi : 0 < i) (hin : i < n)
    (hR : ∀ j≤n,S j=A*(j:ℝ)^2+B*(j:ℝ)+C₀)
    (h₀ : S 0≤M) (hn : S n≤M) :
    S i<M := by
  have hzero : S 0=C₀ := by simpa using hR 0 (by omega)
  have hir : (0:ℝ)<(i:ℝ) := by exact_mod_cast hi
  have hinr : (i:ℝ)<(n:ℝ) := by exact_mod_cast hin
  have hnpos : 0<(n:ℝ) := lt_trans hir hinr
  have hleft : (n:ℝ)*S i<((n:ℝ)-(i:ℝ))*S 0+(i:ℝ)*S n := by
    rw [hR i hin.le,hzero,hR n le_rfl]
    exact positiveQuadratic_chord A B C₀ (n:ℝ) (i:ℝ) hA hir hinr
  have hright : ((n:ℝ)-(i:ℝ))*S 0+(i:ℝ)*S n≤(n:ℝ)*M := by
    calc
      _ ≤ ((n:ℝ)-(i:ℝ))*M+(i:ℝ)*M :=
        add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hinr.le))
          (mul_le_mul_of_nonneg_left hn hir.le)
      _ = _ := by ring
  by_contra! hnot
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hnot hnpos.le)) (hleft.trans_le hright)

/-- All marked moments are at most M, with at least one strict
interior inequality; this turns the actual capacity into a strict
exponential inequality. -/
theorem weightedMoment_gap
    (S : ℕ → ℝ) (A B C₀ M D : ℝ) (n r : ℕ) (hn : 2≤n)
    (hA : 0<A) (hR : ∀ i≤n,S i=A*(i:ℝ)^2+B*(i:ℝ)+C₀)
    (h₀ : S 0≤M) (hₙ : S n≤M)
    (hcap : (∑ i∈Finset.range (n+1),
      (Nat.choose n i:ℝ)*(3*M-S i)/2)≤D*2^r) :
    M*2^n < D*2^r := by
  have hu (i : ℕ) (hi : i≤n) : S i≤M := by
    by_cases h0 : i=0
    · simpa only [h0] using h₀
    by_cases h1 : i=n
    · simpa only [h1] using hₙ
    · exact (interiorMoment_lt S A B C₀ M n i hA
        (Nat.pos_of_ne_zero h0) (lt_of_le_of_ne hi h1) hR h₀ hₙ).le
  have hstrict := interiorMoment_lt S A B C₀ M n 1 hA (by decide : 0 < 1)
    (by omega) hR h₀ hₙ
  have hsum : (∑ i∈Finset.range (n+1),M*(Nat.choose n i:ℝ)) <
      ∑ i∈Finset.range (n+1),(Nat.choose n i:ℝ)*(3*M-S i)/2 := by
    apply Finset.sum_lt_sum
    · intro i hi
      have hh := hu i (by have := Finset.mem_range.mp hi; omega)
      calc
        _ = (Nat.choose n i:ℝ)*M := mul_comm _ _
        _ ≤ (Nat.choose n i:ℝ)*((3*M-S i)/2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by rw [mul_div_assoc]
    · refine ⟨1,Finset.mem_range.mpr (by omega),?_⟩
      have hp : 0<(Nat.choose n 1:ℝ) :=
        by exact_mod_cast Nat.choose_pos (by omega : 1≤n)
      calc
        _ = (Nat.choose n 1:ℝ)*M := mul_comm _ _
        _ < (Nat.choose n 1:ℝ)*((3*M-S 1)/2) :=
          mul_lt_mul_of_pos_left (by linarith) hp
        _ = _ := by rw [mul_div_assoc]
  rw [← Finset.mul_sum,realChooseSum] at hsum
  exact hsum.trans_le hcap

theorem upperBinomialGrowth (n r : ℕ) (hr : 2≤r) (hn : r<n) :
    n+1≤r*2^(n-r) := by
  have h (t : ℕ) : 1≤t → r+t+1≤r*2^t := by
    induction t with
    | zero => omega
    | succ t ih =>
      intro _
      by_cases ht : t=0
      · subst t
        simp
        omega
      · have hp := ih (by omega)
        rw [pow_succ,← Nat.mul_assoc]
        omega
  have hh := h (n-r) (by omega)
  omega

/-- The true normalized rational maps cannot realize an unequal-length
upper endpoint. This is the entire unequal-length geometric part of
the frozen upper-endpoint theorem, with the actual normalized real
pole/coefficient and root-sharing hypotheses. -/
theorem noUpperUnequalNormalized
    (F G : RatFunc ℂ) (n r : ℕ) (hr : 2≤r) (hn : r<n)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hFreal : F.num.leadingCoeff.im=0) (hGreal : G.num.leadingCoeff.im=0)
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) (r+1), a∈(G.num-C j*G.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) (n+1), a∈(F.num-C i*F.denom).roots)
    (hend : (r+1)*G.num.natDegree=(n+1)*F.num.natDegree+G.num.natDegree) :
    False := by
  obtain ⟨c,_,_,hEarly,hW,hcap,A,B,C₀,hA,hR⟩ :=
    actualUpperCapacity F G n r hFroots hGroots hF hG hmode hFreal hGreal hshare hend
  have h₀ := markedMoment_extremeBound F G n r 0 c hFroots hGroots hF hG
    (Nat.choose_zero_right n) (fun a ha => (hEarly 0 (by omega) a ha).2)
    (hW 0 (by omega))
  have hₙ := markedMoment_extremeBound F G n r n c hFroots hGroots hF hG
    (Nat.choose_self n) (fun a ha => (hEarly n le_rfl a ha).2)
    (hW n le_rfl)
  have hgap := weightedMoment_gap (markedMoment F n r c) A B C₀
    (F.num.natDegree:ℝ) (G.num.natDegree:ℝ) n r (by omega) hA hR h₀ hₙ hcap
  have hdeg : r*G.num.natDegree=(n+1)*F.num.natDegree := by
    rw [Nat.add_mul,Nat.one_mul] at hend
    omega
  have hdegR : (r:ℝ)*(G.num.natDegree:ℝ)=((n+1:ℕ):ℝ)*(F.num.natDegree:ℝ) :=
    by exact_mod_cast hdeg
  have hnum : ((n+1:ℕ):ℝ)≤(r:ℝ)*2^(n-r) :=
    by exact_mod_cast upperBinomialGrowth n r hr hn
  have hpow : (2:ℝ)^n=(2:ℝ)^(n-r)*(2:ℝ)^r := by
    rw [← pow_add,show n-r+r=n by omega]
  have hbound : (r:ℝ)*((G.num.natDegree:ℝ)*2^r)≤
      (r:ℝ)*((F.num.natDegree:ℝ)*2^n) := by
    calc
      _ = ((n+1:ℕ):ℝ)*(F.num.natDegree:ℝ)*2^r := by rw [← mul_assoc,hdegR]
      _ = ((n+1:ℕ):ℝ)*((F.num.natDegree:ℝ)*2^r) := by ring
      _ ≤ ((r:ℝ)*2^(n-r))*((F.num.natDegree:ℝ)*2^r) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = _ := by rw [hpow]; ring
  have hrpos : 0 < (r:ℝ) := by exact_mod_cast (by omega : 0 < r)
  exact (not_lt_of_ge hbound) (mul_lt_mul_of_pos_left hgap hrpos)

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.markedMoment_extremeBound
#print axioms Conjectures.Erdos.P931.UpperEndpoint.interiorMoment_lt
#print axioms Conjectures.Erdos.P931.UpperEndpoint.weightedMoment_gap
#print axioms Conjectures.Erdos.P931.UpperEndpoint.upperBinomialGrowth
#print axioms Conjectures.Erdos.P931.UpperEndpoint.noUpperUnequalNormalized
