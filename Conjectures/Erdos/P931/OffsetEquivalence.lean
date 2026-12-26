module
public import Conjectures.Erdos.P931.ChallengeContract
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

/-! Coordinate change between the natural offsets and the two positive
integer first entries. The block can be any presentation of the exact product. -/
namespace P931.ChallengeContract
open Finset

def pair {α : Type} (a b : α) (i : Fin 2) := if i = 0 then a else b

def starts (p : ℕ × ℕ) : Fin 2 → ℤ := pair (p.1 + 1 : ℤ) (p.2 + 1 : ℤ)

theorem starts_injective : Function.Injective starts := by
  intro p q h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  simp [starts, pair] at h₀ h₁
  exact Prod.ext h₀ h₁

theorem block_at_offset (k a : ℕ) :
    (∏ i ∈ range k, ((a : ℤ) + 1 + i)) =
      ((∏ j ∈ Icc 1 k, (a + j) : ℕ) : ℤ) := by
  rw [Nat.cast_prod]
  refine prod_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Icc]
    omega
  · intro i _ j _ h
    exact Nat.add_right_cancel h
  · intro j hj
    rw [mem_Icc] at hj
    exact ⟨j-1, mem_range.mpr (by omega), by omega⟩
  · intro i _
    push_cast
    omega

theorem prime_block_iff (k a p : ℕ) (hp : p.Prime) :
    (p : ℤ) ∣ (∏ i ∈ range k, ((a : ℤ) + 1 + i)) ↔
      p ∈ (∏ j ∈ Icc 1 k, (a + j)).primeFactors := by
  have hn : (∏ j ∈ Icc 1 k, (a + j)) ≠ 0 := by
    apply Nat.ne_of_gt
    apply prod_pos
    intro j hj
    rw [mem_Icc] at hj
    omega
  rw [block_at_offset, Nat.mem_primeFactors_of_ne_zero hn, and_iff_right hp]
  exact_mod_cast Iff.rfl

def integerPairs (block : ℕ → ℤ → ℤ) (k l : ℕ) : Set (Fin 2 → ℤ) :=
  {x | (∀ i, 1 ≤ x i) ∧
    (∀ i j : Fin 2, ∀ p : ℕ, p.Prime →
      ((p : ℤ) ∣ block (pair k l i) (x i) ↔ (p : ℤ) ∣ block (pair k l j) (x j))) ∧
    x 0 + (k : ℤ) ≤ x 1}

theorem starts_mem_iff (block : ℕ → ℤ → ℤ)
    (hb : ∀ k x, block k x = ∏ i ∈ range k, (x + (i : ℤ)))
    (k l : ℕ) (p : ℕ × ℕ) :
    starts p ∈ integerPairs block k l ↔ p ∈ truePairs k l := by
  have h0 : starts p 0 = (p.1 : ℤ) + 1 := rfl
  have h1 : starts p 1 = (p.2 : ℤ) + 1 := rfl
  constructor
  · rintro ⟨_, h, hgap⟩
    rw [h0,h1] at hgap
    refine ⟨by omega, ?_⟩
    ext q
    by_cases hq : q.Prime
    · have ht := h 0 1 q hq
      rw [hb,hb,h0,h1,prime_block_iff _ _ q hq,prime_block_iff _ _ q hq] at ht
      exact ht
    · simp only [Nat.mem_primeFactors,hq,false_and]
  · rintro ⟨hgap,h⟩
    refine ⟨?_, ?_, by rw [h0,h1]; omega⟩
    · intro i
      fin_cases i <;> simp [starts, pair]
    · intro i j q hq
      have eq : (q : ℤ) ∣ block k (starts p 0) ↔ (q : ℤ) ∣ block l (starts p 1) := by
        rw [hb,hb,h0,h1,prime_block_iff _ _ q hq,prime_block_iff _ _ q hq,h]
      fin_cases i <;> fin_cases j
      · rfl
      · exact eq
      · exact eq.symm
      · rfl

theorem finite_offsets_iff (block : ℕ → ℤ → ℤ)
    (hb : ∀ k x, block k x = ∏ i ∈ range k, (x + (i : ℤ)))
    (k l : ℕ) :
    (truePairs k l).Finite ↔ (integerPairs block k l).Finite := by
  have he : starts '' truePairs k l = integerPairs block k l := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact (starts_mem_iff block hb k l p).2 hp
    · intro hx
      let p := ((x 0 - 1).toNat, (x 1 - 1).toNat)
      have h0 := hx.1 0
      have h1 := hx.1 1
      have hp : starts p = x := by
        funext i
        fin_cases i <;> simp [starts, pair, p] <;> omega
      exact ⟨p,(starts_mem_iff block hb k l p).1 (hp.symm ▸ hx),hp⟩
  rw [← he, Set.finite_image_iff starts_injective.injOn]

end P931.ChallengeContract
#print axioms P931.ChallengeContract.starts_mem_iff
#print axioms P931.ChallengeContract.finite_offsets_iff

namespace P931.ChallengeContract

/-- The original quantifiers and the unbounded positive-start formulation. -/
theorem erdos931_iff_integer_pairs :
    (∀ k l : ℕ, 3 ≤ l → l ≤ k →
      { (a, b) : ℕ × ℕ | a + k ≤ b ∧
        (∏ i ∈ Finset.Icc 1 k, (a + i)).primeFactors =
        (∏ j ∈ Finset.Icc 1 l, (b + j)).primeFactors }.Finite) ↔
    ∀ k l : ℕ, 3 ≤ l → l ≤ k →
      (integerPairs (fun n x => ∏ i ∈ Finset.range n, (x + (i : ℤ))) k l).Finite := by
  rw [← erdos931_statement_iff]
  unfold Erdos931Statement
  exact forall_congr' fun k => forall_congr' fun l =>
    forall_congr' fun _ => forall_congr' fun _ =>
      finite_offsets_iff _ (fun _ _ => rfl) k l

end P931.ChallengeContract
#check P931.ChallengeContract.erdos931_iff_integer_pairs
#print axioms P931.ChallengeContract.erdos931_iff_integer_pairs
