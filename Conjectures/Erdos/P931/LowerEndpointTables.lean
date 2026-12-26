module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Floor

/-!
# Exact arithmetic for the lower endpoint

This file implements the pinned rational checks of evidence/check-lower.py
with the mathematical binomial coefficient (via a proved fast implementation).
The tables certify 104 interpolation bounds, nine cutoff inequalities, and
17 short rows. All computations use kernel reduction of exact integers and
rationals; no floating-point computation or native-decide axiom is used.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open scoped BigOperators

/-- Mathlib's factorial-based implementation with its bridge to Nat.choose. -/
def binom (n k : ℕ) : ℕ := Nat.fast_choose n k

theorem binom_eq_choose (n k : ℕ) : binom n k = n.choose k := by
  unfold binom
  rw [Nat.choose_eq_fast_choose]

def centralWeight (q : ℕ) : ℚ := (binom (q-1) (q/2) : ℚ)^2
def lateWeight (q i : ℕ) : ℚ := (binom (q-1) i : ℚ)^2
def lateZ (q : ℕ) : ℕ := binom (2*q-2) (q-1)
def lateMean (q : ℕ) : ℚ := (lateZ q : ℚ) / (q : ℚ)

/-- The central binomial used by the checker is indeed a maximum.
For even q the two middle entries of row q-1 agree. -/
theorem central_eq_middle (q : ℕ) (hq : 0 < q) :
    binom (q-1) (q/2) = binom (q-1) ((q-1)/2) := by
  simp only [binom_eq_choose]
  by_cases hpar : q % 2 = 0
  · obtain ⟨r, rfl⟩ : ∃ r : ℕ, q = 2*r+2 :=
      ⟨q/2-1, by omega⟩
    rw [show 2*r+2-1 = 2*r+1 by omega,
      show (2*r+2)/2 = r+1 by omega,
      show (2*r+1)/2 = r by omega]
    exact Nat.choose_symm_half r
  · rw [show q/2 = (q-1)/2 by omega]

theorem lateWeight_bounds {q i : ℕ} (hq : 0 < q) (hi : i < q) :
    1 ≤ lateWeight q i ∧ lateWeight q i ≤ centralWeight q := by
  have hp : 0 < binom (q-1) i := by
    rw [binom_eq_choose]
    exact Nat.choose_pos (by omega)
  have hm : binom (q-1) i ≤ binom (q-1) (q/2) := by
    rw [central_eq_middle q hq, binom_eq_choose, binom_eq_choose]
    exact Nat.choose_le_middle i (q-1)
  have hp' : (1 : ℚ) ≤ (binom (q-1) i : ℚ) := by exact_mod_cast (Nat.succ_le_of_lt hp)
  have hm' : (binom (q-1) i : ℚ) ≤ (binom (q-1) (q/2) : ℚ) := by exact_mod_cast hm
  have hnonneg : (0 : ℚ) ≤ (binom (q-1) i : ℚ) := by positivity
  unfold lateWeight centralWeight
  constructor
  · simpa using (pow_le_pow_left₀ (show (0:ℚ) ≤ 1 by norm_num) hp' 2)
  · exact pow_le_pow_left₀ hnonneg hm' 2

/-- The interpolation nodes a,...,h in the exact Lagrange formula. -/
def lowerNodes (q L : ℕ) : List ℕ :=
  let h := L/2
  let a := h-L/q
  (List.range (h-a+1)).map (fun j => a+j)

/-- Absolute value of the fraction belonging to one positive interpolation term. -/
def interpolationFactor (L j k : ℕ) : ℚ :=
  ((k*(L-k) : ℕ):ℚ) / (((((j:ℤ)-(k:ℤ)).natAbs)*(L-j-k) : ℕ):ℚ)

/-- Exactly E(q,L) from the paper: every other Lagrange node,
with the other nodes contributing to the product. -/
def interpolationBound (q L : ℕ) : ℚ :=
  let a := L/2-L/q
  let ns := lowerNodes q L
  centralWeight q *
    ((ns.filter (fun j => decide ((j-a)%2=0))).map (fun j =>
      ((ns.filter (fun k => decide (k ≠ j))).map
        (interpolationFactor L j)).prod / (binom L j : ℚ)^2)).sum

structure InterpRow where
  q : ℕ
  cutoff : ℕ
  expected : ℚ
  deriving DecidableEq, Repr

def interpRows : List InterpRow :=
  [⟨3,60,286/2835⟩,⟨4,28,11/224⟩,⟨5,22,11/56⟩,⟨6,20,1730/22869⟩,
   ⟨7,20,775/20449⟩,⟨8,20,1645/122694⟩,⟨9,22,11515/1983696⟩,
   ⟨10,22,374409/193947611⟩]

def interpStart (r : InterpRow) : ℕ := max 10 (2*r.q)
def interpLengths (r : InterpRow) : List ℕ :=
  (List.range (r.cutoff-interpStart r)).map (fun j => interpStart r+j)

theorem interpLengths_mem (r : InterpRow) (L : ℕ) :
    L ∈ interpLengths r ↔ interpStart r ≤ L ∧ L < r.cutoff := by
  unfold interpLengths
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := List.mem_map.mp h
    have hj' := List.mem_range.mp hj
    omega
  · intro h
    refine List.mem_map.mpr ⟨L-interpStart r,List.mem_range.mpr (by omega),?_⟩
    omega

def interpRowCheck (r : InterpRow) : Bool :=
  decide (interpolationBound r.q (interpStart r) = r.expected ∧ r.expected < 1/4) &&
  (interpLengths r).all (fun L => decide (interpolationBound r.q L ≤ r.expected))

/- 104 exact rational inequalities, including attainment of every displayed maximum. -/
private theorem interpRows_checked_head_0 : decide (interpolationBound 3 10 = (286/2835:ℚ) ∧ (286/2835:ℚ) < 1/4) = true := by decide +kernel

private theorem interpRows_checked_atom_0_10 : decide (interpolationBound 3 10 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_11 : decide (interpolationBound 3 11 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_12 : decide (interpolationBound 3 12 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_13 : decide (interpolationBound 3 13 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_14 : decide (interpolationBound 3 14 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_15 : decide (interpolationBound 3 15 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_16 : decide (interpolationBound 3 16 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_17 : decide (interpolationBound 3 17 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_18 : decide (interpolationBound 3 18 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_19 : decide (interpolationBound 3 19 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_20 : decide (interpolationBound 3 20 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_21 : decide (interpolationBound 3 21 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_22 : decide (interpolationBound 3 22 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_23 : decide (interpolationBound 3 23 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_24 : decide (interpolationBound 3 24 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_25 : decide (interpolationBound 3 25 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_26 : decide (interpolationBound 3 26 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_27 : decide (interpolationBound 3 27 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_28 : decide (interpolationBound 3 28 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_29 : decide (interpolationBound 3 29 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_30 : decide (interpolationBound 3 30 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_31 : decide (interpolationBound 3 31 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_32 : decide (interpolationBound 3 32 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_33 : decide (interpolationBound 3 33 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_34 : decide (interpolationBound 3 34 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_35 : decide (interpolationBound 3 35 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_36 : decide (interpolationBound 3 36 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_37 : decide (interpolationBound 3 37 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_38 : decide (interpolationBound 3 38 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_39 : decide (interpolationBound 3 39 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_40 : decide (interpolationBound 3 40 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_41 : decide (interpolationBound 3 41 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_42 : decide (interpolationBound 3 42 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_43 : decide (interpolationBound 3 43 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_44 : decide (interpolationBound 3 44 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_45 : decide (interpolationBound 3 45 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_46 : decide (interpolationBound 3 46 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_47 : decide (interpolationBound 3 47 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_48 : decide (interpolationBound 3 48 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_49 : decide (interpolationBound 3 49 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_50 : decide (interpolationBound 3 50 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_51 : decide (interpolationBound 3 51 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_52 : decide (interpolationBound 3 52 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_53 : decide (interpolationBound 3 53 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_54 : decide (interpolationBound 3 54 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_55 : decide (interpolationBound 3 55 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_56 : decide (interpolationBound 3 56 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_57 : decide (interpolationBound 3 57 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_58 : decide (interpolationBound 3 58 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_0_59 : decide (interpolationBound 3 59 ≤ (286/2835:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_row_0 : interpRowCheck (⟨3,60,286/2835⟩) = true := by
  change (decide (interpolationBound 3 10 = (286/2835:ℚ) ∧ (286/2835:ℚ) < 1/4) && (decide (interpolationBound 3 10 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 11 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 12 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 13 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 14 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 15 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 16 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 17 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 18 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 19 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 20 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 21 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 22 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 23 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 24 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 25 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 26 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 27 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 28 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 29 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 30 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 31 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 32 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 33 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 34 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 35 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 36 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 37 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 38 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 39 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 40 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 41 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 42 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 43 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 44 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 45 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 46 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 47 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 48 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 49 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 50 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 51 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 52 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 53 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 54 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 55 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 56 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 57 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 58 ≤ (286/2835:ℚ)) && (decide (interpolationBound 3 59 ≤ (286/2835:ℚ)) && true))))))))))))))))))))))))))))))))))))))))))))))))))) = true
  simp only [interpRows_checked_head_0, interpRows_checked_atom_0_10, interpRows_checked_atom_0_11, interpRows_checked_atom_0_12, interpRows_checked_atom_0_13, interpRows_checked_atom_0_14, interpRows_checked_atom_0_15, interpRows_checked_atom_0_16, interpRows_checked_atom_0_17, interpRows_checked_atom_0_18, interpRows_checked_atom_0_19, interpRows_checked_atom_0_20, interpRows_checked_atom_0_21, interpRows_checked_atom_0_22, interpRows_checked_atom_0_23, interpRows_checked_atom_0_24, interpRows_checked_atom_0_25, interpRows_checked_atom_0_26, interpRows_checked_atom_0_27, interpRows_checked_atom_0_28, interpRows_checked_atom_0_29, interpRows_checked_atom_0_30, interpRows_checked_atom_0_31, interpRows_checked_atom_0_32, interpRows_checked_atom_0_33, interpRows_checked_atom_0_34, interpRows_checked_atom_0_35, interpRows_checked_atom_0_36, interpRows_checked_atom_0_37, interpRows_checked_atom_0_38, interpRows_checked_atom_0_39, interpRows_checked_atom_0_40, interpRows_checked_atom_0_41, interpRows_checked_atom_0_42, interpRows_checked_atom_0_43, interpRows_checked_atom_0_44, interpRows_checked_atom_0_45, interpRows_checked_atom_0_46, interpRows_checked_atom_0_47, interpRows_checked_atom_0_48, interpRows_checked_atom_0_49, interpRows_checked_atom_0_50, interpRows_checked_atom_0_51, interpRows_checked_atom_0_52, interpRows_checked_atom_0_53, interpRows_checked_atom_0_54, interpRows_checked_atom_0_55, interpRows_checked_atom_0_56, interpRows_checked_atom_0_57, interpRows_checked_atom_0_58, interpRows_checked_atom_0_59, Bool.true_and]

private theorem interpRows_checked_head_1 : decide (interpolationBound 4 10 = (11/224:ℚ) ∧ (11/224:ℚ) < 1/4) = true := by decide +kernel

private theorem interpRows_checked_atom_1_10 : decide (interpolationBound 4 10 ≤ (11/224:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_1_11 : decide (interpolationBound 4 11 ≤ (11/224:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_1_12 : decide (interpolationBound 4 12 ≤ (11/224:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_1_13 : decide (interpolationBound 4 13 ≤ (11/224:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_1_14 : decide (interpolationBound 4 14 ≤ (11/224:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_1_15 : decide (interpolationBound 4 15 ≤ (11/224:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_1_16 : decide (interpolationBound 4 16 ≤ (11/224:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_1_17 : decide (interpolationBound 4 17 ≤ (11/224:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_1_18 : decide (interpolationBound 4 18 ≤ (11/224:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_1_19 : decide (interpolationBound 4 19 ≤ (11/224:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_1_20 : decide (interpolationBound 4 20 ≤ (11/224:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_1_21 : decide (interpolationBound 4 21 ≤ (11/224:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_1_22 : decide (interpolationBound 4 22 ≤ (11/224:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_1_23 : decide (interpolationBound 4 23 ≤ (11/224:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_1_24 : decide (interpolationBound 4 24 ≤ (11/224:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_1_25 : decide (interpolationBound 4 25 ≤ (11/224:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_1_26 : decide (interpolationBound 4 26 ≤ (11/224:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_1_27 : decide (interpolationBound 4 27 ≤ (11/224:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_row_1 : interpRowCheck (⟨4,28,11/224⟩) = true := by
  change (decide (interpolationBound 4 10 = (11/224:ℚ) ∧ (11/224:ℚ) < 1/4) && (decide (interpolationBound 4 10 ≤ (11/224:ℚ)) && (decide (interpolationBound 4 11 ≤ (11/224:ℚ)) && (decide (interpolationBound 4 12 ≤ (11/224:ℚ)) && (decide (interpolationBound 4 13 ≤ (11/224:ℚ)) && (decide (interpolationBound 4 14 ≤ (11/224:ℚ)) && (decide (interpolationBound 4 15 ≤ (11/224:ℚ)) && (decide (interpolationBound 4 16 ≤ (11/224:ℚ)) && (decide (interpolationBound 4 17 ≤ (11/224:ℚ)) && (decide (interpolationBound 4 18 ≤ (11/224:ℚ)) && (decide (interpolationBound 4 19 ≤ (11/224:ℚ)) && (decide (interpolationBound 4 20 ≤ (11/224:ℚ)) && (decide (interpolationBound 4 21 ≤ (11/224:ℚ)) && (decide (interpolationBound 4 22 ≤ (11/224:ℚ)) && (decide (interpolationBound 4 23 ≤ (11/224:ℚ)) && (decide (interpolationBound 4 24 ≤ (11/224:ℚ)) && (decide (interpolationBound 4 25 ≤ (11/224:ℚ)) && (decide (interpolationBound 4 26 ≤ (11/224:ℚ)) && (decide (interpolationBound 4 27 ≤ (11/224:ℚ)) && true))))))))))))))))))) = true
  simp only [interpRows_checked_head_1, interpRows_checked_atom_1_10, interpRows_checked_atom_1_11, interpRows_checked_atom_1_12, interpRows_checked_atom_1_13, interpRows_checked_atom_1_14, interpRows_checked_atom_1_15, interpRows_checked_atom_1_16, interpRows_checked_atom_1_17, interpRows_checked_atom_1_18, interpRows_checked_atom_1_19, interpRows_checked_atom_1_20, interpRows_checked_atom_1_21, interpRows_checked_atom_1_22, interpRows_checked_atom_1_23, interpRows_checked_atom_1_24, interpRows_checked_atom_1_25, interpRows_checked_atom_1_26, interpRows_checked_atom_1_27, Bool.true_and]

private theorem interpRows_checked_head_2 : decide (interpolationBound 5 10 = (11/56:ℚ) ∧ (11/56:ℚ) < 1/4) = true := by decide +kernel

private theorem interpRows_checked_atom_2_10 : decide (interpolationBound 5 10 ≤ (11/56:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_2_11 : decide (interpolationBound 5 11 ≤ (11/56:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_2_12 : decide (interpolationBound 5 12 ≤ (11/56:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_2_13 : decide (interpolationBound 5 13 ≤ (11/56:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_2_14 : decide (interpolationBound 5 14 ≤ (11/56:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_2_15 : decide (interpolationBound 5 15 ≤ (11/56:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_2_16 : decide (interpolationBound 5 16 ≤ (11/56:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_2_17 : decide (interpolationBound 5 17 ≤ (11/56:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_2_18 : decide (interpolationBound 5 18 ≤ (11/56:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_2_19 : decide (interpolationBound 5 19 ≤ (11/56:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_2_20 : decide (interpolationBound 5 20 ≤ (11/56:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_2_21 : decide (interpolationBound 5 21 ≤ (11/56:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_row_2 : interpRowCheck (⟨5,22,11/56⟩) = true := by
  change (decide (interpolationBound 5 10 = (11/56:ℚ) ∧ (11/56:ℚ) < 1/4) && (decide (interpolationBound 5 10 ≤ (11/56:ℚ)) && (decide (interpolationBound 5 11 ≤ (11/56:ℚ)) && (decide (interpolationBound 5 12 ≤ (11/56:ℚ)) && (decide (interpolationBound 5 13 ≤ (11/56:ℚ)) && (decide (interpolationBound 5 14 ≤ (11/56:ℚ)) && (decide (interpolationBound 5 15 ≤ (11/56:ℚ)) && (decide (interpolationBound 5 16 ≤ (11/56:ℚ)) && (decide (interpolationBound 5 17 ≤ (11/56:ℚ)) && (decide (interpolationBound 5 18 ≤ (11/56:ℚ)) && (decide (interpolationBound 5 19 ≤ (11/56:ℚ)) && (decide (interpolationBound 5 20 ≤ (11/56:ℚ)) && (decide (interpolationBound 5 21 ≤ (11/56:ℚ)) && true))))))))))))) = true
  simp only [interpRows_checked_head_2, interpRows_checked_atom_2_10, interpRows_checked_atom_2_11, interpRows_checked_atom_2_12, interpRows_checked_atom_2_13, interpRows_checked_atom_2_14, interpRows_checked_atom_2_15, interpRows_checked_atom_2_16, interpRows_checked_atom_2_17, interpRows_checked_atom_2_18, interpRows_checked_atom_2_19, interpRows_checked_atom_2_20, interpRows_checked_atom_2_21, Bool.true_and]

private theorem interpRows_checked_head_3 : decide (interpolationBound 6 12 = (1730/22869:ℚ) ∧ (1730/22869:ℚ) < 1/4) = true := by decide +kernel

private theorem interpRows_checked_atom_3_12 : decide (interpolationBound 6 12 ≤ (1730/22869:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_3_13 : decide (interpolationBound 6 13 ≤ (1730/22869:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_3_14 : decide (interpolationBound 6 14 ≤ (1730/22869:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_3_15 : decide (interpolationBound 6 15 ≤ (1730/22869:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_3_16 : decide (interpolationBound 6 16 ≤ (1730/22869:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_3_17 : decide (interpolationBound 6 17 ≤ (1730/22869:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_3_18 : decide (interpolationBound 6 18 ≤ (1730/22869:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_3_19 : decide (interpolationBound 6 19 ≤ (1730/22869:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_row_3 : interpRowCheck (⟨6,20,1730/22869⟩) = true := by
  change (decide (interpolationBound 6 12 = (1730/22869:ℚ) ∧ (1730/22869:ℚ) < 1/4) && (decide (interpolationBound 6 12 ≤ (1730/22869:ℚ)) && (decide (interpolationBound 6 13 ≤ (1730/22869:ℚ)) && (decide (interpolationBound 6 14 ≤ (1730/22869:ℚ)) && (decide (interpolationBound 6 15 ≤ (1730/22869:ℚ)) && (decide (interpolationBound 6 16 ≤ (1730/22869:ℚ)) && (decide (interpolationBound 6 17 ≤ (1730/22869:ℚ)) && (decide (interpolationBound 6 18 ≤ (1730/22869:ℚ)) && (decide (interpolationBound 6 19 ≤ (1730/22869:ℚ)) && true))))))))) = true
  simp only [interpRows_checked_head_3, interpRows_checked_atom_3_12, interpRows_checked_atom_3_13, interpRows_checked_atom_3_14, interpRows_checked_atom_3_15, interpRows_checked_atom_3_16, interpRows_checked_atom_3_17, interpRows_checked_atom_3_18, interpRows_checked_atom_3_19, Bool.true_and]

private theorem interpRows_checked_head_4 : decide (interpolationBound 7 14 = (775/20449:ℚ) ∧ (775/20449:ℚ) < 1/4) = true := by decide +kernel

private theorem interpRows_checked_atom_4_14 : decide (interpolationBound 7 14 ≤ (775/20449:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_4_15 : decide (interpolationBound 7 15 ≤ (775/20449:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_4_16 : decide (interpolationBound 7 16 ≤ (775/20449:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_4_17 : decide (interpolationBound 7 17 ≤ (775/20449:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_4_18 : decide (interpolationBound 7 18 ≤ (775/20449:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_4_19 : decide (interpolationBound 7 19 ≤ (775/20449:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_row_4 : interpRowCheck (⟨7,20,775/20449⟩) = true := by
  change (decide (interpolationBound 7 14 = (775/20449:ℚ) ∧ (775/20449:ℚ) < 1/4) && (decide (interpolationBound 7 14 ≤ (775/20449:ℚ)) && (decide (interpolationBound 7 15 ≤ (775/20449:ℚ)) && (decide (interpolationBound 7 16 ≤ (775/20449:ℚ)) && (decide (interpolationBound 7 17 ≤ (775/20449:ℚ)) && (decide (interpolationBound 7 18 ≤ (775/20449:ℚ)) && (decide (interpolationBound 7 19 ≤ (775/20449:ℚ)) && true))))))) = true
  simp only [interpRows_checked_head_4, interpRows_checked_atom_4_14, interpRows_checked_atom_4_15, interpRows_checked_atom_4_16, interpRows_checked_atom_4_17, interpRows_checked_atom_4_18, interpRows_checked_atom_4_19, Bool.true_and]

private theorem interpRows_checked_head_5 : decide (interpolationBound 8 16 = (1645/122694:ℚ) ∧ (1645/122694:ℚ) < 1/4) = true := by decide +kernel

private theorem interpRows_checked_atom_5_16 : decide (interpolationBound 8 16 ≤ (1645/122694:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_5_17 : decide (interpolationBound 8 17 ≤ (1645/122694:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_5_18 : decide (interpolationBound 8 18 ≤ (1645/122694:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_5_19 : decide (interpolationBound 8 19 ≤ (1645/122694:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_row_5 : interpRowCheck (⟨8,20,1645/122694⟩) = true := by
  change (decide (interpolationBound 8 16 = (1645/122694:ℚ) ∧ (1645/122694:ℚ) < 1/4) && (decide (interpolationBound 8 16 ≤ (1645/122694:ℚ)) && (decide (interpolationBound 8 17 ≤ (1645/122694:ℚ)) && (decide (interpolationBound 8 18 ≤ (1645/122694:ℚ)) && (decide (interpolationBound 8 19 ≤ (1645/122694:ℚ)) && true))))) = true
  simp only [interpRows_checked_head_5, interpRows_checked_atom_5_16, interpRows_checked_atom_5_17, interpRows_checked_atom_5_18, interpRows_checked_atom_5_19, Bool.true_and]

private theorem interpRows_checked_head_6 : decide (interpolationBound 9 18 = (11515/1983696:ℚ) ∧ (11515/1983696:ℚ) < 1/4) = true := by decide +kernel

private theorem interpRows_checked_atom_6_18 : decide (interpolationBound 9 18 ≤ (11515/1983696:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_6_19 : decide (interpolationBound 9 19 ≤ (11515/1983696:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_6_20 : decide (interpolationBound 9 20 ≤ (11515/1983696:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_6_21 : decide (interpolationBound 9 21 ≤ (11515/1983696:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_row_6 : interpRowCheck (⟨9,22,11515/1983696⟩) = true := by
  change (decide (interpolationBound 9 18 = (11515/1983696:ℚ) ∧ (11515/1983696:ℚ) < 1/4) && (decide (interpolationBound 9 18 ≤ (11515/1983696:ℚ)) && (decide (interpolationBound 9 19 ≤ (11515/1983696:ℚ)) && (decide (interpolationBound 9 20 ≤ (11515/1983696:ℚ)) && (decide (interpolationBound 9 21 ≤ (11515/1983696:ℚ)) && true))))) = true
  simp only [interpRows_checked_head_6, interpRows_checked_atom_6_18, interpRows_checked_atom_6_19, interpRows_checked_atom_6_20, interpRows_checked_atom_6_21, Bool.true_and]

private theorem interpRows_checked_head_7 : decide (interpolationBound 10 20 = (374409/193947611:ℚ) ∧ (374409/193947611:ℚ) < 1/4) = true := by decide +kernel

private theorem interpRows_checked_atom_7_20 : decide (interpolationBound 10 20 ≤ (374409/193947611:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_atom_7_21 : decide (interpolationBound 10 21 ≤ (374409/193947611:ℚ)) = true := by decide +kernel

private theorem interpRows_checked_row_7 : interpRowCheck (⟨10,22,374409/193947611⟩) = true := by
  change (decide (interpolationBound 10 20 = (374409/193947611:ℚ) ∧ (374409/193947611:ℚ) < 1/4) && (decide (interpolationBound 10 20 ≤ (374409/193947611:ℚ)) && (decide (interpolationBound 10 21 ≤ (374409/193947611:ℚ)) && true))) = true
  simp only [interpRows_checked_head_7, interpRows_checked_atom_7_20, interpRows_checked_atom_7_21, Bool.true_and]

theorem interpRows_checked : interpRows.all interpRowCheck = true := by
  change (interpRowCheck (⟨3,60,286/2835⟩) && (interpRowCheck (⟨4,28,11/224⟩) && (interpRowCheck (⟨5,22,11/56⟩) && (interpRowCheck (⟨6,20,1730/22869⟩) && (interpRowCheck (⟨7,20,775/20449⟩) && (interpRowCheck (⟨8,20,1645/122694⟩) && (interpRowCheck (⟨9,22,11515/1983696⟩) && (interpRowCheck (⟨10,22,374409/193947611⟩) && true)))))))) = true
  simp only [interpRows_checked_row_0, interpRows_checked_row_1, interpRows_checked_row_2, interpRows_checked_row_3, interpRows_checked_row_4, interpRows_checked_row_5, interpRows_checked_row_6, interpRows_checked_row_7, Bool.true_and]

theorem interpolation_count :
    (interpRows.map (fun r => (interpLengths r).length)).sum = 104 := by decide +kernel

theorem interpRow_facts (r : InterpRow) (hr : r ∈ interpRows) :
    interpolationBound r.q (interpStart r) = r.expected ∧
    r.expected < 1/4 ∧
    ∀ L ∈ interpLengths r, interpolationBound r.q L ≤ r.expected := by
  have hc := List.all_eq_true.mp interpRows_checked r hr
  have h := Bool.and_eq_true_iff.mp hc
  have hv := of_decide_eq_true h.1
  exact ⟨hv.1,hv.2,fun L hL => of_decide_eq_true (List.all_eq_true.mp h.2 L hL)⟩

/-- The arithmetic consequence when the Lagrange argument has supplied 1/4 ≤ E. -/
theorem interpolation_contradiction (r : InterpRow) (hr : r ∈ interpRows)
    (L : ℕ) (hL : interpStart r ≤ L) (hcut : L < r.cutoff)
    (hGeom : (1:ℚ)/4 ≤ interpolationBound r.q L) : False := by
  have hf := interpRow_facts r hr
  have hm := hf.2.2 L ((interpLengths_mem r L).mpr ⟨hL,hcut⟩)
  exact (not_le_of_gt (lt_of_le_of_lt hm hf.2.1)) hGeom

def cutoffSlope (q : ℕ) : ℚ := (((q:ℚ)-2)/(q:ℚ))^2
def cutoffExponent (q L : ℕ) : ℚ := ((L:ℚ)-1/2)*cutoffSlope q
def cutoffRHS (q L : ℕ) : ℚ := 4*(L:ℚ)*(lateZ q:ℚ)/(q:ℚ)

/-- The exact first thirty terms of the exponential power series. -/
def expLower (x : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 30, x^j/(j.factorial:ℚ)

def cutoffRows : List (ℕ × ℕ) :=
  (interpRows.map (fun r => (r.q,r.cutoff))) ++ [(11,22)]

def cutoffCheck (p : ℕ × ℕ) : Bool :=
  decide (0 < p.1 ∧ 0 < p.2 ∧
    (1:ℚ)/(p.2:ℚ) < cutoffSlope p.1 ∧
    0 ≤ cutoffExponent p.1 p.2 ∧
    cutoffRHS p.1 p.2 < expLower (cutoffExponent p.1 p.2))

private theorem cutoffRows_checked_atom_0 : cutoffCheck ((3,60)) = true := by decide +kernel

private theorem cutoffRows_checked_atom_1 : cutoffCheck ((4,28)) = true := by decide +kernel

private theorem cutoffRows_checked_atom_2 : cutoffCheck ((5,22)) = true := by decide +kernel

private theorem cutoffRows_checked_atom_3 : cutoffCheck ((6,20)) = true := by decide +kernel

private theorem cutoffRows_checked_atom_4 : cutoffCheck ((7,20)) = true := by decide +kernel

private theorem cutoffRows_checked_atom_5 : cutoffCheck ((8,20)) = true := by decide +kernel

private theorem cutoffRows_checked_atom_6 : cutoffCheck ((9,22)) = true := by decide +kernel

private theorem cutoffRows_checked_atom_7 : cutoffCheck ((10,22)) = true := by decide +kernel

private theorem cutoffRows_checked_atom_8 : cutoffCheck ((11,22)) = true := by decide +kernel

theorem cutoffRows_checked : cutoffRows.all cutoffCheck = true := by
  change (cutoffCheck ((3,60)) && (cutoffCheck ((4,28)) && (cutoffCheck ((5,22)) && (cutoffCheck ((6,20)) && (cutoffCheck ((7,20)) && (cutoffCheck ((8,20)) && (cutoffCheck ((9,22)) && (cutoffCheck ((10,22)) && (cutoffCheck ((11,22)) && true))))))))) = true
  simp only [cutoffRows_checked_atom_0, cutoffRows_checked_atom_1, cutoffRows_checked_atom_2, cutoffRows_checked_atom_3, cutoffRows_checked_atom_4, cutoffRows_checked_atom_5, cutoffRows_checked_atom_6, cutoffRows_checked_atom_7, cutoffRows_checked_atom_8, Bool.true_and]

theorem cutoff_count : cutoffRows.length = 9 := by decide +kernel

theorem cutoff_facts (q L : ℕ) (hp : (q,L) ∈ cutoffRows) :
    0 < q ∧ 0 < L ∧ (1:ℚ)/(L:ℚ) < cutoffSlope q ∧
    0 ≤ cutoffExponent q L ∧ cutoffRHS q L < expLower (cutoffExponent q L) := by
  exact of_decide_eq_true (List.all_eq_true.mp cutoffRows_checked (q,L) hp)

/-- Integer row data from the lower-endpoint source table. -/
structure ShortRow where
  q : ℕ
  L : ℕ
  scale : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  f : ℤ
  g : ℤ
  surplus : ℤ
  deriving DecidableEq, Repr

def shortRows : List ShortRow :=
  [⟨4,6,200,11,-1,0,-130,6,0,80⟩,
   ⟨5,6,500,11,-1,0,-130,6,0,121⟩,
   ⟨3,7,2900,-25,35,-1,310,0,0,534⟩,
   ⟨4,7,380,-2,-1,0,-120,3,0,260⟩,
   ⟨5,7,1400,30,-2,0,-110,3,0,396⟩,
   ⟨6,7,3600,30,-2,0,-110,3,0,886⟩,
   ⟨3,8,9000,260,24,-1,-18500,475,0,5560⟩,
   ⟨4,8,430,10,-1,0,-730,15,0,102⟩,
   ⟨5,8,700,17,-1,0,950,-70,1,596⟩,
   ⟨6,8,2200,17,-1,0,950,-70,1,1758⟩,
   ⟨7,8,7000,17,-1,0,950,-70,1,5294⟩,
   ⟨3,9,7200,-63,60,-1,583,0,0,242⟩,
   ⟨4,9,600,3,-1,0,-230,3,0,178⟩,
   ⟨5,9,3500,100,-6,0,2200,-102,1,3994⟩,
   ⟨6,9,11000,100,-6,0,2200,-102,1,13502⟩,
   ⟨7,9,39000,100,-6,0,2200,-102,1,42704⟩,
   ⟨8,9,125000,100,-6,0,2200,-102,1,142320⟩]

def shortX (r : ShortRow) (j : ℕ) : ℤ := (r.L:ℤ)-2*(j:ℤ)
def shortA (r : ShortRow) (j : ℕ) : ℚ :=
  (r.a + r.b*(shortX r j)^2 + r.c*(shortX r j)^4 : ℤ)
def shortP (r : ShortRow) (j : ℕ) : ℚ :=
  ((shortX r j)^(r.L%2)*(r.d+r.f*(shortX r j)^2+r.g*(shortX r j)^4) : ℤ)
def shortU (r : ShortRow) (j : ℕ) (z : ℚ) : ℚ :=
  (r.scale:ℚ)-shortA r j*(z-lateMean r.q)
def shortV (r : ShortRow) (j : ℕ) (z : ℚ) : ℚ :=
  (-1:ℚ)^j*shortP r j*z/(binom r.L j:ℚ)

/-- Exact maximum candidates: t=0, t=1, and the interior vertex
only for a concave quadratic with 0<u<2v. -/
def quadraticBound (u v : ℚ) : ℚ :=
  max (max 0 (u-v)) (if 0<u ∧ u<2*v then u*u/(4*v) else 0)

def shortBound (r : ShortRow) (j : ℕ) : ℤ :=
  ⌈max (quadraticBound (shortU r j 1) (shortV r j 1))
       (quadraticBound (shortU r j (centralWeight r.q))
         (shortV r j (centralWeight r.q)))⌉

def shortSum (r : ShortRow) : ℤ :=
  ∑ j ∈ Finset.range (r.L+1), shortBound r j

def shortDegreeA (r : ShortRow) : ℕ := if r.c ≠ 0 then 4 else 2
def shortDegreeP (r : ShortRow) : ℕ :=
  r.L%2+(if r.g ≠ 0 then 4 else if r.f ≠ 0 then 2 else 0)

def shortRowCheck (r : ShortRow) : Bool :=
  decide (3≤r.q ∧ r.q<r.L ∧ shortDegreeA r*r.q<2*r.L ∧
    shortDegreeP r+2*r.L/r.q<r.L ∧
    r.scale*(r.L:ℤ)-shortSum r=r.surplus ∧ 0<r.surplus) &&
  (List.range (r.L+1)).all (fun j => decide (shortBound r j=shortBound r (r.L-j)))

private theorem shortRows_checked_atom_0 : shortRowCheck (⟨4,6,200,11,-1,0,-130,6,0,80⟩) = true := by decide +kernel

private theorem shortRows_checked_atom_1 : shortRowCheck (⟨5,6,500,11,-1,0,-130,6,0,121⟩) = true := by decide +kernel

private theorem shortRows_checked_atom_2 : shortRowCheck (⟨3,7,2900,-25,35,-1,310,0,0,534⟩) = true := by decide +kernel

private theorem shortRows_checked_atom_3 : shortRowCheck (⟨4,7,380,-2,-1,0,-120,3,0,260⟩) = true := by decide +kernel

private theorem shortRows_checked_atom_4 : shortRowCheck (⟨5,7,1400,30,-2,0,-110,3,0,396⟩) = true := by decide +kernel

private theorem shortRows_checked_atom_5 : shortRowCheck (⟨6,7,3600,30,-2,0,-110,3,0,886⟩) = true := by decide +kernel

private theorem shortRows_checked_atom_6 : shortRowCheck (⟨3,8,9000,260,24,-1,-18500,475,0,5560⟩) = true := by decide +kernel

private theorem shortRows_checked_atom_7 : shortRowCheck (⟨4,8,430,10,-1,0,-730,15,0,102⟩) = true := by decide +kernel

private theorem shortRows_checked_atom_8 : shortRowCheck (⟨5,8,700,17,-1,0,950,-70,1,596⟩) = true := by decide +kernel

private theorem shortRows_checked_atom_9 : shortRowCheck (⟨6,8,2200,17,-1,0,950,-70,1,1758⟩) = true := by decide +kernel

private theorem shortRows_checked_atom_10 : shortRowCheck (⟨7,8,7000,17,-1,0,950,-70,1,5294⟩) = true := by decide +kernel

private theorem shortRows_checked_atom_11 : shortRowCheck (⟨3,9,7200,-63,60,-1,583,0,0,242⟩) = true := by decide +kernel

private theorem shortRows_checked_atom_12 : shortRowCheck (⟨4,9,600,3,-1,0,-230,3,0,178⟩) = true := by decide +kernel

private theorem shortRows_checked_atom_13 : shortRowCheck (⟨5,9,3500,100,-6,0,2200,-102,1,3994⟩) = true := by decide +kernel

private theorem shortRows_checked_atom_14 : shortRowCheck (⟨6,9,11000,100,-6,0,2200,-102,1,13502⟩) = true := by decide +kernel

private theorem shortRows_checked_atom_15 : shortRowCheck (⟨7,9,39000,100,-6,0,2200,-102,1,42704⟩) = true := by decide +kernel

private theorem shortRows_checked_atom_16 : shortRowCheck (⟨8,9,125000,100,-6,0,2200,-102,1,142320⟩) = true := by decide +kernel

theorem shortRows_checked : shortRows.all shortRowCheck = true := by
  change (shortRowCheck (⟨4,6,200,11,-1,0,-130,6,0,80⟩) && (shortRowCheck (⟨5,6,500,11,-1,0,-130,6,0,121⟩) && (shortRowCheck (⟨3,7,2900,-25,35,-1,310,0,0,534⟩) && (shortRowCheck (⟨4,7,380,-2,-1,0,-120,3,0,260⟩) && (shortRowCheck (⟨5,7,1400,30,-2,0,-110,3,0,396⟩) && (shortRowCheck (⟨6,7,3600,30,-2,0,-110,3,0,886⟩) && (shortRowCheck (⟨3,8,9000,260,24,-1,-18500,475,0,5560⟩) && (shortRowCheck (⟨4,8,430,10,-1,0,-730,15,0,102⟩) && (shortRowCheck (⟨5,8,700,17,-1,0,950,-70,1,596⟩) && (shortRowCheck (⟨6,8,2200,17,-1,0,950,-70,1,1758⟩) && (shortRowCheck (⟨7,8,7000,17,-1,0,950,-70,1,5294⟩) && (shortRowCheck (⟨3,9,7200,-63,60,-1,583,0,0,242⟩) && (shortRowCheck (⟨4,9,600,3,-1,0,-230,3,0,178⟩) && (shortRowCheck (⟨5,9,3500,100,-6,0,2200,-102,1,3994⟩) && (shortRowCheck (⟨6,9,11000,100,-6,0,2200,-102,1,13502⟩) && (shortRowCheck (⟨7,9,39000,100,-6,0,2200,-102,1,42704⟩) && (shortRowCheck (⟨8,9,125000,100,-6,0,2200,-102,1,142320⟩) && true))))))))))))))))) = true
  simp only [shortRows_checked_atom_0, shortRows_checked_atom_1, shortRows_checked_atom_2, shortRows_checked_atom_3, shortRows_checked_atom_4, shortRows_checked_atom_5, shortRows_checked_atom_6, shortRows_checked_atom_7, shortRows_checked_atom_8, shortRows_checked_atom_9, shortRows_checked_atom_10, shortRows_checked_atom_11, shortRows_checked_atom_12, shortRows_checked_atom_13, shortRows_checked_atom_14, shortRows_checked_atom_15, shortRows_checked_atom_16, Bool.true_and]

theorem short_count : shortRows.length = 17 := by decide +kernel

theorem shortRow_facts (r : ShortRow) (hr : r ∈ shortRows) :
    3≤r.q ∧ r.q<r.L ∧ shortDegreeA r*r.q<2*r.L ∧
    shortDegreeP r+2*r.L/r.q<r.L ∧
    r.scale*(r.L:ℤ)-shortSum r=r.surplus ∧ 0<r.surplus := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp shortRows_checked r hr)).1

theorem shortRow_symmetric (r : ShortRow) (hr : r ∈ shortRows) (j : ℕ) (hj : j≤r.L) :
    shortBound r j = shortBound r (r.L-j) := by
  exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp shortRows_checked r hr)).2 j (List.mem_range.mpr (by omega)))

def shortTargetPairs : List (ℕ × ℕ) :=
  ((List.range 4).flatMap (fun d =>
    (List.range (d+3)).map (fun e => (d+6,e+3)))).filter
      (fun p => decide (p ≠ (6,3)))

theorem shortPairs_cover : shortRows.map (fun r => (r.L,r.q)) = shortTargetPairs :=
  by decide +kernel

theorem shortRow_exists (L q : ℕ) (hL : 6≤L) (hL' : L≤9) (hq : 3≤q)
    (hql : q<L) (hne : (L,q) ≠ (6,3)) :
    ∃ r ∈ shortRows, r.L=L ∧ r.q=q := by
  have h : (L,q) ∈ shortTargetPairs := by
    unfold shortTargetPairs
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true hne⟩
    apply List.mem_flatMap.mpr
    refine ⟨L-6,List.mem_range.mpr (by omega),?_⟩
    apply List.mem_map.mpr
    refine ⟨q-3,List.mem_range.mpr (by omega),?_⟩
    apply Prod.ext <;> omega
  rw [← shortPairs_cover] at h
  obtain ⟨r,hr,he⟩ := List.mem_map.mp h
  exact ⟨r,hr,congrArg Prod.fst he,congrArg Prod.snd he⟩

end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.binom_eq_choose
#print axioms Conjectures.Erdos.P931.LowerEndpoint.lateWeight_bounds
#print axioms Conjectures.Erdos.P931.LowerEndpoint.interpRows_checked
#print axioms Conjectures.Erdos.P931.LowerEndpoint.interpolation_count
#print axioms Conjectures.Erdos.P931.LowerEndpoint.interpRow_facts
#print axioms Conjectures.Erdos.P931.LowerEndpoint.interpolation_contradiction
#print axioms Conjectures.Erdos.P931.LowerEndpoint.cutoffRows_checked
#print axioms Conjectures.Erdos.P931.LowerEndpoint.cutoff_facts
#print axioms Conjectures.Erdos.P931.LowerEndpoint.shortRows_checked
#print axioms Conjectures.Erdos.P931.LowerEndpoint.shortRow_facts
#print axioms Conjectures.Erdos.P931.LowerEndpoint.shortRow_symmetric
#print axioms Conjectures.Erdos.P931.LowerEndpoint.shortRow_exists
