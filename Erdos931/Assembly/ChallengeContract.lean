module
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

/-! Stable statement-level arithmetic boundary for Erdős 931, not a proof
of its presently uninstantiated geometric and height dependencies.
The pair uses the offsets n₁,n₂ in the public problem rather than the
positive first entries x=n₁+1, y=n₂+1 in the manuscript. -/

@[expose] public section

open scoped BigOperators

namespace P931.ChallengeContract

/-- The two nonoverlapping positive-integer blocks have equal prime support. -/
def truePairs (k l : ℕ) : Set (ℕ × ℕ) :=
  {p | p.1 + k ≤ p.2 ∧
    (∏ i ∈ Finset.Icc 1 k, (p.1 + i)).primeFactors =
    (∏ j ∈ Finset.Icc 1 l, (p.2 + j)).primeFactors}

/-- Exact finite-pair target, with lengths fixed before taking finiteness. -/
def Erdos931Statement : Prop :=
  ∀ k l : ℕ, 3 ≤ l → l ≤ k → (truePairs k l).Finite

/-- Evaluate a genuine bivariate polynomial at the manuscript's positive
first entries. Algebraic curves are not encoded by arbitrary functions. -/
noncomputable def curveValue (Q : MvPolynomial (Fin 2) ℂ) (p : ℕ × ℕ) : ℂ :=
  MvPolynomial.eval (fun i => if i = (0 : Fin 2) then ((p.1 + 1 : ℕ) : ℂ)
    else ((p.2 + 1 : ℕ) : ℂ)) Q

/-- Target of the fixed-curve theorem, independently of the height input. -/
def FixedCurveStatement : Prop :=
  ∀ k l : ℕ, 3 ≤ l → l ≤ k →
    ∀ Q : MvPolynomial (Fin 2) ℂ, Q ≠ 0 →
      {p ∈ truePairs k l | curveValue Q p = 0}.Finite

/-- Exact output required from the arithmetic height step: for each
fixed length pair there is one fixed proper algebraic subset containing
all but finitely many true pairs. This is a target proposition, not an axiom. -/
def ExceptionalCurveStatement : Prop :=
  ∀ k l : ℕ, 3 ≤ l → l ≤ k →
    ∃ Q : MvPolynomial (Fin 2) ℂ, Q ≠ 0 ∧
      {p ∈ truePairs k l | curveValue Q p ≠ 0}.Finite

/-- Definitional statement equivalence to the public Formal Conjectures
statement at cf95275a, 931.lean line 39 (without its proof placeholder). -/
theorem erdos931_statement_iff :
    Erdos931Statement ↔
      ∀ k l : ℕ, 3 ≤ l → l ≤ k →
        { (n₁, n₂) : ℕ × ℕ | n₁ + k ≤ n₂ ∧
          (∏ i ∈ Finset.Icc 1 k, (n₁ + i)).primeFactors =
          (∏ j ∈ Finset.Icc 1 l, (n₂ + j)).primeFactors }.Finite := by
  rfl

/-- Logical joining theorem, not a discharge of either prerequisite. -/
theorem finite_of_fixedCurve_and_exceptionalCurve
    (hf : FixedCurveStatement) (he : ExceptionalCurveStatement) :
    Erdos931Statement := by
  intro k l hl hk
  obtain ⟨Q, hQ, hout⟩ := he k l hl hk
  have hin := hf k l hl hk Q hQ
  refine (hin.union hout).subset ?_
  intro p hp
  by_cases h : curveValue Q p = 0
  · exact Or.inl ⟨hp, h⟩
  · exact Or.inr ⟨hp, h⟩

end P931.ChallengeContract

#print axioms P931.ChallengeContract.erdos931_statement_iff
#print axioms P931.ChallengeContract.finite_of_fixedCurve_and_exceptionalCurve
