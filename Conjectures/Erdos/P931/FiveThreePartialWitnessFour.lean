module
public import Conjectures.Erdos.P931.FiveThreePartialWitness
public import Conjectures.Erdos.P931.FiveThreeCase10

@[expose] public section

namespace Conjectures.Erdos.P931

theorem fiveThree_witness_of_remaining_four {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (hw : ∀ c ∈ fiveThreeCases, c ≠ case1 → c ≠ case11 → c ≠ case12 → c ≠ case10 → FiveThreeWitness K c) :
    ∀ c ∈ fiveThreeCases, FiveThreeWitness K c := by
  apply fiveThree_witness_of_remaining
  intro c hc h1 h11 h12
  by_cases h10 : c = case10
  · subst c
    exact fiveThreeWitness_case10
  exact hw c hc h1 h11 h12 h10

end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.fiveThree_witness_of_remaining_four
