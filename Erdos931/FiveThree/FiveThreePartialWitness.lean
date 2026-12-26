module
public import Erdos931.FiveThree.Case1.FiveThreeCase1
public import Erdos931.FiveThree.Case11.FiveThreeCase11
public import Erdos931.FiveThree.Case12.FiveThreeCase12

@[expose] public section

namespace Conjectures.Erdos.P931

theorem fiveThree_witness_of_remaining {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (hw : ∀ c ∈ fiveThreeCases, c ≠ case1 → c ≠ case11 → c ≠ case12 → FiveThreeWitness K c) :
    ∀ c ∈ fiveThreeCases, FiveThreeWitness K c := by
  intro c hc
  by_cases h1 : c = case1
  · subst c
    exact fiveThreeWitness_case1
  by_cases h11 : c = case11
  · subst c
    exact fiveThreeWitness_case11
  by_cases h12 : c = case12
  · subst c
    exact fiveThreeWitness_case12
  exact hw c hc h1 h11 h12

end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.fiveThree_witness_of_remaining
