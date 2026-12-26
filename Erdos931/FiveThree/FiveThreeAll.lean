module
public import Erdos931.FiveThree.Case1.FiveThreeCase1
public import Erdos931.FiveThree.Case2.FiveThreeCase2
public import Erdos931.FiveThree.Case3.FiveThreeCase3
public import Erdos931.FiveThree.Case4.FiveThreeCase4
public import Erdos931.FiveThree.Case5.FiveThreeCase5
public import Erdos931.FiveThree.Case6.FiveThreeCase6
public import Erdos931.FiveThree.Case7.FiveThreeCase7
public import Erdos931.FiveThree.Case8.FiveThreeCase8
public import Erdos931.FiveThree.Case9.FiveThreeCase9
public import Erdos931.FiveThree.Case10.FiveThreeCase10
public import Erdos931.FiveThree.Case11.FiveThreeCase11
public import Erdos931.FiveThree.Case12.FiveThreeCase12

@[expose] public section

/-!
# Complete 5+3 First-Order Differential Exclusion on `(4/3, 5/2) \ {2}`

Connects all 12 kernel-verified `(5, 3)` finite polynomial witnesses
(`fiveThreeWitness_case1` through `fiveThreeWitness_case12`) with
`FiveThreeWeights.fiveThree_cover` via
`FiveThreeFirstOrder.fiveThree_no_nonint_slope_of_witnesses`.

The integer slope seam `z = 2` is explicitly **not** closed here and remains
an explicit hypothesis `h2 : z ≠ 2` reserved for the separate integer-ratio
argument.
-/

namespace Conjectures.Erdos.P931
open Polynomial

/-- Every slope case in `fiveThreeCases` admits a verified finite witness. -/
theorem fiveThree_all_witnesses {K : Type*} [Field K] [CharZero K] [DecidableEq K] :
    ∀ c ∈ fiveThreeCases, FiveThreeWitness K c := by
  intro c hc
  simp only [fiveThreeCases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fiveThreeWitness_case1
  · exact fiveThreeWitness_case2
  · exact fiveThreeWitness_case3
  · exact fiveThreeWitness_case4
  · exact fiveThreeWitness_case5
  · exact fiveThreeWitness_case6
  · exact fiveThreeWitness_case7
  · exact fiveThreeWitness_case8
  · exact fiveThreeWitness_case9
  · exact fiveThreeWitness_case10
  · exact fiveThreeWitness_case11
  · exact fiveThreeWitness_case12

/-- Unconditional exclusion of every non-integer rational slope `z ∈ (4/3, 5/2) \ {2}`
for `(5, 3)` pairs with `j_* ≤ 2 - b`. The integer slope seam `z = 2` is explicitly
left as the separate hypothesis `h2 : z ≠ 2`. -/
theorem fiveThree_no_nonint_slope {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    (F G : InfinityPoleMap K)
    (hPoles : F.poles = G.poles)
    (hE : (((F.marks (labelsFive K) \ G.marks (labelsThree K)).card +
      (G.marks (labelsThree K) \ F.marks (labelsFive K)).card : ℕ) : ℤ) ≤ 2 - (F.b : ℤ))
    (z : ℚ)
    (hz_fin : ∀ q ∈ F.poles,
      (rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ) = z)
    (hz_inf : ((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ) = z)
    (hl : (4 : ℚ) / 3 < z) (hr : z < 5 / 2) (h2 : z ≠ 2) : False :=
  fiveThree_no_nonint_slope_of_witnesses fiveThree_all_witnesses F G hPoles hE z hz_fin hz_inf hl hr h2

/-- Direct coverage formulation exposing `FiveThreeWeights.fiveThree_cover`:
every `z ∈ (4/3, 5/2) \ {2}` lands in one of the 12 verified cells and yields `False`. -/
theorem fiveThree_no_nonint_slope_via_cover {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    (F G : InfinityPoleMap K)
    (hPoles : F.poles = G.poles)
    (hE : (((F.marks (labelsFive K) \ G.marks (labelsThree K)).card +
      (G.marks (labelsThree K) \ F.marks (labelsFive K)).card : ℕ) : ℤ) ≤ 2 - (F.b : ℤ))
    (z : ℚ)
    (hz_fin : ∀ q ∈ F.poles,
      (rootMultiplicity q G.map.denom : ℚ) / (rootMultiplicity q F.map.denom : ℚ) = z)
    (hz_inf : ((G.M - G.Q : ℕ) : ℚ) / ((F.M - F.Q : ℕ) : ℚ) = z)
    (hl : (4 : ℚ) / 3 < z) (hr : z < 5 / 2) (h2 : z ≠ 2) : False := by
  obtain ⟨c, hc, hz⟩ := fiveThree_cover hl hr h2
  exact fiveThree_firstOrder_excludes hc (fiveThree_all_witnesses c hc) F G hPoles hE
    (fun q hq => by rw [hz_fin q hq]; exact hz)
    (by rw [hz_inf]; exact hz)

end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.fiveThree_all_witnesses
#print axioms Conjectures.Erdos.P931.fiveThree_no_nonint_slope
#print axioms Conjectures.Erdos.P931.fiveThree_no_nonint_slope_via_cover
