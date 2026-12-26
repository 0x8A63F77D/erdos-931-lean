module
public import Conjectures.Erdos.P931.LowerEndpointFiveOddWeights
public import Mathlib.Data.Fintype.Prod

/-! Integer square-distance formulation of L6. All bounds use exact
integer arithmetic; the three small degrees retain the residue error. -/
@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open scoped BigOperators

abbrev FiveOddIndex := Fin 5 × Fin 3 × Fin 5
def fiveOddWeight (a : FiveOddIndex) : ℤ :=
  fiveOddP a.1 a.2.1 a.2.2

def fiveOddError (s : ℤ) : ℤ :=
  min ((s % 20000)^2) ((20000-s % 20000)^2)

theorem fiveOddError_nonneg (s : ℤ) : 0≤fiveOddError s :=
  le_min (sq_nonneg _) (sq_nonneg _)

theorem fiveOddError_le (s n : ℤ) :
    fiveOddError s≤(20000*n-s)^2 := by
  have hr := Int.emod_nonneg s (by decide : (20000:ℤ)≠0)
  have hrt := Int.emod_lt_of_pos s (by decide : (0:ℤ)<20000)
  have hq := Int.ediv_mul_add_emod s 20000
  by_cases h : n≤s/20000
  · have hle : s%20000≤s-20000*n := by omega
    have hs := pow_le_pow_left₀ hr hle 2
    apply (min_le_left _ _).trans
    rw [show (20000*n-s)^2=(s-20000*n)^2 by ring]; exact hs
  · have hle : 20000-s%20000≤20000*n-s := by omega
    have hpos : 0≤20000-s%20000 := by omega
    exact (min_le_right _ _).trans (pow_le_pow_left₀ hpos hle 2)

theorem fiveOddWeight_square_sum :
    ∑ a : FiveOddIndex, (fiveOddWeight a)^2 = 560786487 := by decide +kernel

theorem fiveOddError_small :
    (∑ a : FiveOddIndex, fiveOddError (3*fiveOddWeight a)) = 1014438383 ∧
    (∑ a : FiveOddIndex, fiveOddError (6*fiveOddWeight a)) = 857273532 ∧
    (∑ a : FiveOddIndex, fiveOddError (9*fiveOddWeight a)) = 616585447 := by
  decide +kernel

theorem fiveOdd_scaled_square (M : ℤ) (n : FiveOddIndex → ℤ) :
    ∑ a : FiveOddIndex, fiveOddError (M*fiveOddWeight a) ≤
       400000000*(∑ a : FiveOddIndex, (n a)^2)
        -40000*M*(∑ a : FiveOddIndex, fiveOddWeight a*n a)
        +M^2*560786487 := by
  calc
    _ ≤ ∑ a : FiveOddIndex, (20000*n a-M*fiveOddWeight a)^2 := by
      apply Finset.sum_le_sum
      intro a _
      exact fiveOddError_le _ _
    _ = ∑ a : FiveOddIndex, (400000000*(n a)^2
         -40000*M*(fiveOddWeight a*n a)+M^2*(fiveOddWeight a)^2) := by
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        fiveOddWeight_square_sum]

/-- Once the L4 square upper bound and the summed L5 lower bound hold,
the odd-exclusive branch is contradictory. This theorem assumes those
two bounds; it does not assume or prove the geometric discriminant step. -/
theorem fiveOddSquare_excludes (M : ℤ) (n : FiveOddIndex → ℤ)
    (hM : 0<M) (hdiv : 3∣M)
    (hweight : 28025*M+17488≤∑ a : FiveOddIndex, fiveOddWeight a*n a)
    (hupper : 3*(∑ a : FiveOddIndex, (n a)^2)≤4*M^2+7*M+3) : False := by
  have hs := fiveOdd_scaled_square M n
  have hw := mul_le_mul_of_nonneg_left hweight (show 0≤40000*M by positivity)
  by_cases hlarge : 12≤M
  · have he : 0≤∑ a : FiveOddIndex, fiveOddError (M*fiveOddWeight a) := by
      apply Finset.sum_nonneg
      intro a _
      exact fiveOddError_nonneg _
    have hq : 0≤M*(M-12) := mul_nonneg hM.le (sub_nonneg.mpr hlarge)
    nlinarith only [hs,hw,hupper,he,hq,hlarge]
  · have hm : M=3 ∨ M=6 ∨ M=9 := by
      obtain ⟨m,hm⟩ := hdiv
      omega
    rcases hm with rfl|rfl|rfl
    · rw [fiveOddError_small.1] at hs
      norm_num at hw hs hupper
      omega
    · rw [fiveOddError_small.2.1] at hs
      norm_num at hw hs hupper
      omega
    · rw [fiveOddError_small.2.2] at hs
      norm_num at hw hs hupper
      omega

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fiveOddError_le
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fiveOddWeight_square_sum
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fiveOddError_small
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fiveOddSquare_excludes
