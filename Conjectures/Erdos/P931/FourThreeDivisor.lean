module
public import Conjectures.Erdos.P931.ParameterLine

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree
variable {K : Type*} [Field K] [IsAlgClosed K]

theorem divisorContradiction (ψ : RatFunc K) (hψ : ψ ≠ 0)
    (s : Finset K) (hs : finiteSupport ψ ⊆ s)
    (x y m d j : K → ℤ) (A B n mi di : ℤ) (hn : 0 ≤ n)
    (hx : ∑ a ∈ s, x a = 4 * (mi + ∑ a ∈ s, m a))
    (hy : ∑ a ∈ s, y a = 3 * (di + ∑ a ∈ s, d a))
    (hj : ∑ a ∈ s, j a ≤ 1)
    (finite : ∀ a ∈ s, 4*A*m a + 3*B*d a - A*x a - B*y a - n*j a ≤ finiteOrder ψ a)
    (inf : 4*A*mi + 3*B*di - n < infinityOrder ψ - 2*n) : False := by
  have h := Finset.sum_le_sum finite
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [hx,hy] at h
  have z := divisor_sum ψ hψ s hs
  linarith [mul_le_mul_of_nonneg_left hj hn]

#print axioms divisorContradiction
end Conjectures.Erdos.P931.FourThree
