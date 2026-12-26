module
public import Conjectures.Erdos.P931.SeriesExclusiveOrders

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
variable {K : Type*} [Field K]

def bin (u r : ℕ) (i : K) := i^(u-r) * (u.choose r : K)

theorem translated (X i : K) (u : ℕ) :
    (i+X)^u = ∑ r ∈ Finset.range (u+1), bin u r i * X^r := by
  rw [add_comm,add_pow]
  apply Finset.sum_congr rfl
  intro r _
  unfold bin
  ring

theorem expandZW (z h a b : K) (s t : ℕ) :
    (z+a)^s * (h*a+b)^t =
      ∑ f ∈ Finset.range (t+1), ∑ e ∈ Finset.range (s+1),
        (bin s e z * bin t f h) * (a^(e+(t-f)) * b^f) := by
  rw [translated b,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [translated a,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  unfold bin
  rw [pow_add,mul_pow]
  ring

theorem expandColumn (i j z h X Y a b : K) (u v s t : ℕ) :
    (i+X)^u * (j+Y)^v * (z+a)^s * (h*a+b)^t =
      ∑ r ∈ Finset.range (u+1), ∑ d ∈ Finset.range (v+1),
        ∑ f ∈ Finset.range (t+1), ∑ e ∈ Finset.range (s+1),
          (bin u r i * bin v d j * bin s e z * bin t f h) *
            (X^r * Y^d * a^(e+(t-f)) * b^f) := by
  rw [mul_assoc _ ((z+a)^s),translated X,translated Y,expandZW,
    Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  conv_lhs =>
    lhs
    rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem shiftedSupport {s t n f e : ℕ} (hn : s+3*t ≤ n)
    (hf : f < t+1) (he : e < s+1) : e+(t-f)+3*f ≤ n := by omega

#print axioms expandColumn
#print axioms shiftedSupport
end Conjectures.Erdos.P931.FourThree
