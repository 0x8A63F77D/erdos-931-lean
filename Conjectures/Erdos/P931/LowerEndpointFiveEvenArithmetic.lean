module
public import Conjectures.Erdos.P931.LowerEndpointArithmetic

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open scoped BigOperators

def fiveA (j : ℕ) : ℚ := 18-12*((j:ℚ)-2)^2
def fiveV (j : ℕ) (v : ℚ) : ℚ := 124*(-1:ℚ)^j*v/(binom 4 j:ℚ)
def fiveK (j : ℕ) : ℚ := 6*(-1:ℚ)^j*(binom 4 j:ℚ)
def fiveH (j : ℕ) : ℚ := ([59,240,198,240,59] : List ℚ)[j]?.getD 0

theorem fiveH_nonneg (j : ℕ) (hj : j≤4) : 0≤fiveH j := by
  interval_cases j <;> decide +kernel

theorem fiveEven_exclusive_bound (j : ℕ) (hj : j≤4) (heven : j%2=0) :
    18*(binom 4 j:ℚ)≤fiveH j := by
  interval_cases j <;> simp_all <;> decide +kernel

theorem fivePoint_bound (j i e : ℕ) (hj : j≤4) (hi : i<3) (he : 0<e) :
    200-fiveA j*(lateWeight 3 i-2)-fiveV j (lateWeight 3 i)/(e:ℚ) +
      (e:ℚ)*fiveK j*(lateWeight 3 i-1) ≤ (e:ℚ)*fiveH j := by
  have hep : (0:ℚ)<(e:ℚ) := by exact_mod_cast he
  have he1 : (1:ℚ)≤(e:ℚ) := by exact_mod_cast he
  have ht0 : 0≤(1:ℚ)/(e:ℚ) := by positivity
  have ht1 : (1:ℚ)/(e:ℚ)≤1 := (div_le_iff₀ hep).mpr (by simpa using he1)
  have hbound :
      quadraticBound (200-fiveA j*(lateWeight 3 i-2)) (fiveV j (lateWeight 3 i)) +
        fiveK j*(lateWeight 3 i-1) ≤ fiveH j := by
    interval_cases j <;> interval_cases i <;> decide +kernel
  have h := (add_le_add (quadratic_le_bound (200-fiveA j*(lateWeight 3 i-2))
    (fiveV j (lateWeight 3 i)) _ ht0 ht1) (le_refl (fiveK j*(lateWeight 3 i-1)))).trans hbound
  have hh := mul_le_mul_of_nonneg_left h hep.le
  calc
    _ = (e:ℚ)*((200-fiveA j*(lateWeight 3 i-2))*((1:ℚ)/(e:ℚ)) -
      fiveV j (lateWeight 3 i)*((1:ℚ)/(e:ℚ))^2+fiveK j*(lateWeight 3 i-1)) := by
      field_simp [hep.ne']
    _ ≤ _ := hh

theorem fiveH_sum : ∑ j∈Finset.range 5,fiveH j = (796:ℚ) := by decide +kernel

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fivePoint_bound
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fiveEven_exclusive_bound
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fiveH_sum
