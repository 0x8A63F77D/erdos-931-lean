module
public import Conjectures.Erdos.P931.UpperEndpointSigned

/-!
# Point bounds for the real triple upper endpoint

Labels 0,1,2 are the translated marks −1,0,1. The sign is retained:
outer subjects have W=1/e or −1/(2e), middle subjects have
W=−2/e or 1/e. These are the only four scalar possibilities.
The auxiliary charge is e times the actual choose(2,j) plus the
indicator W=1. This is U4's signed test, not a square-only surrogate.
-/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
noncomputable section

def tripleW (i j e : ℕ) : ℝ :=
  (-1:ℝ)^(2-j+2-i)*(Nat.choose 2 i:ℝ)/((e:ℝ)*(Nat.choose 2 j:ℝ))

def tripleH (w : ℝ) : ℝ := 2*w^2-w

def tripleB (j e : ℕ) (w : ℝ) : ℝ :=
  (e:ℝ)*(Nat.choose 2 j:ℝ)+(if w=1 then 1 else 0)

theorem tripleH_lower (w : ℝ) : -(1/8:ℝ)≤tripleH w := by
  unfold tripleH
  nlinarith only [sq_nonneg (w-1/4)]

theorem tripleOuterPos (e : ℕ) (he : 4≤e) :
    tripleH (1/(e:ℝ))≤1 ∧ 2≤(e:ℝ)+(if 1/(e:ℝ)=1 then 1 else 0) := by
  have hE : 4≤(e:ℝ) := by exact_mod_cast he
  have hp : (0:ℝ)<(e:ℝ) := by linarith
  have hx : 0<1/(e:ℝ) := div_pos (by norm_num) hp
  have hxle : 1/(e:ℝ)≤1/4 := (div_le_iff₀ hp).2 (by linarith)
  constructor
  · unfold tripleH
    have hh := mul_nonneg (sub_nonneg.mpr hxle) (by linarith : 0≤1/(e:ℝ)+1/4)
    nlinarith only [hh,hx.le]
  · split_ifs <;> linarith

theorem tripleOuterNeg (e : ℕ) (he : 4≤e) :
    tripleH (-1/(2*(e:ℝ)))≤1 ∧ 2≤2*(e:ℝ)+(if -1/(2*(e:ℝ))=1 then 1 else 0) := by
  have hE : 4≤(e:ℝ) := by exact_mod_cast he
  have hp : 0<2*(e:ℝ) := by linarith
  have hx : 0<1/(2*(e:ℝ)) := div_pos (by norm_num) hp
  have hxle : 1/(2*(e:ℝ))≤1/8 := (div_le_iff₀ hp).2 (by linarith)
  constructor
  · unfold tripleH
    rw [neg_div]
    have hh := mul_nonneg (sub_nonneg.mpr hxle) (by linarith : 0≤1/(2*(e:ℝ))+1/8)
    nlinarith only [hh,hxle]
  · split_ifs <;> linarith

theorem tripleMiddleNeg (e : ℕ) (he : 4≤e) :
    4≤tripleH (-2/(e:ℝ))+(e:ℝ)+(if -2/(e:ℝ)=1 then 1 else 0) := by
  have hE : 4≤(e:ℝ) := by exact_mod_cast he
  have hp : 0<(e:ℝ) := by linarith
  have hx : -2/(e:ℝ)≤0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le
  unfold tripleH
  split_ifs <;> nlinarith only [hE,hx,sq_nonneg (-2/(e:ℝ))]

theorem tripleMiddlePos (e : ℕ) (he : 4≤e) :
    4≤tripleH (1/(e:ℝ))+2*(e:ℝ)+(if 1/(e:ℝ)=1 then 1 else 0) := by
  have hE : 4≤(e:ℝ) := by exact_mod_cast he
  have hh := tripleH_lower (1/(e:ℝ))
  split_ifs <;> linarith

/-- All positive multiplicities, not merely e≤4. The small cases
are exact rational arithmetic; the remaining e≥4 use the above
uniform scalar bounds. -/
theorem tripleLocal_bound (i j e : ℕ) (hi : i≤2) (hj : j≤2) (he : 0<e) :
    ((i=0 ∨ i=2) → tripleH (tripleW i j e)≤1 ∧ 2≤tripleB j e (tripleW i j e)) ∧
      (i=1 → 4≤tripleH (tripleW i j e)+tripleB j e (tripleW i j e)) := by
  by_cases he3 : e≤3
  · interval_cases i <;> interval_cases j <;> interval_cases e <;>
      norm_num [tripleW,tripleH,tripleB,Nat.choose]
  have he4 : 4≤e := by omega
  have hcancel : (2:ℝ)/((e:ℝ)*2)=1/(e:ℝ) := by
    calc
      _ = (2*1)/(2*(e:ℝ)) := by rw [mul_one,mul_comm (e:ℝ) 2]
      _ = _ := mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)
  interval_cases i <;> interval_cases j <;>
    norm_num [tripleW,tripleB,Nat.choose] <;>
    first
    | simpa [one_div] using tripleOuterPos e he4
    | simpa [mul_comm] using tripleOuterNeg e he4
    | simpa [add_assoc] using tripleMiddleNeg e he4
    | simpa [add_assoc,mul_comm,hcancel,one_div] using tripleMiddlePos e he4

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.tripleLocal_bound
