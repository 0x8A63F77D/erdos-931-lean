module
public import Conjectures.Erdos.P931.UpperEndpointEqualEven

/-! Small equal upper endpoints: n=3 and n=5. Only the finite
local scalar table (group labels and e=1,2,3,4) is evaluated;
all larger multiplicities are handled by a uniform inequality. -/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
noncomputable section

def endpointGroup (n i : ℕ) := min i (n-i)

def smallSq (n u v e : ℕ) : ℝ :=
  (Nat.choose n u:ℝ)^2/((e:ℝ)^2*(Nat.choose n v:ℝ)^2)

def smallCorrection (n u : ℕ) : ℝ :=
  if u=0 then -((n/2:ℕ):ℝ) else 1

def smallRow (n u : ℕ) : ℝ :=
  if n=3 then (if u=0 then 7/4 else 17/4)
  else if u=0 then 1 else if u=1 then 13/4 else 5

def smallJ (n u v e : ℕ) : ℝ :=
  (e:ℝ)*(v+1)+2*(if smallSq n u v e=1 then 1 else 0)+
    smallCorrection n u*smallSq n u v e

theorem endpointGroup_le (n i : ℕ) (hi : i≤n) :
    endpointGroup n i≤n/2 := by
  unfold endpointGroup
  omega

theorem smallGroup_choose (n i : ℕ) (hn : n=3 ∨ n=5) (hi : i≤n) :
    Nat.choose n (endpointGroup n i)=Nat.choose n i := by
  rcases hn with rfl|rfl <;> interval_cases i <;> decide

theorem smallLocal_bound (n u v e : ℕ) (hn : n=3 ∨ n=5)
    (hu : u≤n/2) (hv : v≤n/2) (he : 0<e) :
    smallRow n u≤smallJ n u v e := by
  by_cases he4 : e≤4
  · rcases hn with rfl|rfl <;> interval_cases u <;> interval_cases v <;>
      interval_cases e <;>
      norm_num [smallRow,smallJ,smallSq,smallCorrection,Nat.choose]
  have he5 : 5≤e := by omega
  have heR : (5:ℝ)≤(e:ℝ) := by exact_mod_cast he5
  have hv' : v≤n := by omega
  have hC : 1≤Nat.choose n v := Nat.choose_pos hv'
  have hprod : 5≤e*Nat.choose n v := by
    have hh := Nat.mul_le_mul_left e hC
    rw [Nat.mul_one] at hh
    omega
  have hprodR : 5≤(e:ℝ)*(Nat.choose n v:ℝ) := by exact_mod_cast hprod
  have hden : 25≤(e:ℝ)^2*(Nat.choose n v:ℝ)^2 := by
    nlinarith only [hprodR,sq_nonneg ((e:ℝ)*(Nat.choose n v:ℝ)-5)]
  have hbase : (5:ℝ)≤(e:ℝ)*(v+1) := by
    nlinarith only [heR, mul_nonneg (show 0≤(e:ℝ) by positivity) (show 0≤(v:ℝ) by positivity)]
  have hnon : 0≤smallSq n u v e := by unfold smallSq; positivity
  by_cases hu0 : u=0
  · subst u
    have hs : smallSq n 0 v e≤1/25 := by
      unfold smallSq
      rw [Nat.choose_zero_right,Nat.cast_one,one_pow]
      apply (div_le_iff₀ (by linarith : 0<(e:ℝ)^2*(Nat.choose n v:ℝ)^2)).2
      linarith only [hden]
    rcases hn with rfl|rfl <;>
      simp only [smallRow,smallJ,smallCorrection] <;>
      norm_num <;> split_ifs <;> linarith only [hbase,hs,hnon]
  · rcases hn with rfl|rfl <;>
      simp only [smallRow,smallJ,smallCorrection,ite_eq_right hu0] <;>
      norm_num <;> split_ifs <;> linarith only [hbase,hnon]

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.smallLocal_bound
#print axioms Conjectures.Erdos.P931.UpperEndpoint.smallGroup_choose
