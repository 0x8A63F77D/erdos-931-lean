module
public import Conjectures.Erdos.P931.LowerEndpointNearTrace
public import Mathlib.Data.Nat.Choose.Central

/-!
# Uniform scalar contradiction for the actual near-ratio obstruction

The central binomial ratios decrease along each parity of q by the
standard central-binomial recurrence. This proves the original rho≤1/5
bound for L≥11, with the same small q exceptions and L=10 check as the
frozen manuscript. The final theorem consumes the actual V/loss/trace
obstruction, not a hypothetical numerical array.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators
noncomputable section

def nearCentral (n : ℕ) : ℚ := (Nat.centralBinom n:ℚ)

theorem nearCentral_pos (n : ℕ) : 0<nearCentral n := by
  unfold nearCentral
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact_mod_cast Nat.choose_pos (show n≤2*n by omega)

theorem nearCentral_succ (n : ℕ) :
    nearCentral (n+1)=(4*(n:ℚ)+2)/((n:ℚ)+1)*nearCentral n := by
  have he : ((n:ℚ)+1)*nearCentral (n+1)=2*(2*(n:ℚ)+1)*nearCentral n := by
    unfold nearCentral
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have hp : ((n:ℚ)+1)≠0 := by positivity
  calc
    _ = ((4*(n:ℚ)+2)*nearCentral n)/((n:ℚ)+1) := by
      apply (eq_div_iff hp).mpr
      rw [mul_comm (nearCentral (n+1))]
      linarith only [he]
    _ = _ := by ring

theorem nearCentral_pred (n : ℕ) (hn : 0<n) :
    nearCentral n=(4*(n:ℚ)-2)/(n:ℚ)*nearCentral (n-1) := by
  have h := nearCentral_succ (n-1)
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hn)] at h
  have hc : (((n-1:ℕ):ℚ))=(n:ℚ)-1 := by rw [Nat.cast_sub (Nat.succ_le_of_lt hn),Nat.cast_one]
  rw [hc] at h
  exact h.trans (by rw [sub_add_cancel]; ring)

def endpointLateRatio (q : ℕ) : ℚ :=
  centralWeight q/(2*(lateZ q:ℚ))

def nearOddRatio (s : ℕ) : ℚ := (nearCentral s)^2/(2*nearCentral (2*s))
def nearEvenRatio (s : ℕ) : ℚ := (nearCentral s)^2/(8*nearCentral (2*s-1))

theorem endpointLateRatio_odd (s : ℕ) :
    endpointLateRatio (2*s+1)=nearOddRatio s := by
  unfold endpointLateRatio nearOddRatio centralWeight lateZ nearCentral
  simp only [binom_eq_choose,Nat.centralBinom_eq_two_mul_choose]
  rw [show 2*s+1-1=2*s by omega,show (2*s+1)/2=s by omega,
    show 2*(2*s+1)-2=2*(2*s) by omega]

theorem nearEven_middle (s : ℕ) (hs : 0<s) :
    2*(2*s-1).choose s=Nat.centralBinom s := by
  obtain ⟨t,rfl⟩ : ∃ t : ℕ,s=t+1 := ⟨s-1,by omega⟩
  rw [Nat.centralBinom_eq_two_mul_choose,show 2*(t+1)-1=2*t+1 by omega,
    show 2*(t+1)=(2*t+1)+1 by omega]
  conv_rhs => rw [Nat.choose_succ_succ']
  rw [Nat.choose_symm_half t]
  ring

theorem endpointLateRatio_even (s : ℕ) (hs : 0<s) :
    endpointLateRatio (2*s)=nearEvenRatio s := by
  unfold endpointLateRatio nearEvenRatio centralWeight lateZ
  simp only [binom_eq_choose]
  rw [show 2*s/2=s by omega,show 2*(2*s)-2=2*(2*s-1) by omega]
  have hB : ((2*s-1).choose s:ℚ)=nearCentral s/2 := by
    apply (eq_div_iff (by norm_num : (2:ℚ)≠0)).mpr
    unfold nearCentral
    have hh : (2:ℚ)*((2*s-1).choose s:ℚ)=(Nat.centralBinom s:ℚ) := by
      exact_mod_cast nearEven_middle s hs
    simpa only [mul_comm (2:ℚ)] using hh
  rw [hB,← Nat.centralBinom_eq_two_mul_choose]
  change (nearCentral s/2)^2/(2*nearCentral (2*s-1))=
    (nearCentral s)^2/(8*nearCentral (2*s-1))
  field_simp [(nearCentral_pos (2*s-1)).ne']
  ring

private theorem nearOddCoefficient_le (x : ℚ) (hx : 0≤x) :
    ((4*x+2)/(x+1))^2≤((8*x+6)/(2*x+2))*((8*x+2)/(2*x+1)) := by
  rw [div_pow,div_mul_div_comm]
  have h1 : 0<x+1 := by linarith
  have h2 : 0<2*x+2 := by linarith
  have h3 : 0<2*x+1 := by linarith
  apply (div_le_div_iff₀ (pow_pos h1 _) (mul_pos h2 h3)).mpr
  have hid : (8*x+6)*(8*x+2)*(x+1)^2-(4*x+2)^2*((2*x+2)*(2*x+1))=
      32*x^3+60*x^2+32*x+4 := by ring
  apply sub_nonneg.mp
  rw [hid]
  positivity

private theorem nearEvenCoefficient_le (x : ℚ) (hx : 1≤x) :
    ((4*x+2)/(x+1))^2≤((8*x+2)/(2*x+1))*((8*x-2)/(2*x)) := by
  rw [div_pow,div_mul_div_comm]
  have h1 : 0<x+1 := by linarith
  have h2 : 0<2*x+1 := by linarith
  have h3 : 0<2*x := by linarith
  apply (div_le_div_iff₀ (pow_pos h1 _) (mul_pos h2 h3)).mpr
  have hid : (8*x+2)*(8*x-2)*(x+1)^2-(4*x+2)^2*((2*x+1)*(2*x))=
      32*(x-1)^3+108*(x-1)^2+104*(x-1)+24 := by ring
  apply sub_nonneg.mp
  rw [hid]
  have hp : 0≤x-1 := by linarith
  positivity

theorem nearOddRatio_step (s : ℕ) : nearOddRatio (s+1)≤nearOddRatio s := by
  unfold nearOddRatio
  apply (div_le_div_iff₀ (by have := nearCentral_pos (2*(s+1)); positivity)
    (by have := nearCentral_pos (2*s); positivity)).mpr
  have hZ : nearCentral (2*(s+1))=
      ((8*(s:ℚ)+6)/(2*(s:ℚ)+2))*(((8*(s:ℚ)+2)/(2*(s:ℚ)+1))*nearCentral (2*s)) := by
    rw [show 2*(s+1)=(2*s+1)+1 by omega,nearCentral_succ (2*s+1),nearCentral_succ (2*s)]
    push_cast
    ring
  rw [nearCentral_succ s,hZ]
  have hcoef := nearOddCoefficient_le (s:ℚ) (by positivity)
  have hm : 0≤2*nearCentral (2*s)*(nearCentral s)^2 := by
    have := nearCentral_pos (2*s)
    positivity
  calc
    _ = (2*nearCentral (2*s)*(nearCentral s)^2)*((4*(s:ℚ)+2)/((s:ℚ)+1))^2 := by ring
    _ ≤ (2*nearCentral (2*s)*(nearCentral s)^2)*
        (((8*(s:ℚ)+6)/(2*(s:ℚ)+2))*((8*(s:ℚ)+2)/(2*(s:ℚ)+1))) :=
      mul_le_mul_of_nonneg_left hcoef hm
    _ = _ := by ring

theorem nearEvenRatio_step (s : ℕ) (hs : 0<s) : nearEvenRatio (s+1)≤nearEvenRatio s := by
  unfold nearEvenRatio
  apply (div_le_div_iff₀ (by have := nearCentral_pos (2*(s+1)-1); positivity)
    (by have := nearCentral_pos (2*s-1); positivity)).mpr
  have hZ : nearCentral (2*(s+1)-1)=
      ((8*(s:ℚ)+2)/(2*(s:ℚ)+1))*(((8*(s:ℚ)-2)/(2*(s:ℚ)))*nearCentral (2*s-1)) := by
    rw [show 2*(s+1)-1=2*s+1 by omega,nearCentral_succ (2*s),
      nearCentral_pred (2*s) (by omega)]
    push_cast
    ring
  rw [nearCentral_succ s,hZ]
  have hs' : (1:ℚ)≤(s:ℚ) := by exact_mod_cast Nat.succ_le_of_lt hs
  have hcoef := nearEvenCoefficient_le (s:ℚ) hs'
  have hm : 0≤8*nearCentral (2*s-1)*(nearCentral s)^2 := by
    have := nearCentral_pos (2*s-1)
    positivity
  calc
    _ = (8*nearCentral (2*s-1)*(nearCentral s)^2)*((4*(s:ℚ)+2)/((s:ℚ)+1))^2 := by ring
    _ ≤ (8*nearCentral (2*s-1)*(nearCentral s)^2)*
        (((8*(s:ℚ)+2)/(2*(s:ℚ)+1))*((8*(s:ℚ)-2)/(2*(s:ℚ)))) :=
      mul_le_mul_of_nonneg_left hcoef hm
    _ = _ := by ring

theorem endpointLateRatio_le (q : ℕ) (hq : 8≤q) : endpointLateRatio q≤1/5 := by
  have heven (s : ℕ) (hs : 4≤s) : nearEvenRatio s≤1/5 := by
    have h : ∀ t : ℕ,nearEvenRatio (4+t)≤1/5 := by
      intro t
      induction t with
      | zero =>
        have hb : endpointLateRatio 8≤1/5 := by decide +kernel
        change endpointLateRatio (2*4)≤1/5 at hb
        rw [endpointLateRatio_even 4 (by decide)] at hb
        exact hb
      | succ t ih =>
        rw [Nat.add_succ]
        exact (nearEvenRatio_step (4+t) (by omega)).trans ih
    rw [show s=4+(s-4) by omega]
    exact h _
  have hodd (s : ℕ) (hs : 4≤s) : nearOddRatio s≤1/5 := by
    have h : ∀ t : ℕ,nearOddRatio (4+t)≤1/5 := by
      intro t
      induction t with
      | zero =>
        have hb : endpointLateRatio 9≤1/5 := by decide +kernel
        change endpointLateRatio (2*4+1)≤1/5 at hb
        rw [endpointLateRatio_odd 4] at hb
        exact hb
      | succ t ih =>
        rw [Nat.add_succ]
        exact (nearOddRatio_step (4+t)).trans ih
    rw [show s=4+(s-4) by omega]
    exact h _
  by_cases hpar : q%2=0
  · obtain ⟨s,hs⟩ : ∃ s : ℕ,q=2*s := ⟨q/2,by omega⟩
    rw [hs,endpointLateRatio_even s (by omega)]
    exact heven s (by omega)
  · obtain ⟨s,hs⟩ : ∃ s : ℕ,q=2*s+1 := ⟨q/2,by omega⟩
    rw [hs,endpointLateRatio_odd]
    exact hodd s (by omega)

theorem endpointNearRho_factor (q L : ℕ) (hq : 0<q) (hL : 0<L) :
    endpointNearRho q L=(q:ℚ)/(L:ℚ)*endpointLateRatio q := by
  have hZ : (lateZ q:ℚ)≠0 := by
    unfold lateZ
    rw [binom_eq_choose]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hLn : (L:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  unfold endpointNearRho endpointLateRatio
  field_simp [hZ,hLn]

theorem endpointLateRatio_nonneg (q : ℕ) : 0≤endpointLateRatio q := by
  unfold endpointLateRatio centralWeight
  positivity

theorem endpointNearRho_le (q L : ℕ) (hL : 11≤L) (hql : q<L) (hnear : L<2*q) :
    endpointNearRho q L≤1/5 := by
  have hq : 6≤q := by omega
  have hL' : (0:ℚ)<(L:ℚ) := by exact_mod_cast (show 0<L by omega)
  rw [endpointNearRho_factor q L (by omega) (by omega)]
  by_cases hq8 : 8≤q
  · have hh : (q:ℚ)/(L:ℚ)≤1 := (div_le_iff₀ hL').mpr
      (by simpa only [one_mul] using (show (q:ℚ)≤(L:ℚ) by exact_mod_cast hql.le))
    calc
      _ ≤ 1*endpointLateRatio q := mul_le_mul_of_nonneg_right hh (endpointLateRatio_nonneg q)
      _ ≤ _ := by simpa only [one_mul] using endpointLateRatio_le q hq8
  · have hh : (q:ℚ)/(L:ℚ)≤(q:ℚ)/11 := by
      have h11 : (11:ℚ)≤(L:ℚ) := by exact_mod_cast hL
      have h := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num : (0:ℚ)<11) h11)
        (show (0:ℚ)≤(q:ℚ) by positivity)
      simpa only [←mul_div_assoc,mul_one] using h
    have hsmall : (q:ℚ)/11*endpointLateRatio q≤1/5 := by
      have hq7 : q≤7 := by omega
      interval_cases q <;> decide +kernel
    exact (mul_le_mul_of_nonneg_right hh (endpointLateRatio_nonneg q)).trans hsmall

theorem endpointNearRho_ten (q : ℕ) (hql : q<10) (hnear : 10<2*q) :
    endpointNearRho q 10≤49/286 := by
  have hq : 6≤q := by omega
  interval_cases q <;> decide +kernel

theorem endpointNearScalar_strict (q L : ℕ) (hL : 10≤L) (hql : q<L) (hnear : L<2*q) :
    endpointNearR L+((L:ℚ)^2-endpointNearR L)*endpointNearRho q L<((L:ℚ)^2+2)/3 := by
  have hr : 0≤(L:ℚ)^2-endpointNearR L := sub_nonneg.mpr (endpointNearR_le_Lsq L hL)
  by_cases hL11 : 11≤L
  · have hp : (11:ℚ)≤(L:ℚ) := by exact_mod_cast hL11
    have hd : (19:ℚ)≤2*(L:ℚ)-3 := by linarith
    have hR : endpointNearR L≤(3:ℚ)/19*(L:ℚ)^2 := by
      calc
        _ ≤ 3*(L:ℚ)^2/(2*(L:ℚ)-3) := endpointNearR_le_fraction L hL
        _ ≤ 3*(L:ℚ)^2/19 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
        _ = _ := by ring
    calc
      _ ≤ endpointNearR L+((L:ℚ)^2-endpointNearR L)*(1/5) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (endpointNearRho_le q L hL11 hql hnear) hr)
      _ = (L:ℚ)^2/5+(4:ℚ)/5*endpointNearR L := by ring
      _ ≤ (31:ℚ)/95*(L:ℚ)^2 := by
        have h := mul_le_mul_of_nonneg_left hR (by norm_num : 0≤(4:ℚ)/5)
        linarith only [h]
      _ < _ := by nlinarith only [sq_nonneg (L:ℚ)]
  · have hLt : L=10 := by omega
    subst L
    calc
      _ ≤ endpointNearR 10+((10:ℚ)^2-endpointNearR 10)*(49/286) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (endpointNearRho_ten q hql hnear) hr)
      _ < _ := by norm_num [endpointNearR]

/-- Actual normalized rational-map exclusion for every long near-ratio
lower endpoint. All steps are plugged into the true common-grid traces. -/
theorem actualRatFunc_lowerEndpoint_near {K : Type*} [Field K] [CharZero K]
    [DecidableEq K] [IsAlgClosed K]
    (F G : RatFunc K) (L q : ℕ) (hL : 10≤L) (hql : q<L) (hnear : L<2*q)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=K) (L+1),a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=K) q,a∈(G.num-C i*G.denom).roots)
    (hend : (L+1)*F.num.natDegree=q*G.num.natDegree+F.num.natDegree) : False := by
  have hq : 0<q := by omega
  obtain ⟨d⟩ := actualEndpointGridData F G L q hq
    hFroots hGroots hF hG hmode hshare hend
  have heq : L*F.num.natDegree=q*G.num.natDegree := by
    rw [Nat.add_mul,one_mul] at hend
    omega
  exact (not_le_of_gt (endpointNearScalar_strict q L hL hql hnear))
    (endpointNearActual_obstruction d hq hql hnear hL (by omega) (by omega) heq)

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.nearCentral_succ
#print axioms Conjectures.Erdos.P931.LowerEndpoint.nearCentral_pred
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointLateRatio_odd
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointLateRatio_even
#print axioms Conjectures.Erdos.P931.LowerEndpoint.nearOddRatio_step
#print axioms Conjectures.Erdos.P931.LowerEndpoint.nearEvenRatio_step
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointLateRatio_le
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearRho_le
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearRho_ten
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearScalar_strict
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualRatFunc_lowerEndpoint_near
