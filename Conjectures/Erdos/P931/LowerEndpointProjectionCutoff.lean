module
public import Conjectures.Erdos.P931.LowerEndpointJohnsonIntersection
public import Conjectures.Erdos.P931.LowerEndpointCutoff
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Choose.Central

/-!
# The long lower-endpoint exponential contradiction

The verified Johnson projection ratio is bounded by the actual
binomial product. The logarithmic estimate is the first term of
Mathlib's series lower bound for log((1+x)/(1-x)). The exponent
comparison uses the genuine integer floor r=floor(2L/q). We use
the thirty-term checked cutoffs as in the manuscript, and propagate
q≥11 using the central-binomial ratio and the same strict exponent
increment. The final theorems consume the original actual grid.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators
noncomputable section

/-- The elementary logarithmic inequality used in (L1). -/
theorem endpointLog_ratio (x : ℝ) (hx : 0≤x) (hx1 : x<1) :
    (1-x)/(1+x)≤Real.exp (-2*x) := by
  have hp : 0<1-x := by linarith
  have hq : 0<1+x := by linarith
  have h := Real.sum_range_le_log_div hx hx1 1
  norm_num at h
  rw [Real.log_div hq.ne' hp.ne'] at h
  have hlog : Real.log ((1-x)/(1+x))≤-2*x := by
    rw [Real.log_div hp.ne' hq.ne']
    linarith
  have hh := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log (div_pos hp hq)] at hh

def endpointRatioProduct (L k : ℕ) : ℝ :=
  ∏ h∈Finset.range k,((L:ℝ)-(h:ℝ))/((L:ℝ)+1+(h:ℝ))

/-- Exact central-binomial ratio as the finite product in (L1). -/
theorem endpointRatioProduct_eq (L k : ℕ) (hk : k≤L) :
    (Nat.choose (2*L) (L-k):ℝ)/(Nat.choose (2*L) L:ℝ)=endpointRatioProduct L k := by
  have hZ : (Nat.choose (2*L) L:ℝ)≠0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  induction k with
  | zero => simp [endpointRatioProduct,hZ]
  | succ k ih =>
    have hk' : k≤L := by omega
    have hn : Nat.choose (2*L) (L-k)*(L-k)=
        Nat.choose (2*L) (L-(k+1))*(L+1+k) := by
      have h := Nat.choose_succ_right_eq (2*L) (L-(k+1))
      rwa [show L-(k+1)+1=L-k by omega,show 2*L-(L-(k+1))=L+1+k by omega] at h
    have hR : (Nat.choose (2*L) (L-k):ℝ)*((L:ℝ)-(k:ℝ))=
        (Nat.choose (2*L) (L-(k+1)):ℝ)*((L:ℝ)+1+(k:ℝ)) := by
      have h := congrArg (fun x : ℕ=>(x:ℝ)) hn
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk'] using h
    have hden : ((L:ℝ)+1+(k:ℝ))≠0 := by positivity
    rw [endpointRatioProduct,Finset.prod_range_succ]
    change _=endpointRatioProduct L k*(((L:ℝ)-(k:ℝ))/((L:ℝ)+1+(k:ℝ)))
    rw [← ih hk']
    have heq : (Nat.choose (2*L) (L-(k+1)):ℝ)=
        (Nat.choose (2*L) (L-k):ℝ)*((L:ℝ)-(k:ℝ))/((L:ℝ)+1+(k:ℝ)) :=
      (eq_div_iff hden).mpr hR.symm
    rw [heq]
    ring

/-- Sum of the arithmetic progression of log estimates. -/
theorem endpointRatioExponent_sum (L k : ℕ) :
    ∑ h∈Finset.range k,-2*((h:ℝ)+1/2)/((L:ℝ)+1/2)=
      -(k:ℝ)^2/((L:ℝ)+1/2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ]
    ring

/-- Multiply the termwise log estimate, keeping the exact k. -/
theorem endpointRatioProduct_exp (L k : ℕ) (hk : k≤L) :
    endpointRatioProduct L k≤Real.exp (-(k:ℝ)^2/((L:ℝ)+1/2)) := by
  unfold endpointRatioProduct
  calc
    _ ≤ ∏ h∈Finset.range k,Real.exp (-2*((h:ℝ)+1/2)/((L:ℝ)+1/2)) := by
      apply Finset.prod_le_prod₀
      · intro h hh
        have hlt : h<L := (Finset.mem_range.mp hh).trans_le hk
        exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hlt.le)) (by positivity)
      · intro h hh
        let x : ℝ := ((h:ℝ)+1/2)/((L:ℝ)+1/2)
        have hlt : h<L := (Finset.mem_range.mp hh).trans_le hk
        have hltR : (h:ℝ)<(L:ℝ) := by exact_mod_cast hlt
        have hd : 0<(L:ℝ)+1/2 := by positivity
        have hx : 0≤x := by unfold x; positivity
        have hx1 : x<1 := by
          unfold x
          apply (div_lt_iff₀ hd).mpr
          linarith
        have heq : ((L:ℝ)-(h:ℝ))/((L:ℝ)+1+(h:ℝ))=(1-x)/(1+x) := by
          have hden : ((L:ℝ)+1+(h:ℝ))≠0 := by positivity
          have hden' : 1+x≠0 := by linarith
          unfold x at hden' ⊢
          field_simp [hd.ne',hden,hden']
          ring
        rw [heq]
        simpa only [x,mul_div_assoc] using endpointLog_ratio x hx hx1
    _ = _ := by rw [← Real.exp_sum,endpointRatioExponent_sum]

/-- The literal floor r=floor(2L/q) and k=L-r give the paper's
exponent (L-1/2)(1-2/q)^2. -/
theorem endpointRatio_exp (L q : ℕ) (hq : 3≤q) :
    (Nat.choose (2*L) (2*L/q):ℝ)/(Nat.choose (2*L) L:ℝ)≤
      Real.exp (-(cutoffExponent q L:ℝ)) := by
  have hq' : 0<q := by omega
  have hqr : (0:ℝ)<(q:ℝ) := by exact_mod_cast hq'
  let r := 2*L/q
  have hrq : r*q≤2*L := Nat.div_mul_le_self _ _
  have hr : r≤L := by
    by_contra! h
    have hh := Nat.mul_lt_mul_of_pos_right h hq'
    have hl : 2*L≤L*q := by
      rw [Nat.mul_comm 2 L]
      exact Nat.mul_le_mul_left L (by omega)
    omega
  let k := L-r
  have hk : k≤L := Nat.sub_le _ _
  have hkr : (k:ℝ)=(L:ℝ)-(r:ℝ) := by rw [show k=L-r by rfl,Nat.cast_sub hr]
  have hLL : (0:ℝ)≤(L:ℝ) := by positivity
  let slope : ℝ := ((q:ℝ)-2)/(q:ℝ)
  have hqr' : (3:ℝ)≤(q:ℝ) := by exact_mod_cast hq
  have hs : 0≤slope := div_nonneg (by linarith) hqr.le
  have hrqR : (r:ℝ)*(q:ℝ)≤2*(L:ℝ) := by exact_mod_cast hrq
  have hbase : (L:ℝ)*slope≤(k:ℝ) := by
    rw [hkr]
    unfold slope
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hqr).mpr
    nlinarith only [hrqR]
  have hsq := pow_le_pow_left₀ (mul_nonneg hLL hs) hbase 2
  have hden : 0<(L:ℝ)+1/2 := by positivity
  have hexp : ((L:ℝ)-1/2)*slope^2≤(k:ℝ)^2/((L:ℝ)+1/2) := by
    apply (le_div_iff₀ hden).mpr
    calc
      _ ≤ (L:ℝ)^2*slope^2 := by nlinarith only [sq_nonneg slope]
      _ ≤ _ := by simpa only [mul_pow] using hsq
  have hcast : (cutoffExponent q L:ℝ)=((L:ℝ)-1/2)*slope^2 := by
    unfold cutoffExponent cutoffSlope slope
    push_cast
    rfl
  change (Nat.choose (2*L) r:ℝ)/(Nat.choose (2*L) L:ℝ)≤_
  rw [← show L-k=r by exact Nat.sub_sub_self hr,endpointRatioProduct_eq L k hk]
  exact (endpointRatioProduct_exp L k hk).trans
    (Real.exp_le_exp.mpr (by rw [hcast,neg_div]; exact neg_le_neg hexp))

/-- Exact real-cast form of the already checked RHS. -/
theorem cutoffRHS_cast (q L : ℕ) :
    (cutoffRHS q L:ℝ)=4*(L:ℝ)*(lateZ q:ℝ)/(q:ℝ) := by
  unfold cutoffRHS
  push_cast
  rfl

/-- The whole (L1), now from the actual grid, not assumed. -/
theorem endpointGrid_L1 {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {F G : RatFunc K} {L q : ℕ}
    (d : EndpointGridData F G L q) (hq : 3≤q) (hL : 0<L)
    (hM : 0<F.num.natDegree) (hD : 0<G.num.natDegree)
    (heq : L*F.num.natDegree=q*G.num.natDegree) :
    (1:ℝ)/(cutoffRHS q L:ℝ)≤Real.exp (-(cutoffExponent q L:ℝ)) := by
  have hq' : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have hL' : (L:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hZ' : (lateZ q:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lateZ_pos (by omega)))
  have hR : (1:ℝ)/(cutoffRHS q L:ℝ)=(q:ℝ)/(4*(L:ℝ)*(lateZ q:ℝ)) := by
    rw [cutoffRHS_cast]
    field_simp [hq',hL',hZ']
  rw [hR]
  exact (endpointGrid_projection_ratio d hq hL hM hD heq).trans (endpointRatio_exp L q hq)

/-- Fixed-q propagation from any strictly verified starting cutoff,
using the same slope proof as the existing checked finite rows. -/
theorem cutoffExp_propagate (q L₀ L : ℕ) (hq : 0<q) (hL₀ : 0<L₀) (hL : L₀≤L)
    (hslope : (1:ℚ)/(L₀:ℚ)≤cutoffSlope q)
    (hstart : (cutoffRHS q L₀:ℝ)<Real.exp (cutoffExponent q L₀:ℝ)) :
    (cutoffRHS q L:ℝ)<Real.exp (cutoffExponent q L:ℝ) := by
  have hL₀R : (0:ℝ)<(L₀:ℝ) := by exact_mod_cast hL₀
  have hLR : (0:ℝ)<(L:ℝ) := by exact_mod_cast (hL₀.trans_le hL)
  have hs : (1:ℝ)/(L₀:ℝ)≤(cutoffSlope q:ℝ) := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr hslope
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] using hh
  have hdelta : (0:ℝ)≤(L:ℝ)-(L₀:ℝ) := sub_nonneg.mpr (by exact_mod_cast hL)
  have hprod := mul_le_mul_of_nonneg_left hs hdelta
  have hratio : (L:ℝ)/(L₀:ℝ)=1+((L:ℝ)-(L₀:ℝ))*(1/(L₀:ℝ)) := by
    field_simp [hL₀R.ne']
    ring
  have hratio' :
      (L:ℝ)/(L₀:ℝ)≤Real.exp (((L:ℝ)-(L₀:ℝ))*(cutoffSlope q:ℝ)) := by
    rw [hratio]
    calc
      _ ≤ 1+((L:ℝ)-(L₀:ℝ))*(cutoffSlope q:ℝ) := by linarith only [hprod]
      _ ≤ _ := by simpa only [add_comm] using (Real.add_one_le_exp (((L:ℝ)-(L₀:ℝ))*(cutoffSlope q:ℝ)))
  have he : cutoffExponent q L=
      cutoffExponent q L₀+((L:ℚ)-(L₀:ℚ))*cutoffSlope q := by
    unfold cutoffExponent
    ring
  have heR : (cutoffExponent q L:ℝ)=
      (cutoffExponent q L₀:ℝ)+((L:ℝ)-(L₀:ℝ))*(cutoffSlope q:ℝ) := by
    have hh := congrArg (fun x : ℚ=>(x:ℝ)) he
    simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_natCast,Rat.cast_mul] using hh
  have hqR : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hRR : (cutoffRHS q L:ℝ)=(cutoffRHS q L₀:ℝ)*((L:ℝ)/(L₀:ℝ)) := by
    rw [cutoffRHS_cast,cutoffRHS_cast]
    field_simp [hL₀R.ne',hqR]
  calc
    _ = (cutoffRHS q L₀:ℝ)*((L:ℝ)/(L₀:ℝ)) := hRR
    _ < Real.exp (cutoffExponent q L₀:ℝ)*((L:ℝ)/(L₀:ℝ)) :=
      mul_lt_mul_of_pos_right hstart (div_pos hLR hL₀R)
    _ ≤ Real.exp (cutoffExponent q L₀:ℝ)*
        Real.exp (((L:ℝ)-(L₀:ℝ))*(cutoffSlope q:ℝ)) :=
      mul_le_mul_of_nonneg_left hratio' (Real.exp_pos _).le
    _ = _ := by rw [heR,Real.exp_add]

/-- Exact central-binomial step, at most four times the old value. -/
theorem lateZ_step (q : ℕ) (hq : 0<q) :
    lateZ (q+1)≤4*lateZ q := by
  have hZ (p : ℕ) : lateZ p=Nat.centralBinom (p-1) := by
    rw [lateZ,binom_eq_choose,Nat.centralBinom_eq_two_mul_choose,
      show 2*p-2=2*(p-1) by omega]
  rw [hZ,hZ,Nat.add_sub_cancel]
  have he := Nat.succ_mul_centralBinom_succ (q-1)
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hq)] at he
  have hc : 2*(2*(q-1)+1)≤q*4 := by omega
  have hh : q*Nat.centralBinom q≤q*(4*Nat.centralBinom (q-1)) := by
    rw [he,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ hc
  by_contra! h
  exact (not_lt_of_ge hh) (Nat.mul_lt_mul_of_pos_left h hq)

/-- Closed expression for the exact exponent at L=2q. -/
theorem cutoffExponent_twice (q : ℕ) (hq : 0<q) :
    cutoffExponent q (2*q)=2*(q:ℚ)-17/2+10/(q:ℚ)-2/(q:ℚ)^2 := by
  have hq' : (q:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  unfold cutoffExponent cutoffSlope
  push_cast
  field_simp [hq']
  ring

/-- The exponent increases by more than 1.9 when q increases
by one, for the unbounded-q part of the cutoff. -/
theorem cutoffExponent_step (q : ℕ) (hq : 11≤q) :
    (19/10:ℚ)<cutoffExponent (q+1) (2*(q+1))-cutoffExponent q (2*q) := by
  rw [cutoffExponent_twice _ (by omega),cutoffExponent_twice q (by omega)]
  push_cast
  let x : ℚ := q
  change (19/10:ℚ)<2*(x+1)-17/2+10/(x+1)-2/(x+1)^2-
    (2*x-17/2+10/x-2/x^2)
  have hx : 11≤x := by
    change (11:ℚ)≤(q:ℚ)
    exact_mod_cast hq
  have hx0 : 0<x := by linarith
  have hx1 : 0<x+1 := by linarith
  have h₁ : 10/x-10/(x+1)=10/(x*(x+1)) := by field_simp [hx0.ne',hx1.ne']; ring
  have hprod : (100:ℚ)<x*(x+1) := by
    nlinarith only [hx,sq_nonneg (x-11)]
  have h₂ : (10:ℚ)/(x*(x+1))<1/10 := (div_lt_iff₀ (mul_pos hx0 hx1)).mpr
    (by linarith only [hprod])
  have h₃ : 2/(x+1)^2≤2/x^2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact pow_le_pow_left₀ hx0.le (by linarith) 2
  linarith only [h₁,h₂,h₃]

theorem cutoffRHS_twice (q : ℕ) (hq : 0<q) :
    (cutoffRHS q (2*q):ℝ)=8*(lateZ q:ℝ) := by
  have hq' : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  rw [cutoffRHS_cast,Nat.cast_mul,Nat.cast_ofNat]
  field_simp [hq']
  ring

/-- The 1.9 increase is enough to dominate the factor four.
This uses only a three-term exponential partial sum. -/
theorem endpoint_exp19_gt_four : (4:ℝ)<Real.exp (19/10) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤19/10) 3
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem cutoffLarge_step (q : ℕ) (hq : 11≤q)
    (hstart : (cutoffRHS q (2*q):ℝ)<Real.exp (cutoffExponent q (2*q):ℝ)) :
    (cutoffRHS (q+1) (2*(q+1)):ℝ)<Real.exp (cutoffExponent (q+1) (2*(q+1)):ℝ) := by
  have hq' : 0<q := by omega
  have hR : (cutoffRHS (q+1) (2*(q+1)):ℝ)≤4*(cutoffRHS q (2*q):ℝ) := by
    rw [cutoffRHS_twice _ (by omega),cutoffRHS_twice _ hq']
    have hz := lateZ_step q hq'
    have hz' : (lateZ (q+1):ℝ)≤4*(lateZ q:ℝ) := by exact_mod_cast hz
    linarith only [hz']
  let e₁ : ℝ := cutoffExponent (q+1) (2*(q+1))
  let e₀ : ℝ := cutoffExponent q (2*q)
  have he : (19/10:ℝ)<e₁-e₀ := by
    have h := (Rat.cast_lt (K:=ℝ)).mpr (cutoffExponent_step q hq)
    simpa only [e₁,e₀,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat] using h
  have hex := endpoint_exp19_gt_four.trans_le (Real.exp_le_exp.mpr he.le)
  calc
    _ ≤ 4*(cutoffRHS q (2*q):ℝ) := hR
    _ < 4*Real.exp e₀ := mul_lt_mul_of_pos_left hstart (by positivity)
    _ < Real.exp (e₁-e₀)*Real.exp e₀ := mul_lt_mul_of_pos_right hex (Real.exp_pos _)
    _ = Real.exp e₁ := by rw [← Real.exp_add]; congr 1; ring

theorem cutoffLarge_base (q : ℕ) (hq : 11≤q) :
    (cutoffRHS q (2*q):ℝ)<Real.exp (cutoffExponent q (2*q):ℝ) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases h : q=11
    · subst q
      exact cutoff_exp_strict 11 22 (by decide +kernel)
    · have hp : 11≤q-1 := by omega
      have hh := ih (q-1) (by omega) hp
      simpa only [Nat.sub_add_cancel (by omega : 1≤q)] using cutoffLarge_step (q-1) hp hh

/-- Exact slope at the starting length 2q. -/
theorem cutoffLarge_slope (q : ℕ) (hq : 11≤q) :
    (1:ℚ)/((2*q:ℕ):ℚ)≤cutoffSlope q := by
  have hq' : (11:ℚ)≤(q:ℚ) := by exact_mod_cast hq
  have hpos : (0:ℚ)<(q:ℚ) := by linarith
  unfold cutoffSlope
  push_cast
  apply (div_le_iff₀ (by positivity : 0<(2:ℚ)*(q:ℚ))).mpr
  field_simp [hpos.ne']
  nlinarith only [hq',sq_nonneg ((q:ℚ)-11)]

/-- All q≥11 and L≥2q satisfy the strict scalar inequality. -/
theorem cutoffLarge_exp_strict (q L : ℕ) (hq : 11≤q) (hL : 2*q≤L) :
    (cutoffRHS q L:ℝ)<Real.exp (cutoffExponent q L:ℝ) :=
  cutoffExp_propagate q (2*q) L (by omega) (by omega) hL
    (cutoffLarge_slope q hq) (cutoffLarge_base q hq)

/-- Convert the strict scalar inequality to the contradiction with
the reciprocal (L1) form. -/
theorem cutoffLarge_contradicts_L1 (q L : ℕ) (hq : 11≤q) (hL : 2*q≤L)
    (hL1 : (1:ℝ)/(cutoffRHS q L:ℝ)≤Real.exp (-(cutoffExponent q L:ℝ))) : False := by
  have hp := cutoffRHS_pos (show 0<q by omega) (show 0<L by omega)
  have hn := one_div_lt_one_div_of_lt hp (cutoffLarge_exp_strict q L hq hL)
  rw [Real.exp_neg] at hL1
  exact (not_le_of_gt (by simpa only [one_div] using hn)) hL1

/-- Actual normalized-map lower endpoint is impossible in the long
cutoff range, either q≥11, L≥2q, or one of the checked fixed-q
cutoffs at or below L. The intermediate finite interpolation range
and the nearer-slope long range are not included. -/
theorem actualRatFunc_lowerEndpoint_longCutoff {K : Type*} [Field K] [CharZero K]
    [DecidableEq K] [IsAlgClosed K]
    (F G : RatFunc K) (L q : ℕ) (hq : 3≤q) (hL : 0<L)
    (hcut : (11≤q ∧ 2*q≤L) ∨ ∃ L₀,(q,L₀)∈cutoffRows ∧ L₀≤L)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=K) (L+1), a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=K) q, a∈(G.num-C i*G.denom).roots)
    (hend : (L+1)*F.num.natDegree=q*G.num.natDegree+F.num.natDegree) : False := by
  obtain ⟨d⟩ := actualEndpointGridData F G L q (by omega)
    hFroots hGroots hF hG hmode hshare hend
  have heq : L*F.num.natDegree=q*G.num.natDegree := by
    rw [Nat.add_mul,one_mul] at hend
    omega
  have hL1 := endpointGrid_L1 d hq hL (by omega : 0<F.num.natDegree)
    (by omega : 0<G.num.natDegree) heq
  rcases hcut with ⟨hq',hL'⟩|⟨L₀,hrow,hL₀⟩
  · exact cutoffLarge_contradicts_L1 q L hq' hL' hL1
  · exact fixedCutoff_contradicts_L1 q L₀ L hrow hL₀ hL1

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointLog_ratio
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointRatioProduct_eq
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointRatioProduct_exp
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointRatio_exp
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointGrid_L1
#print axioms Conjectures.Erdos.P931.LowerEndpoint.cutoffExp_propagate
#print axioms Conjectures.Erdos.P931.LowerEndpoint.lateZ_step
#print axioms Conjectures.Erdos.P931.LowerEndpoint.cutoffExponent_step
#print axioms Conjectures.Erdos.P931.LowerEndpoint.cutoffLarge_exp_strict
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualRatFunc_lowerEndpoint_longCutoff
