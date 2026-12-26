module
public import Erdos931.Geometry.Interior.StrictInteriorCubicVanishing
public import Erdos931.Geometry.Interior.StrictInteriorFullRankBound

@[expose] public section

/-!
# Exact integer degree caps in the cubic length-cutoff kernel
No rational rounding is assumed: u is allowed exactly when u M is
strictly below the integral numerator of the weight budget.
-/
namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
open scoped BigOperators
noncomputable section

/-- Integral numerator of T_s - z v in the cubic kernel. -/
def strictCubicNumerator (k l M D : ℕ) {m : ℕ} (i : StrictShiftIndex 3 m) : ℤ :=
  (2*(k:ℤ)-3)*M-(l:ℤ)*D-(i.2.val:ℤ)*D-
    (i.1.val:ℤ)*(((k:ℤ)-1)*M-((l:ℤ)-1)*D)

def strictCubicCap (k l M D : ℕ) {m : ℕ} (i : StrictShiftIndex 3 m) : ℕ :=
  Int.toNat ((strictCubicNumerator k l M D i-1)/(M:ℤ)+1)

/-- Exact rounding of the strict weight cap, including empty columns. -/
theorem strictCubicCap_iff (k l M D : ℕ) (hM : 0<M) {m : ℕ}
    (i : StrictShiftIndex 3 m) (u : ℕ) :
    u<strictCubicCap k l M D i ↔ (u:ℤ)*(M:ℤ)<strictCubicNumerator k l M D i := by
  unfold strictCubicCap
  rw [Int.lt_toNat,Int.lt_add_one_iff,Int.le_ediv_iff_mul_le (by exact_mod_cast hM)]
  constructor <;> omega

/-- The entire strict cubic column range lies below early X-degree k.
This follows from the strict interior window, not a length bound. -/
theorem strictCubicNumerator_lt (k l M D : ℕ) (hM : 0<M) (hD : 0<D)
    (hlo : ((k:ℤ)-1)*(M:ℤ)<(l:ℤ)*D)
    (hhi : ((l:ℤ)-1)*(D:ℤ)<(k:ℤ)*M)
    {m : ℕ} (i : StrictShiftIndex 3 m) :
    strictCubicNumerator k l M D i<(k:ℤ)*M := by
  rcases i with ⟨s,v⟩
  have hM' : (0:ℤ)<M := by exact_mod_cast hM
  have hD' : (0:ℤ)<D := by exact_mod_cast hD
  have hVD : (0:ℤ)≤(v.val:ℤ)*(D:ℤ) := by positivity
  fin_cases s <;> norm_num [strictCubicNumerator] <;> nlinarith only [hlo,hhi,hM',hD',hVD]

theorem strictCubicCap_le (k l M D : ℕ) (hM : 0<M) (hD : 0<D)
    (hlo : ((k:ℤ)-1)*(M:ℤ)<(l:ℤ)*D)
    (hhi : ((l:ℤ)-1)*(D:ℤ)<(k:ℤ)*M)
    {m : ℕ} (i : StrictShiftIndex 3 m) :
    strictCubicCap k l M D i≤k := by
  by_contra! h
  have he := (strictCubicCap_iff k l M D hM i k).mp h
  have hh := strictCubicNumerator_lt k l M D hM hD hlo hhi i
  omega

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

abbrev strictCubicSpace (k l M D j : ℕ) : Submodule K (StrictShiftIndex 3 (l-2)→K[X]) :=
  strictAPKernel k l (fun i=>strictCubicCap k l M D i-j)

omit [CharZero K] in
/-- Each actual nonzero coefficient in the space obeys the strict
divisor weight budget. -/
theorem strictCubicSpace_weights (k l M D j : ℕ) (hM : 0<M)
    (p : strictCubicSpace (K:=K) k l M D j) :
    strictKernelWeights k l M D 1 1 (strictRowColumnSet p.val) strictRowCol := by
  intro a ha
  obtain ⟨i,u⟩ := a
  have hne := (strictRowColumnSet_mem p.val i u).mp ha
  have hh : u<strictCubicCap k l M D i-j := by
    by_contra! hn
    exact hne (p.property.1 i u hn)
  have hu : u<strictCubicCap k l M D i := by omega
  have he := (strictCubicCap_iff k l M D hM i u).mp hu
  unfold weight strictRowCol
  dsimp only
  unfold strictCubicNumerator at he
  norm_num at he ⊢
  linarith only [he]

omit [CharZero K] in
theorem strictCubicSpace_degree (k l M D j : ℕ) (hk : 0<k) (hM : 0<M) (hD : 0<D)
    (hlo : ((k:ℤ)-1)*(M:ℤ)<(l:ℤ)*D)
    (hhi : ((l:ℤ)-1)*(D:ℤ)<(k:ℤ)*M)
    (p : strictCubicSpace (K:=K) k l M D j) (i : StrictShiftIndex 3 (l-2)) :
    (p.val i).natDegree<k := by
  by_cases hz : p.val i=0
  · rw [hz,natDegree_zero]
    exact hk
  · have hh : (p.val i).natDegree<strictCubicCap k l M D i-j := by
      by_contra! hn
      have he := p.property.1 i (p.val i).natDegree hn
      rw [coeff_natDegree,leadingCoeff_eq_zero] at he
      exact hz he
    have hcap := strictCubicCap_le k l M D hM hD hlo hhi i
    omega

variable [IsAlgClosed K]

/-- The genuine actual cubic space for the strict weights vanishes on
the true primitive map with the actual logarithmic derivative ratio. -/
theorem strictCubicSpace_vanishes (k l j : ℕ) (F G : InfinityPoleMap K)
    (hp : F.poles=G.poles)
    (hj : (exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a) :
    ∀ p : strictCubicSpace (K:=K) k l F.M G.M j,∑ s : Fin 4,
      strictBivEval F.map G.map (strictRowBivPoly p.val s)*
        (strictAPRationalRatio k l F.map G.map)^s.val=0 :=
  strictAPKernel_cubic_vanishes k l (l-2) F G hp hj hinf hfin _
    (fun p=>strictCubicSpace_weights k l F.M G.M j F.M_pos p)

/-- For the actual cubic space, nonempty support and the large early
degree force a strict support rank deficit. The degree hypothesis
will be supplied by the separate small-prime exclusion. -/
theorem strictCubicSpace_rank_deficit (k l j : ℕ) (F G : InfinityPoleMap K)
    (hp : F.poles=G.poles)
    (hj : (exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (hlarge : 4*(l-3)<F.M)
    (hS : (strictTwistedActive (strictAPRootPoly k)
      (strictCubicSpace (K:=K) k l F.M G.M j)).Nonempty) :
    Module.finrank (RatFunc (RatFunc K)) (strictTwistedSpan (strictAPRootPoly k)
      (strictCubicSpace (K:=K) k l F.M G.M j)) <
      (strictTwistedActive (strictAPRootPoly k)
        (strictCubicSpace (K:=K) k l F.M G.M j)).card := by
  by_contra! hrank
  have hF : ¬∃ c : K,F.map=RatFunc.C c := by
    rintro ⟨c,hc⟩
    have he := F.degree_lt
    simp [hc] at he
  have hd := strictTwistedSpan_fullRank_degree_bound F.map G.map
    (strictAPRationalRatio k l F.map G.map) hF hgen
    (strictAPRationalRatio_nonzero k l F G) (strictAPRootPoly k)
    (strictAPRootPoly_monic (K:=K) k).ne_zero
    (strictCubicSpace (K:=K) k l F.M G.M j) hS hrank
    (strictCubicSpace_vanishes k l j F G hp hj hinf hfin)
  change max F.M F.Q≤4*((l-2)-1) at hd
  have hlt := (le_max_left F.M F.Q).trans hd
  omega

/-- Genuine nonstability of every actual nonzero cubic space follows
from the strict degree windows and the small-degree obstruction,
not from an independently postulated rank condition. -/
theorem strictCubicSpace_nonstable (k l j : ℕ) (F G : InfinityPoleMap K)
    (hk : 0<k)
    (hlo : ((k:ℤ)-1)*(F.M:ℤ)<(l:ℤ)*G.M)
    (hhi : ((l:ℤ)-1)*(G.M:ℤ)<(k:ℤ)*F.M)
    (hp : F.poles=G.poles)
    (hj : (exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (hlarge : 4*(l-3)<F.M)
    (hS : (strictTwistedActive (strictAPRootPoly k)
      (strictCubicSpace (K:=K) k l F.M G.M j)).Nonempty) :
    strictSigmaSpace (strictRatShiftEquiv (algebraMap K (RatFunc K) 2))
      (strictTwistedSpan (strictAPRootPoly k) (strictCubicSpace (K:=K) k l F.M G.M j))≠
      strictTwistedSpan (strictAPRootPoly k) (strictCubicSpace (K:=K) k l F.M G.M j) :=
  strictTwistedSpan_nonstable_of_rank_lt_active k hk 2 (by norm_num) _
    (strictCubicSpace_degree k l F.M G.M j hk F.M_pos G.M_pos hlo hhi)
    (strictCubicSpace_rank_deficit k l j F G hp hj hinf hfin hgen hlarge hS)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictCubicCap_iff
#print axioms Conjectures.Erdos.P931.strictCubicNumerator_lt
#print axioms Conjectures.Erdos.P931.strictCubicCap_le
#print axioms Conjectures.Erdos.P931.strictCubicSpace_weights
#print axioms Conjectures.Erdos.P931.strictCubicSpace_degree
#print axioms Conjectures.Erdos.P931.strictCubicSpace_vanishes
#print axioms Conjectures.Erdos.P931.strictCubicSpace_rank_deficit
#print axioms Conjectures.Erdos.P931.strictCubicSpace_nonstable
