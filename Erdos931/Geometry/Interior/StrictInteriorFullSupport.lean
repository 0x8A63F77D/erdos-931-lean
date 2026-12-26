module
public import Erdos931.Geometry.Interior.StrictInteriorTwistedDegree

/-!
# One actual row on the entire active support
A finite set of nonzero linear coordinate functions over an infinite
coefficient field admits a simultaneous nonzero value. Applying this
to the true twisted AP row evaluation converts translation stability
into full active-support rank, with no choice of arbitrary rational
linear combinations to evaluate on the curve.
-/
public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators

variable {K L W κ : Type*} [Field K] [Infinite K] [Field L] [AddCommGroup W] [Module K W]

theorem strictRows_all_active (ιK : K→+*L) (eval : W→κ→L)
    (hadd : ∀ p q i,eval (p+q) i=eval p i+eval q i)
    (hsmul : ∀ c p i,eval (c•p) i=ιK c*eval p i)
    (S : Finset κ) (hS : ∀ i∈S,∃ p,eval p i≠0) : ∃ p,∀ i∈S,eval p i≠0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨p,hp⟩ := ih (fun j hj=>hS j (Finset.mem_insert_of_mem hj))
    obtain ⟨q,hq⟩ := hS i (Finset.mem_insert_self i S)
    let bad (j : κ) : K := if h : ∃ c : K,eval (p+c•q) j=0 then Classical.choose h else 0
    obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset ((insert i S).image bad)
    refine ⟨p+c•q,?_⟩
    intro j hj hzero
    by_cases hqj : eval q j=0
    · have hji : j≠i := by intro he; exact hq (he ▸ hqj)
      have hmem := Finset.mem_of_mem_insert_of_ne hj hji
      rw [hadd,hsmul,hqj,mul_zero,add_zero] at hzero
      exact hp j hmem hzero
    · have he : ∃ c : K,eval (p+c•q) j=0 := ⟨c,hzero⟩
      have hb : eval (p+(bad j)•q) j=0 := by
        dsimp only [bad]
        rw [dite_eq_left he]
        exact Classical.choose_spec he
      rw [hadd,hsmul] at hb hzero
      have ee : ιK c*eval q j=ιK (bad j)*eval q j :=
        add_left_cancel (hzero.trans hb.symm)
      have e : c=bad j := ιK.injective (mul_right_cancel₀ hqj ee)
      exact hc (Finset.mem_image.mpr ⟨j,hj,e.symm⟩)

section
variable {K : Type*} [Field K] {n m : ℕ}

/-- Base constants in K(Y)(X). -/
@[expose] def strictOuterConst : K→+*RatFunc (RatFunc K) :=
  (algebraMap (RatFunc K) (RatFunc (RatFunc K))).comp (algebraMap K (RatFunc K))

theorem strictOuterEmbed_const (c : K) : strictOuterEmbed (C c)=strictOuterConst c := by
  change algebraMap (RatFunc K)[X] (RatFunc (RatFunc K))
    ((C c).map (algebraMap K (RatFunc K)))=
    algebraMap (RatFunc K) (RatFunc (RatFunc K)) (algebraMap K (RatFunc K) c)
  rw [Polynomial.map_C]
  exact (IsScalarTower.algebraMap_apply (RatFunc K) (RatFunc K)[X] (RatFunc (RatFunc K)) _).symm

theorem strictTwistedRow_add (H : K[X]) (p q : StrictShiftIndex n m→K[X]) (s : Fin (n+1)) :
    strictTwistedRow H (p+q) s=strictTwistedRow H p s+strictTwistedRow H q s := by
  simp only [strictTwistedRow,Pi.add_apply,mul_add,map_add,add_mul,Finset.sum_add_distrib]

theorem strictTwistedRow_smul (H : K[X]) (c : K) (p : StrictShiftIndex n m→K[X])
    (s : Fin (n+1)) :
    strictTwistedRow H (c•p) s=strictOuterConst c*strictTwistedRow H p s := by
  unfold strictTwistedRow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Pi.smul_apply,smul_eq_C_mul,mul_left_comm (H^s.val) (C c),map_mul,strictOuterEmbed_const]
  ring

variable [CharZero K]

/-- All active coordinates really come from individual polynomial
kernel rows. They form a finite set of size at most n+1. -/
@[expose] def strictTwistedActive (H : K[X]) (N : Submodule K (StrictShiftIndex n m→K[X])) :
    Finset (Fin (n+1)) := by
  classical
  exact Finset.univ.filter fun s=>∃ p : N,strictTwistedRow H p.val s≠0

omit [CharZero K] in
theorem strictTwistedActive_mem (H : K[X]) (N : Submodule K (StrictShiftIndex n m→K[X]))
    (s : Fin (n+1)) : s∈strictTwistedActive H N↔∃ p : N,strictTwistedRow H p.val s≠0 := by
  classical
  simp [strictTwistedActive]

/-- A single actual polynomial row realizes all active coordinates. -/
theorem strictTwistedActive_row (H : K[X]) (N : Submodule K (StrictShiftIndex n m→K[X])) :
    ∃ p : N,∀ s∈strictTwistedActive H N,strictTwistedRow H p.val s≠0 := by
  classical
  let _ : Infinite K := Infinite.of_injective (fun n : ℕ=>(n:K)) Nat.cast_injective
  apply strictRows_all_active (strictOuterConst (K:=K)) (fun p : N=>strictTwistedRow H p.val)
    (fun p q i=>strictTwistedRow_add H p.val q.val i)
    (fun c p i=>strictTwistedRow_smul H c p.val i)
  intro s hs
  exact (strictTwistedActive_mem H N s).mp hs

/-- Complete stable-to-full-active-rank implication for the actual
grouped AP kernel. This discharges the distinct-degree nonstability
argument once the separate degree/curve exclusion rules out full
active-support rank. -/
theorem strictTwistedSpan_stable_active_rank (k : ℕ) (hk : 0<k) (h : K) (hh : h≠0)
    (N : Submodule K (StrictShiftIndex n m→K[X]))
    (hdeg : ∀ p : N,∀ i,(p.val i).natDegree<k)
    (hstab : strictSigmaSpace (strictRatShiftEquiv (algebraMap K (RatFunc K) h))
      (strictTwistedSpan (strictAPRootPoly k) N)=strictTwistedSpan (strictAPRootPoly k) N) :
    (strictTwistedActive (strictAPRootPoly k) N).card≤
      Module.finrank (RatFunc (RatFunc K)) (strictTwistedSpan (strictAPRootPoly k) N) := by
  obtain ⟨p,hp⟩ := strictTwistedActive_row (strictAPRootPoly k) N
  exact strictTwistedSpan_stable_support_rank k hk h hh N hstab p (hdeg p) _ hp

theorem strictTwistedSpan_nonstable_of_rank_lt_active (k : ℕ) (hk : 0<k)
    (h : K) (hh : h≠0) (N : Submodule K (StrictShiftIndex n m→K[X]))
    (hdeg : ∀ p : N,∀ i,(p.val i).natDegree<k)
    (hrank : Module.finrank (RatFunc (RatFunc K)) (strictTwistedSpan (strictAPRootPoly k) N) <
      (strictTwistedActive (strictAPRootPoly k) N).card) :
    strictSigmaSpace (strictRatShiftEquiv (algebraMap K (RatFunc K) h))
      (strictTwistedSpan (strictAPRootPoly k) N)≠strictTwistedSpan (strictAPRootPoly k) N := by
  intro hstable
  exact (not_le_of_gt hrank) (strictTwistedSpan_stable_active_rank k hk h hh N hdeg hstable)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictRows_all_active
#print axioms Conjectures.Erdos.P931.strictOuterEmbed_const
#print axioms Conjectures.Erdos.P931.strictTwistedRow_add
#print axioms Conjectures.Erdos.P931.strictTwistedRow_smul
#print axioms Conjectures.Erdos.P931.strictTwistedActive_row
#print axioms Conjectures.Erdos.P931.strictTwistedSpan_stable_active_rank
#print axioms Conjectures.Erdos.P931.strictTwistedSpan_nonstable_of_rank_lt_active
