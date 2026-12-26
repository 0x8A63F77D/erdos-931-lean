module
public import Erdos931.Geometry.Interior.StrictInteriorCoordinateProjection
public import Erdos931.Geometry.Interior.StrictInteriorBivRows

/-! Grouping m late-variable coefficients per row coordinate loses
at most a factor m in rational rank. The comparison uses a real
coordinate projection on the grouped rational span, clears the
early-variable denominators, and uses faithful bivariate evaluation
rather than asserting rank compatibility under scalar extension. -/
public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K] {n m : ℕ}

theorem strictRowBivPoly_coeff (p : StrictShiftIndex n m→K[X])
    (s : Fin (n+1)) (v : Fin m) : (strictRowBivPoly p s).coeff v.val=p (s,v) := by
  unfold strictRowBivPoly
  rw [finsetSum_coeff,Finset.sum_eq_single v]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow]
    split
    · exfalso
      apply hj
      exact Fin.ext (by omega)
    · rfl
  · simp

theorem strictTwistedRow_injective (H : K[X]) (hH : H≠0)
    (p : StrictShiftIndex n m→K[X]) (hz : strictTwistedRow H p=0) : p=0 := by
  funext i
  obtain ⟨s,v⟩ := i
  have he := congrFun hz s
  rw [strictTwistedRow_eq_biv] at he
  have hn : strictOuterEmbed H≠0 := (map_ne_zero_iff _ strictOuterEmbed_injective).mpr hH
  have hP := (map_eq_zero_iff _ strictBivEmbed_injective).mp
    ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hn))
  have hh := congrArg (fun q : K[X][X]=>q.coeff v.val) hP
  rwa [strictRowBivPoly_coeff,coeff_zero] at hh

/-- Polynomial scalars in X enter the grouped rational span as
their actual embedded scalars. -/
theorem strictTwistedRow_poly_sum {ι : Type*} [Fintype ι]
    (H : K[X]) (p : ι→StrictShiftIndex n m→K[X]) (b : ι→K[X]) :
    strictTwistedRow H (fun i=>∑ j,b j*p j i)=
      ∑ j,strictOuterEmbed (b j) • strictTwistedRow H (p j) := by
  classical
  funext s
  simp only [strictTwistedRow,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro v _
  simp only [map_mul]
  ring

/-- The exact grouped-to-expanded rational dimension inequality. -/
theorem strictRows_grouped_rank_bound (H : K[X]) (hH : H≠0)
    (N : Submodule K (StrictShiftIndex n m→K[X])) :
    Module.finrank (RatFunc K) (strictRows_ratSpan N) ≤
      m * Module.finrank (RatFunc (RatFunc K)) (strictTwistedSpan H N) := by
  classical
  let U := strictRows_ratSpan N
  let V := strictTwistedSpan H N
  let d := Module.finrank (RatFunc K) U
  let r := Module.finrank (RatFunc (RatFunc K)) V
  obtain ⟨c,hc⟩ := strictRows_selectCoordinates V
  obtain ⟨b,hb,_,hLI⟩ := Submodule.exists_fun_fin_finrank_span_eq (RatFunc K)
    (Set.range fun p : N=>fun i=>algebraMap K[X] (RatFunc K) (p.val i))
  have hp (j : Fin d) : ∃ p : N,(fun i=>algebraMap K[X] (RatFunc K) (p.val i))=b j := hb j
  choose p hp' using hp
  have hli : LinearIndependent (RatFunc K)
      (fun j : Fin d=>fun i=>algebraMap K[X] (RatFunc K) ((p j).val i)) := by
    have he : (fun j : Fin d=>fun i=>algebraMap K[X] (RatFunc K) ((p j).val i))=b := funext hp'
    rwa [he]
  let projrow (j : Fin d) (i : Fin r × Fin m) :=
    algebraMap K[X] (RatFunc K) ((p j).val (c i.1,i.2))
  have hproj : LinearIndependent (RatFunc K) projrow := by
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    obtain ⟨Q,hQ,B,hB⟩ := strictRows_clearDenominator a
    let q (i : StrictShiftIndex n m) := ∑ j,B j*(p j).val i
    have he0 (i : Fin r) (v : Fin m) : q (c i,v)=0 := by
      apply RatFunc.algebraMap_injective (K:=K)
      unfold q
      rw [map_sum,map_zero]
      simp only [map_mul,hB,mul_assoc,← Finset.mul_sum]
      have he := congrFun ha (i,v)
      change (∑ j, a j • projrow j) (i,v)=0 at he
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,projrow] at he
      rw [he,mul_zero]
    have hq : strictTwistedRow H q∈V := by
      change strictTwistedRow H (fun i=>∑ j,B j*(p j).val i)∈V
      rw [strictTwistedRow_poly_sum]
      apply Submodule.sum_mem
      intro j _
      exact V.smul_mem _ (Submodule.subset_span ⟨p j,rfl⟩)
    have hq0 : strictTwistedRow H q=0 := by
      apply hc _ hq
      intro i
      unfold strictTwistedRow
      apply Finset.sum_eq_zero
      intro v _
      rw [he0 i v,mul_zero,map_zero,zero_mul]
    have hzero := strictTwistedRow_injective H hH q hq0
    rw [Fintype.linearIndependent_iff] at hli
    apply hli a _ j
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    apply mul_left_cancel₀ (RatFunc.algebraMap_ne_zero hQ)
    rw [mul_zero,Finset.mul_sum]
    simp only [← mul_assoc,← hB,← map_mul,← map_sum]
    have hz := congrFun hzero i
    change (algebraMap K[X] (RatFunc K)) (q i)=0
    rw [hz]; simp
  have hdim := hproj.fintype_card_le_finrank
  simpa only [d,r,Fintype.card_fin,Module.finrank_pi,Fintype.card_prod,Nat.mul_comm] using hdim

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictRowBivPoly_coeff
#print axioms Conjectures.Erdos.P931.strictTwistedRow_injective
#print axioms Conjectures.Erdos.P931.strictTwistedRow_poly_sum
#print axioms Conjectures.Erdos.P931.strictRows_grouped_rank_bound
