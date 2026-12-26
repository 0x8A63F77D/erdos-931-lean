module
public import Conjectures.Erdos.P931.LowerEndpointInfinityBranches
public import Conjectures.Erdos.P931.LowerEndpointLabelledDiscriminant

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators
variable {E : Type*} [Field E] [Algebra ℂ E]

/-- Evaluate a cleared scaling identity in any field receiving the
power-series ring. This realizes t=v/u using a genuine field quotient. -/
theorem infinity_scaled_eval_embedding
    (i : PowerSeries ℂ→ₐ[ℂ] E) (f : ℂ[X]) (z a : PowerSeries ℂ) (hz : i z≠0) :
    i (((f.map PowerSeries.C).scaleRoots z).eval a) =
      (i z)^f.natDegree * Polynomial.aeval (i a / i z) f := by
  have h := scaleRoots_eval₂_mul (p:=f.map PowerSeries.C) i.toRingHom (i a/i z) z
  have hz' : i.toRingHom z*(i a/i z)=i.toRingHom a := by
    change i z * (i a / i z)=i a
    rw [mul_comm,div_mul_cancel₀ _ hz]
  rw [hz',eval₂_at_apply,natDegree_map_eq_of_injective PowerSeries.C_injective,eval₂_map] at h
  have hi : i.toRingHom.comp PowerSeries.C = algebraMap ℂ E := by ext a; exact i.commutes a
  rw [hi,← aeval_def] at h
  exact h

variable {D : ℕ} [NeZero D] [Fintype (rootsOfUnity D ℂ)]

/-- In the embedding field the unscaled G-fibre over u^{-D} consists
of exactly the D labelled power-series roots divided by u. -/
theorem infinity_actual_fibre_roots
    (i : PowerSeries ℂ→ₐ[ℂ] E) (hinj : Function.Injective i)
    (g : ℂ[X]) (hd : g.natDegree=D) (lam : ℂ) (hlam : lam≠0)
    (lift : rootsOfUnity D ℂ→PowerSeries ℂ)
    (hlc : ∀ a, PowerSeries.constantCoeff (lift a)=lam*((a:ℂˣ):ℂ))
    (hlr : ∀ a,(infinityEquation g).IsRoot (lift a)) :
    let x := i (PowerSeries.X : PowerSeries ℂ)
    ((g.map (algebraMap ℂ E)-C (x^D)⁻¹).roots)=
      (Finset.univ : Finset (rootsOfUnity D ℂ)).val.map (fun a=>i (lift a)/x) := by
  classical
  intro x
  have hx : x≠0 := by dsimp only [x]; simpa using hinj.ne PowerSeries.X_ne_zero
  let beta : rootsOfUnity D ℂ→E := fun a=>i (lift a)/x
  let p := g.map (algebraMap ℂ E)-C (x^D)⁻¹
  have hpdeg : p.natDegree=D := by simp [p,hd]
  have hpne : p≠0 := by intro h; rw [h,natDegree_zero] at hpdeg; exact NeZero.ne D hpdeg.symm
  have hroot (a : rootsOfUnity D ℂ) : p.IsRoot (beta a) := by
    have hv := hlr a
    change (infinityScaled g - C 1).eval (lift a)=0 at hv
    rw [eval_sub,eval_C,sub_eq_zero] at hv
    have e := infinity_scaled_eval_embedding i g PowerSeries.X (lift a) hx
    change i ((infinityScaled g).eval (lift a))=x^g.natDegree*Polynomial.aeval (beta a) g at e
    rw [hv,map_one,hd] at e
    change (g.map (algebraMap ℂ E)-C (x^D)⁻¹).eval (beta a)=0
    rw [eval_sub,eval_C,sub_eq_zero,eval_map,← aeval_def]
    apply mul_left_cancel₀ (pow_ne_zero D hx)
    rw [← e,mul_inv_cancel₀ (pow_ne_zero D hx)]
  have hbinj : Function.Injective beta := by
    intro a b h
    have h1 : i (lift a)=i (lift b) := by
      have e := congrArg (fun t : E=>t*x) h
      simpa only [beta,div_mul_cancel₀ _ hx] using e
    have h2 := congrArg PowerSeries.constantCoeff (hinj h1)
    rw [hlc,hlc] at h2
    exact rootsOfUnity.coe_injective (mul_left_cancel₀ hlam h2)
  let s : Finset (rootsOfUnity D ℂ) := Finset.univ
  have hsnd : (s.val.map beta).Nodup := s.nodup.map hbinj
  have hle : s.val.map beta≤p.roots := by
    apply Multiset.le_iff_count.mpr
    intro a
    by_cases ha : a∈s.val.map beta
    · obtain ⟨b,_,rfl⟩ := Multiset.mem_map.mp ha
      have hc := Multiset.count_pos.mpr ((mem_roots hpne).mpr (hroot b))
      have hl := Multiset.nodup_iff_count_le_one.mp hsnd (beta b)
      omega
    · rw [Multiset.count_eq_zero.mpr ha]; omega
  have hcard : (s.val.map beta).card=D := by
    rw [Multiset.card_map]; change s.card=D
    rw [show s.card=Fintype.card (rootsOfUnity D ℂ) by simp [s],
      ← Nat.card_eq_fintype_card,Complex.card_rootsOfUnity]
  exact (Multiset.eq_of_le_of_card_le hle (by rw [hcard,← hpdeg]; exact card_roots' _)).symm

omit [NeZero D] [Fintype (rootsOfUnity D ℂ)] in
/-- Reversing a polynomial's coefficients against u^D and evaluating
at 1 preserves its leading coefficient as the constant term. -/
theorem infinity_cleared_polynomial_constant (p : ℂ[X]) (hp : p≠0) (hD : 0<D) :
    PowerSeries.constantCoeff (((p.map PowerSeries.C).scaleRoots
      ((PowerSeries.X : PowerSeries ℂ)^D)).eval 1)=p.leadingCoeff := by
  rw [← eval_map_apply (f:=PowerSeries.constantCoeff (R:=ℂ)),map_scaleRoots]
  · simp [map_map,show (PowerSeries.constantCoeff (R:=ℂ)).comp PowerSeries.C=RingHom.id ℂ by ext; simp,
      zero_pow (Nat.ne_of_gt hD),scaleRoots_zero,Algebra.smul_def]
  · rw [leadingCoeff_map_of_injective PowerSeries.C_injective,PowerSeries.constantCoeff_C]
    exact leadingCoeff_ne_zero.mpr hp

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.infinity_scaled_eval_embedding
#print axioms Conjectures.Erdos.P931.LowerEndpoint.infinity_actual_fibre_roots
#print axioms Conjectures.Erdos.P931.LowerEndpoint.infinity_cleared_polynomial_constant
