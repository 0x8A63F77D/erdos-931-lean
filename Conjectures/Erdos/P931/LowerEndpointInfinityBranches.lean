module
public import Conjectures.Erdos.P931.LowerEndpointInfinityScaled

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

variable {D : ℕ} [NeZero D] [Fintype (rootsOfUnity D ℂ)]

/-- All D leading phases lift to actual roots of G∞−1. The lifts,
labelled by the roots of unity, exhaust the multiset of roots. -/
theorem infinity_complete_branches (g : ℂ[X]) (hd : g.natDegree=D) :
    ∃ lam : ℂ, lam≠0 ∧
      ∃ lift : rootsOfUnity D ℂ→PowerSeries ℂ,
        (∀ a, PowerSeries.constantCoeff (lift a)=lam*((a:ℂˣ):ℂ)) ∧
        (∀ a,(infinityEquation g).IsRoot (lift a)) ∧
        (infinityEquation g).roots=(Finset.univ : Finset (rootsOfUnity D ℂ)).val.map lift ∧
        (infinityEquation g).Splits := by
  classical
  have hD : 0<D := NeZero.pos _
  have hg : 0<g.natDegree := hd.symm ▸ hD
  have hc : g.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr (by intro h; rw [h,natDegree_zero] at hg; omega)
  obtain ⟨lam,hlam⟩ := IsAlgClosed.exists_pow_nat_eq g.leadingCoeff⁻¹ hD
  have hlamne : lam≠0 := by
    intro h
    rw [h,zero_pow (NeZero.ne D)] at hlam
    exact (inv_ne_zero hc) hlam.symm
  have hphase (a : rootsOfUnity D ℂ) : ((a:ℂˣ):ℂ)^D=1 := by
    have h : (a:ℂˣ)^D=1 := (mem_rootsOfUnity _ _).mp a.property
    simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg (fun x : ℂˣ => (x:ℂ)) h
  have hroot (a : rootsOfUnity D ℂ) :
      g.leadingCoeff * (lam*((a:ℂˣ):ℂ))^g.natDegree=1 := by
    rw [hd,mul_pow,hlam,hphase,mul_one,mul_inv_cancel₀ hc]
  choose lift hlc hlr using fun a : rootsOfUnity D ℂ => infinity_branch_lifts g hg _ (hroot a)
  have hinj : Function.Injective lift := by
    intro a b hab
    apply rootsOfUnity.coe_injective
    apply mul_left_cancel₀ hlamne
    have e := congrArg PowerSeries.constantCoeff hab
    rwa [hlc,hlc] at e
  let s : Finset (rootsOfUnity D ℂ) := Finset.univ
  let p := infinityEquation g
  have hpdeg : p.natDegree=D := (infinityEquation_degree g).trans hd
  have hpne : p≠0 := by intro h; rw [h,natDegree_zero] at hpdeg; omega
  have hsnd : (s.val.map lift).Nodup := s.nodup.map hinj
  have hle : s.val.map lift≤p.roots := by
    apply Multiset.le_iff_count.mpr
    intro α
    by_cases hα : α∈s.val.map lift
    · obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hα
      have hgroot := (mem_roots hpne).mpr (hlr a)
      have hpCount := Multiset.count_pos.mpr hgroot
      have hlCount := Multiset.nodup_iff_count_le_one.mp hsnd (lift a)
      omega
    · rw [Multiset.count_eq_zero.mpr hα]
      omega
  have hmcard : (s.val.map lift).card=D := by
    rw [Multiset.card_map]
    change s.card=D
    rw [show s.card=Fintype.card (rootsOfUnity D ℂ) by simp [s],
      ← Nat.card_eq_fintype_card,Complex.card_rootsOfUnity]
  have heq : s.val.map lift=p.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [hmcard,← hpdeg]; exact card_roots' _)
  exact ⟨lam,hlamne,lift,hlc,hlr,heq.symm,
    splits_iff_card_roots.mpr (by rw [← heq,hmcard,hpdeg])⟩

/-- The leading coefficient of the scaled value of f along a lifted
phase is exactly lc(f) times the phase to deg(f). -/
theorem infinity_scaled_value_constant (f : ℂ[X]) (hf : f≠0) (α : PowerSeries ℂ) :
    PowerSeries.constantCoeff ((infinityScaled f).eval α)=
      f.leadingCoeff * (PowerSeries.constantCoeff α)^f.natDegree := by
  rw [← eval_map_apply (f:=PowerSeries.constantCoeff (R:=ℂ)),infinityScaled_reduction _ hf]
  simp

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.infinity_complete_branches
#print axioms Conjectures.Erdos.P931.LowerEndpoint.infinity_scaled_value_constant
