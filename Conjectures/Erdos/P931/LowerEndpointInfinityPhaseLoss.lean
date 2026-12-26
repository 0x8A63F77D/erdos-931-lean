module
public import Conjectures.Erdos.P931.LowerEndpointInfinityBranches

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

variable {r : ℕ} [Fintype (rootsOfUnity (4*r) ℂ)]

/-- In each leading phase row there are exactly r-1 off-diagonal
cancellations, converted to divisibility of the scaled product. -/
theorem infinity_phase_product_dvd (hr : 0<r) (f : ℂ[X]) (hf : f.natDegree=3*r)
    (lam : ℂ) (lift : rootsOfUnity (4*r) ℂ→PowerSeries ℂ)
    (hlc : ∀ a, PowerSeries.constantCoeff (lift a)=lam*((a:ℂˣ):ℂ)) :
    (PowerSeries.X : PowerSeries ℂ)^(4*r*(r-1)) ∣
      ∏ a : rootsOfUnity (4*r) ℂ, ∏ b ∈ Finset.univ.erase a,
      ((infinityScaled f).eval (lift a)-(infinityScaled f).eval (lift b)) := by
  classical
  let : NeZero (4*r) := ⟨by omega⟩
  have hfne : f≠0 := by intro h; rw [h,natDegree_zero] at hf; omega
  let val := fun a : rootsOfUnity (4*r) ℂ => (infinityScaled f).eval (lift a)
  have hrow (a : rootsOfUnity (4*r) ℂ) :
      PowerSeries.X^(r-1) ∣ ∏ b∈Finset.univ.erase a, (val a-val b) := by
    let t := (Finset.univ : Finset (rootsOfUnity (4*r) ℂ)).filter
      (fun b : rootsOfUnity (4*r) ℂ => (b:ℂˣ)^(3*r)=(a:ℂˣ)^(3*r))
    have ha : a∈t := by simp [t]
    let : Fintype (fivePhaseClass r a) := Fintype.ofFinite _
    have hcard : t.card=r := by
      change (Finset.univ.filter (fun b : rootsOfUnity (4*r) ℂ => (b:ℂˣ)^(3*r)=(a:ℂˣ)^(3*r))).card=r
      rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card]
      exact fivePhaseClass_card r hr a
    have hdvd (b : rootsOfUnity (4*r) ℂ) (hb : b∈t.erase a) :
        PowerSeries.X ∣ val a-val b := by
      rw [PowerSeries.X_dvd_iff,map_sub,sub_eq_zero]
      have hp := (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2
      have hp' : (((b:ℂˣ):ℂ)^(3*r))=(((a:ℂˣ):ℂ)^(3*r)) := by
        simpa only [Units.val_pow_eq_pow_val] using congrArg (fun x : ℂˣ => (x:ℂ)) hp
      dsimp only [val]
      simp_rw [infinity_scaled_value_constant f hfne,hlc,hf,mul_pow,hp']
    have hp := Finset.prod_dvd_prod_of_dvd (s:=t.erase a) (fun _ => (PowerSeries.X : PowerSeries ℂ))
      (fun b => val a-val b) hdvd
    rw [Finset.prod_const,Finset.card_erase_of_mem ha,hcard] at hp
    exact hp.trans (Finset.prod_dvd_prod_of_subset _ _ _ (by intro b hb; simp only [Finset.mem_erase,Finset.mem_univ,and_true]; exact (Finset.mem_erase.mp hb).1))
  have hp := Finset.prod_dvd_prod_of_dvd
    (s:=(Finset.univ : Finset (rootsOfUnity (4*r) ℂ)))
    (fun _ => (PowerSeries.X : PowerSeries ℂ)^(r-1))
    (fun a => ∏ b∈Finset.univ.erase a,(val a-val b)) (fun a _=>hrow a)
  rw [Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card,Complex.card_rootsOfUnity,
    ← pow_mul,mul_comm (r-1)] at hp
  exact hp

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.infinity_phase_product_dvd
