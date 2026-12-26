module
public import Conjectures.Erdos.P931.LowerEndpointPrimitiveFiber
public import Mathlib.RingTheory.RootsOfUnity.Complex

public section
noncomputable section
namespace Conjectures.Erdos.P931.LowerEndpoint
open scoped BigOperators

/-- For the endpoint M=3r, D=4r, each D-th root of unity has exactly
r phase partners with the same M-th power. The partner-to-quotient
equivalence accounts for every cancelling pair, not just a lower bound. -/
abbrev fivePhaseClass (r : ℕ) (a : rootsOfUnity (4*r) ℂ) :=
  {b : rootsOfUnity (4*r) ℂ // (b:ℂˣ)^(3*r)=(a:ℂˣ)^(3*r)}

def fivePhaseClass_equiv (r : ℕ) (a : rootsOfUnity (4*r) ℂ) :
    fivePhaseClass r a ≃ rootsOfUnity r ℂ where
  toFun b := ⟨(b.val:ℂˣ)/(a:ℂˣ),by
    rw [mem_rootsOfUnity]
    have h3 : ((b.val:ℂˣ)/(a:ℂˣ))^(3*r)=1 := by
      rw [div_pow,b.property,div_self']
    have h4 : ((b.val:ℂˣ)/(a:ℂˣ))^(4*r)=1 := by
      rw [div_pow,(mem_rootsOfUnity _ _).mp b.val.property,
        (mem_rootsOfUnity _ _).mp a.property,div_one]
    have hh : ((b.val:ℂˣ)/(a:ℂˣ))^(3*r+r)=1 := by
      calc
        _ = ((b.val:ℂˣ)/(a:ℂˣ))^(4*r) := congrArg (fun n : ℕ => ((b.val:ℂˣ)/(a:ℂˣ))^n) (by omega)
        _ = 1 := h4
    rw [pow_add,h3,one_mul] at hh
    exact hh⟩
  invFun η := ⟨⟨(η:ℂˣ)*(a:ℂˣ),by
    have hη4 : (η:ℂˣ)^(4*r)=1 := by
      calc
        _ = (η:ℂˣ)^(r*4) := congrArg (fun n : ℕ => (η:ℂˣ)^n) (by omega)
        _ = 1 := by rw [pow_mul,(mem_rootsOfUnity _ _).mp η.property,one_pow]
    rw [mem_rootsOfUnity,mul_pow,hη4,(mem_rootsOfUnity _ _).mp a.property,one_mul]⟩,by
    change ((η:ℂˣ)*(a:ℂˣ))^(3*r)=(a:ℂˣ)^(3*r)
    have hη3 : (η:ℂˣ)^(3*r)=1 := by
      calc
        _ = (η:ℂˣ)^(r*3) := congrArg (fun n : ℕ => (η:ℂˣ)^n) (by omega)
        _ = 1 := by rw [pow_mul,(mem_rootsOfUnity _ _).mp η.property,one_pow]
    rw [mul_pow,hη3,one_mul]⟩
  left_inv b := by
    apply Subtype.ext
    apply Subtype.ext
    change ((b.val:ℂˣ)/(a:ℂˣ))*(a:ℂˣ)=(b.val:ℂˣ)
    exact div_mul_cancel _ _
  right_inv η := by
    apply Subtype.ext
    change ((η:ℂˣ)*(a:ℂˣ))/(a:ℂˣ)=(η:ℂˣ)
    exact mul_div_cancel_right _ _

theorem fivePhaseClass_card (r : ℕ) (hr : 0<r)
    (a : rootsOfUnity (4*r) ℂ) : Nat.card (fivePhaseClass r a)=r := by
  let : NeZero r := ⟨Nat.ne_of_gt hr⟩
  rw [Nat.card_congr (fivePhaseClass_equiv r a),Complex.card_rootsOfUnity]

/-- D*r ordered leading-power collisions at infinity including D diagonal pairs. -/
theorem fivePhase_ordered_count (r : ℕ) (hr : 0<r) :
    Nat.card (Σ a : rootsOfUnity (4*r) ℂ, fivePhaseClass r a)=4*r*r := by
  let : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let : NeZero (4*r) := ⟨by omega⟩
  let e : (Σ a : rootsOfUnity (4*r) ℂ, fivePhaseClass r a) ≃
      rootsOfUnity (4*r) ℂ × rootsOfUnity r ℂ :=
    { toFun := fun x => (x.1,fivePhaseClass_equiv r x.1 x.2)
      invFun := fun x => ⟨x.1,(fivePhaseClass_equiv r x.1).symm x.2⟩
      left_inv := by rintro ⟨a,b⟩; simp
      right_inv := by rintro ⟨a,b⟩; simp }
  rw [Nat.card_congr e,Nat.card_prod,Complex.card_rootsOfUnity,Complex.card_rootsOfUnity]

theorem fivePhase_offdiag_count_arithmetic (r : ℕ) :
    4*r*r-4*r=4*r*(r-1) := by
  rw [Nat.mul_sub, mul_one]

/-- Exact off-diagonal leading collision count; the diagonal is equivalent
to the full D-th root group. -/
theorem fivePhase_distinct_ordered_count (r : ℕ) (hr : 0<r) :
    Nat.card {p : Σ a : rootsOfUnity (4*r) ℂ, fivePhaseClass r a //
      p.2.val≠p.1}=4*r*(r-1) := by
  classical
  let : NeZero r := ⟨Nat.ne_of_gt hr⟩
  let : NeZero (4*r) := ⟨by omega⟩
  let D := Σ a : rootsOfUnity (4*r) ℂ, fivePhaseClass r a
  let diag := fun p : D => p.2.val=p.1
  let E : {p : D // diag p} ≃ rootsOfUnity (4*r) ℂ :=
    { toFun := fun p => p.val.1
      invFun := fun a => ⟨⟨a,⟨a,rfl⟩⟩,rfl⟩
      left_inv := by
        rintro ⟨⟨a,b⟩,h⟩
        apply Subtype.ext
        change (⟨a,⟨a,rfl⟩⟩ : D)=⟨a,b⟩
        congr 1
        apply Subtype.ext
        exact h.symm
      right_inv := fun _ => rfl }
  let : Fintype D := Fintype.ofFinite D
  let : Fintype {p : D // diag p} := Fintype.ofFinite _
  let : Fintype {p : D // ¬diag p} := Fintype.ofFinite _
  change Nat.card {p : D // ¬diag p}=_
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,
    ← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_congr E]
  rw [show Nat.card D=4*r*r from fivePhase_ordered_count r hr,
    Complex.card_rootsOfUnity,fivePhase_offdiag_count_arithmetic]

end Conjectures.Erdos.P931.LowerEndpoint
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fivePhase_distinct_ordered_count
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fivePhaseClass_card
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fivePhase_ordered_count
#print axioms Conjectures.Erdos.P931.LowerEndpoint.fivePhase_offdiag_count_arithmetic
