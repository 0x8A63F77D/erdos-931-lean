module
public import Erdos931.Geometry.Disks.StrictDiskActualReduction
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Algebra.Polynomial.Lifts

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- One can work on the original characteristic-zero field: a valuation
subring of residue characteristic p is obtained by dominating the
integer subring with p nonunit. This removes any need for a C_p
embedding for the unit-disc reduction statements. -/
theorem strictDisk_exists_mixed_characteristic [CharZero K] (p : ℕ) (hp : p.Prime) :
    ∃ O : ValuationSubring K,CharP (IsLocalRing.ResidueField O) p := by
  let A := (Int.castRingHom K).range
  let x : A := ⟨(p:K),⟨(p:ℤ),by simp⟩⟩
  have hnot : ¬IsUnit x := by
    intro hx
    obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hx
    obtain ⟨m,hm⟩ := y.property
    have hy' := congrArg (fun a : A=>(a:K)) hy
    change (p:K)*(y:K)=1 at hy'
    change (m:K)=(y:K) at hm
    rw [←hm] at hy'
    have h : (p:ℤ)*m=1 := by exact_mod_cast hy'
    have hi : IsUnit (p:ℤ) := isUnit_iff_exists_inv.mpr ⟨m,h⟩
    rcases Int.isUnit_iff.mp hi with h1|h1 <;>
      have := hp.one_lt <;> omega
  let I : Ideal A := Ideal.span {x}
  have hI : I≠⊤ := fun h=>hnot (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨O,hA,hV⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hx : (p:K)∈O.nonunits :=
    hV ⟨x,Ideal.subset_span rfl,rfl⟩
  have hm : (p:O)∈IsLocalRing.maximalIdeal O :=
    O.coe_mem_nonunits_iff.mp (by exact_mod_cast hx)
  have hr : (p:IsLocalRing.ResidueField O)=0 := by
    simpa using (IsLocalRing.residue_eq_zero_iff (p:O)).mpr hm
  exact ⟨O,(CharP.charP_iff_prime_eq_zero hp).mpr hr⟩

/-- The residue field of any valuation subring in an algebraically
closed field is genuinely algebraically closed. Lift a monic
irreducible polynomial, take a root in K, and use integral closedness
of the valuation subring to specialize that root. -/
theorem strictDisk_residue_algClosed [IsAlgClosed K] (O : ValuationSubring K) :
    IsAlgClosed (IsLocalRing.ResidueField O) := by
  apply IsAlgClosed.of_exists_root
  intro P hm hi
  have hlifts : P∈lifts (IsLocalRing.residue O) :=
    (lifts_iff_coeff_lifts P).mpr (fun n=>IsLocalRing.residue_surjective (P.coeff n))
  obtain ⟨Q,hQ,hd,hmonic⟩ := lifts_and_degree_eq_and_monic hlifts hm
  have hdeg : (Q.map O.subtype).degree≠0 := by
    rw [degree_map_eq_of_injective Subtype.val_injective,hd]
    exact ne_of_gt (degree_pos_of_irreducible hi)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root (Q.map O.subtype) hdeg
  have hI : IsIntegral O a := by
    refine ⟨Q,hmonic,?_⟩
    change Q.eval₂ O.subtype a=0
    rw [←eval_map]
    exact ha
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hI
  refine ⟨IsLocalRing.residue O u,?_⟩
  have hzero : Q.eval u=0 := by
    apply Subtype.val_injective
    change O.subtype (Q.eval u)=0
    rw [←eval_map_apply]
    change (Q.map O.subtype).eval (algebraMap O K u)=0
    rwa [hu]
  rw [←hQ,eval_map_apply,hzero,map_zero]

/-- Actual mixed characteristic and algebraically closed reduction
exist together, at every prime p on the given algebraically closed
characteristic-zero coefficient field. -/
theorem strictDisk_exists_residue_field [CharZero K] [IsAlgClosed K] (p : ℕ) (hp : p.Prime) :
    ∃ O : ValuationSubring K,CharP (IsLocalRing.ResidueField O) p ∧
      IsAlgClosed (IsLocalRing.ResidueField O) := by
  obtain ⟨O,hO⟩ := strictDisk_exists_mixed_characteristic (K:=K) p hp
  exact ⟨O,hO,strictDisk_residue_algClosed O⟩

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_exists_mixed_characteristic
#print axioms Conjectures.Erdos.P931.strictDisk_residue_algClosed
#print axioms Conjectures.Erdos.P931.strictDisk_exists_residue_field
