module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderNumericWeights

@[expose] public section

/-!
# Exact augmented row reconstruction for rank-deficient systems

The modular inverse certifies solvability on a retained subset of
rows. Each original augmented row (including the top entry) must be
an explicitly certified rational linear combination of retained
rows. Thus extending the solution is an ordinary exact rational
identity, never an inference from modular rank alone. One may
supply symbolic proofs of these identities or run the finite check.
-/
namespace Conjectures.Erdos.P931.GeneralFirstOrder
open Finset
noncomputable section
variable {n N R S : ℕ}

def reductionRowCheck (U : Matrix (Fin R) (Fin N) ℤ) (v : Fin R → ℤ)
    (keep : Fin S → Fin R) (comb : Fin R → List (Fin S × ℚ)) (i : Fin R) : Bool :=
  decide ((v i:ℚ) = combine (comb i) (fun t => (v (keep t):ℚ)) ∧
    ∀ j : Fin N, (U i j:ℚ) = combine (comb i) (fun t => (U (keep t) j:ℚ)))

def reductionCheck (U : Matrix (Fin R) (Fin N) ℤ) (v : Fin R → ℤ)
    (keep : Fin S → Fin R) (comb : Fin R → List (Fin S × ℚ)) : Bool :=
  (List.ofFn (reductionRowCheck U v keep comb)).all id

theorem reductionCheck_sound (U : Matrix (Fin R) (Fin N) ℤ) (v : Fin R → ℤ)
    (keep : Fin S → Fin R) (comb : Fin R → List (Fin S × ℚ))
    (h : reductionCheck U v keep comb = true) (i : Fin R) :
    (v i:ℚ) = combine (comb i) (fun t => (v (keep t):ℚ)) ∧
      ∀ j : Fin N, (U i j:ℚ) = combine (comb i) (fun t => (U (keep t) j:ℚ)) := by
  have hi : reductionRowCheck U v keep comb i ∈ List.ofFn (reductionRowCheck U v keep comb) :=
    List.mem_ofFn.mpr ⟨i,rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp h _ hi)

/-- An exact retained-row solution extends to the *entire* original
matrix, not merely to a modular row span. -/
theorem extend_solution_of_reduction (U : Matrix (Fin R) (Fin N) ℤ) (v : Fin R → ℤ)
    (keep : Fin S → Fin R) (comb : Fin R → List (Fin S × ℚ))
    (h : reductionCheck U v keep comb = true)
    (w : Fin N → ℚ) (hw : ∀ i : Fin S, (∑ j : Fin N, (U (keep i) j:ℚ)*w j)+(v (keep i):ℚ)=0) :
    ∀ i : Fin R, (∑ j : Fin N, (U i j:ℚ)*w j)+(v i:ℚ)=0 := by
  intro i
  obtain ⟨h1,h2⟩ := reductionCheck_sound U v keep comb h i
  simp_rw [h1,h2]
  exact combine_solution (U.submatrix keep id) (fun t => v (keep t)) w hw (comb i)

/-- Generic deficient-matrix witness. The first cover certificate
binds the finite actual Taylor rows to the original augmented
matrix. The second exact reduction certificate binds every original
augmented row to the retained ones. Only the retained square minor
needs a modular inverse. -/
theorem witness_of_deficient_modInv {p : ℕ} (hp : 1 < p)
    (k l A B : ℕ) (hA : 0 < A) (hB : 0 < B)
    (cols : Fin N → Col n) (top : Col n)
    (U : Matrix (Fin R) (Fin N) ℤ) (v : Fin R → ℤ)
    (coverComb : Need → List (Fin R × ℚ))
    (hcover : coverCheck k l A B cols top U v coverComb = true)
    (keep : Fin S → Fin R) (reduceComb : Fin R → List (Fin S × ℚ))
    (hreduction : reductionCheck U v keep reduceComb = true)
    (chosen : Fin S → Fin N) (hinj : Function.Injective chosen)
    (inv : Matrix (Fin S) (Fin S) (ZMod p))
    (hinv : inv*((U.submatrix keep id).submatrix id chosen).map (Int.castRingHom (ZMod p))=1) :
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels k) (centeredLabels l) A B
      (withTop univ) (plus 1 w) (plus top cols) := by
  obtain ⟨w,hw⟩ := exists_rat_sol_of_mod_inv hp (U.submatrix keep id) (fun t => v (keep t))
    chosen hinj inv hinv
  exact ⟨w,TaylorOK_of_cover k l A B hA hB cols top U v coverComb hcover w
    (extend_solution_of_reduction U v keep reduceComb hreduction w hw)⟩

#print axioms reductionCheck_sound
#print axioms extend_solution_of_reduction
#print axioms witness_of_deficient_modInv
end
end Conjectures.Erdos.P931.GeneralFirstOrder

