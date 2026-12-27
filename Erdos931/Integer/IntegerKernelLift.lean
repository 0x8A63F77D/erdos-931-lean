module
public import Erdos931.Integer.IntegerProjectiveLeadingTest
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Matrix.Block

@[expose] public section

/-!
# Actual integral lifting of a modular kernel, via an adjugate

This is the missing kernel-lifting step of integer-jet-projective.md
§3. A square pivot minor with determinant a unit modulo p allows
an *actual integer* kernel vector lifting any modular kernel vector
up to the same invertible determinant factor. We take the actual
complement columns, lift their coordinates to integer residues,
and solve the pivot coordinates by the adjugate. No supplied
rational kernel certificates, no free rank axioms, and no native
decision procedures.

The last theorem joins this lifting to the previously verified
actual projective leading ratio and homogeneous top expression.
The exact characteristic-zero tied-sum zero is still a distinct
geometric hypothesis, to be proved by the tied divisor argument.
-/
namespace Conjectures.Erdos.P931.IntegerKernelLift

theorem prime1009 : Nat.Prime 1009 := by decide +kernel

open Polynomial ProjectiveTransport IntegerProjectiveLeadingTest
open Matrix
open scoped BigOperators Matrix
noncomputable section

variable {α β γ : Type*}

def reduceMat (p : ℕ) (A : Matrix α β ℤ) : Matrix α β (ZMod p) :=
  A.map (Int.castRingHom (ZMod p))

def reduceVec (p : ℕ) (v : α→ℤ) : α→ZMod p := fun i => (v i:ZMod p)

def integerResidues (p : ℕ) (v : α→ZMod p) : α→ℤ := fun i => (v i).val

theorem reduceVec_residues (p : ℕ) [Fact p.Prime] (v : α→ZMod p) :
    reduceVec p (integerResidues p v)=v := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  funext i
  change (((v i).val:ℤ):ZMod p)=v i
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]

theorem reduceVec_neg (p : ℕ) (v : α→ℤ) :
    reduceVec p (-v) = -reduceVec p v := by
  funext i
  exact Int.cast_neg (v i)

theorem reduceVec_smul (p : ℕ) (r : ℤ) (v : α→ℤ) :
    reduceVec p (r • v)=(r:ZMod p) • reduceVec p v := by
  funext i
  simp [reduceVec,smul_eq_mul]

theorem reduce_mulVec [Fintype β] (p : ℕ) (A : Matrix α β ℤ) (v : β→ℤ) :
    reduceVec p (A *ᵥ v)=reduceMat p A *ᵥ reduceVec p v := by
  funext i
  exact RingHom.map_mulVec (Int.castRingHom (ZMod p)) A v i

section Square
variable [Fintype α] [DecidableEq α]

theorem reduceMat_det (p : ℕ) (M : Matrix α α ℤ) :
    (M.det:ZMod p)=(reduceMat p M).det :=
  RingHom.map_det (Int.castRingHom (ZMod p)) M

theorem reduceMat_adjugate (p : ℕ) (M : Matrix α α ℤ) :
    reduceMat p M.adjugate=(reduceMat p M).adjugate :=
  RingHom.map_adjugate (Int.castRingHom (ZMod p)) M

/-- The checked modular left-inverse certificate implies the
actual determinant factor is nonzero in the residue field. -/
theorem det_nonzero_of_mod_inverse (p : ℕ) [Fact p.Prime]
    (M : Matrix α α ℤ) (N : Matrix α α (ZMod p))
    (h : N * reduceMat p M=1) : (M.det:ZMod p)≠0 := by
  have hm := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_one,← reduceMat_det] at hm
  intro hz
  rw [hz,mul_zero] at hm
  exact zero_ne_one hm

/-- For a true pivot/free block of an integer matrix, every modular
kernel vector has an integer lift scaled by the pivot determinant.
This identity holds even if the determinant drops to zero mod p;
nonzero determinant is used later precisely when cancelling. -/
theorem block_integral_lift [Fintype γ] (p : ℕ) [Fact p.Prime]
    (M : Matrix α α ℤ) (B : Matrix α γ ℤ)
    (x : α→ZMod p) (y : γ→ZMod p)
    (h : reduceMat p M *ᵥ x + reduceMat p B *ᵥ y=0) :
    ∃ wp : α→ℤ,∃ wf : γ→ℤ,
      M *ᵥ wp + B *ᵥ wf=0 ∧
      reduceVec p wp=(M.det:ZMod p) • x ∧
      reduceVec p wf=(M.det:ZMod p) • y := by
  let y0 := integerResidues p y
  let wp := -(M.adjugate *ᵥ (B *ᵥ y0))
  let wf := M.det • y0
  have hy : reduceVec p y0=y := reduceVec_residues p y
  have hxy : -(reduceMat p B *ᵥ y)=reduceMat p M *ᵥ x := by
    calc
      _ = 0 - (reduceMat p B *ᵥ y) := by rw [zero_sub]
      _ = (reduceMat p M *ᵥ x + reduceMat p B *ᵥ y) -
          (reduceMat p B *ᵥ y) := by rw [h]
      _ = _ := by rw [add_sub_cancel_right]
  refine ⟨wp,wf,?_ ,?_ ,?_⟩
  · change M *ᵥ (-(M.adjugate *ᵥ (B *ᵥ y0))) +
      B *ᵥ (M.det • y0)=0
    rw [Matrix.mulVec_neg,Matrix.mulVec_mulVec (B *ᵥ y0) M M.adjugate,
      Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec,
      Matrix.mulVec_smul,neg_add_cancel]
  · change reduceVec p (-(M.adjugate *ᵥ (B *ᵥ y0)))=(M.det:ZMod p) • x
    rw [reduceVec_neg,reduce_mulVec,reduce_mulVec,hy,reduceMat_adjugate,
      ← Matrix.mulVec_neg,hxy,Matrix.mulVec_mulVec,
      Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,← reduceMat_det]
  · change reduceVec p (M.det • y0)=(M.det:ZMod p) • y
    rw [reduceVec_smul,hy]

end Square

/-- The original integer row matrix is split by an actual bijection
of its column index type with the pivot and complementary indices.
The pivot block has one column per row. -/
def pivotBlock (A : Matrix α β ℤ) (e : α ⊕ γ ≃ β) : Matrix α α ℤ :=
  A.submatrix id (fun j => e (Sum.inl j))

def freeBlock (A : Matrix α β ℤ) (e : α ⊕ γ ≃ β) : Matrix α γ ℤ :=
  A.submatrix id (fun j => e (Sum.inr j))

/-- Exact partition of the original matrix-vector product; not an
assumed equivalence of distinct systems or a change of rows. -/
theorem mulVec_split_columns {R : Type*} [CommRing R]
    [Fintype α] [Fintype β] [Fintype γ]
    (A : Matrix α β R) (e : α ⊕ γ ≃ β) (z : β→R) :
    A *ᵥ z =
      A.submatrix id (fun j => e (Sum.inl j)) *ᵥ (fun j => z (e (Sum.inl j))) +
      A.submatrix id (fun j => e (Sum.inr j)) *ᵥ (fun j => z (e (Sum.inr j))) := by
  funext i
  change (∑ j : β,A i j*z j) =
    (∑ j : α,A i (e (Sum.inl j))*z (e (Sum.inl j))) +
    (∑ j : γ,A i (e (Sum.inr j))*z (e (Sum.inr j)))
  rw [← e.sum_comp (fun j : β => A i j*z j),Fintype.sum_sum_type]

section Full
variable [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ]

/-- Every modular kernel vector of the original actual matrix lifts
to an honest integer kernel vector of that matrix, reducing to the
same vector multiplied by the determinant of its actual chosen
pivot submatrix. All row equations retained. -/
theorem integral_lift_mod_kernel (p : ℕ) [Fact p.Prime]
    (A : Matrix α β ℤ) (e : α ⊕ γ ≃ β)
    (v : β→ZMod p) (hv : reduceMat p A *ᵥ v=0) :
    ∃ w : β→ℤ, A *ᵥ w=0 ∧
      reduceVec p w=((pivotBlock A e).det:ZMod p) • v := by
  let M := pivotBlock A e
  let B := freeBlock A e
  let x : α→ZMod p := fun j => v (e (Sum.inl j))
  let y : γ→ZMod p := fun j => v (e (Sum.inr j))
  have h : reduceMat p M *ᵥ x + reduceMat p B *ᵥ y=0 :=
    (mulVec_split_columns (reduceMat p A) e v).symm.trans hv
  obtain ⟨wp,wf,hw,hwp,hwf⟩ := block_integral_lift p M B x y h
  let w : β→ℤ := fun j => Sum.elim wp wf (e.symm j)
  have hL : (fun j : α => w (e (Sum.inl j)))=wp := by
    funext j
    simp [w]
  have hR : (fun j : γ => w (e (Sum.inr j)))=wf := by
    funext j
    simp [w]
  refine ⟨w,?_ ,?_⟩
  · have he := mulVec_split_columns A e w
    rw [hL,hR] at he
    exact he.trans hw
  · funext j
    obtain ⟨j',rfl⟩ := e.surjective j
    cases j' with
    | inl i =>
      simpa [reduceVec,w,x] using congrFun hwp i
    | inr i =>
      simpa [reduceVec,w,y] using congrFun hwf i

end Full

/-- Homogeneous evaluation allowing coefficients in the target
ring itself, in particular a genuine modular kernel vector. It
is linear in the original column coefficients. -/
def homogeneousTopLinear {R : Type*} [CommRing R] (S : Finset β)
    (l d : ℕ) (v s : β→ℕ) (coeffs : β→R) (lo hi : ℤ) (U V : R) : R :=
  ∑ i∈S,coeffs i*(d:R)^(s i)*
    U^((lateExponent l (v i) (s i)-lo).toNat)*
    V^((hi-lateExponent l (v i) (s i)).toNat)

theorem homogeneousTopLinear_smul {R : Type*} [CommRing R] (S : Finset β)
    (l d : ℕ) (v s : β→ℕ) (coeffs : β→R) (r : R) (lo hi : ℤ) (U V : R) :
    homogeneousTopLinear S l d v s (r • coeffs) lo hi U V =
      r*homogeneousTopLinear S l d v s coeffs lo hi U V := by
  unfold homogeneousTopLinear
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

section AllKernels
variable [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ]

/-- Exact integer-kernel zero implies zero for EVERY vector in the
residue kernel, once a genuine pivot minor is invertible modulo p.
The proof uses the integer adjugate lift and cancels only the
same certified determinant factor. No one lucky modular witness. -/
theorem all_mod_kernel_top_zero (p : ℕ) [Fact p.Prime]
    (A : Matrix α β ℤ) (e : α ⊕ γ ≃ β)
    (hdet : ((pivotBlock A e).det:ZMod p)≠0)
    (S : Finset β) (l d : ℕ) (v s : β→ℕ) (lo hi : ℤ) (U V : ZMod p)
    (hExact : ∀ w : β→ℤ,A *ᵥ w=0 →
      homogeneousTop S l d v s w lo hi U V=0)
    (z : β→ZMod p) (hz : reduceMat p A *ᵥ z=0) :
    homogeneousTopLinear S l d v s z lo hi U V=0 := by
  obtain ⟨w,hw,hscaled⟩ := integral_lift_mod_kernel p A e z hz
  have h := hExact w hw
  change homogeneousTopLinear S l d v s (reduceVec p w) lo hi U V=0 at h
  rw [hscaled,homogeneousTopLinear_smul] at h
  exact (mul_eq_zero.mp h).resolve_left hdet

variable {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K] [CharZero K]

/-- Join the actual single-pole projective leading ratio and the
integral adjugate lift. An exact characteristic-zero geometric
tied-zero theorem for the ACTUAL integer row kernel is the only
remaining analytic input here. All residue kernel vectors must
vanish at the SAME nontrivial primitive projective pair, including
both possible projective axes. -/
theorem actual_projective_all_kernel_test_input
    (f g : RatFunc K) (base : Point K) (I J : Finset ℤ)
    (k l d p : ℕ) [Fact p.Prime]
    (hf : ∀ c : K, f≠RatFunc.C c) (hg : ∀ c : K,g≠RatFunc.C c)
    (hpf : pPoles f={base}) (hpg : pPoles g={base})
    (hd : 0<d) (hdeg : pDegree g=(d:ℤ)*pDegree f)
    (hsize : d+1<I.card)
    (hbad : (pMarks f (I.image fun i : ℤ => (i:K)) \
      pMarks g (J.image fun j : ℤ => (j:K))).card≤1)
    (A : Matrix α β ℤ) (e : α ⊕ γ ≃ β)
    (hdet : ((pivotBlock A e).det:ZMod p)≠0)
    (S : Finset β) (u v s : β→ℕ) (W lo hi : ℤ)
    (hbds : ∀ i∈topIndices S k l d u v s W,
      lo≤lateExponent l (v i) (s i) ∧ lateExponent l (v i) (s i)≤hi)
    (hTied : ∀ w : β→ℤ,A *ᵥ w=0 →
      tiedTop (topIndices S k l d u v s W) l d v s w
        (normalizedLeadingRatio f g base d)=0) :
    ∃ a : ℤ,∃ b : ℕ,a≠0 ∧ 0<b ∧ Nat.Coprime a.natAbs b ∧
      (a:K)/(b:K)=normalizedLeadingRatio f g base d ∧
      ((a:ZMod p)≠0 ∨ (b:ZMod p)≠0) ∧
      ∀ z : β→ZMod p,reduceMat p A *ᵥ z=0 →
        homogeneousTopLinear (topIndices S k l d u v s W) l d v s z lo hi
          (a:ZMod p) (b:ZMod p)=0 := by
  obtain ⟨a,b,ha,hb,hcop,hfrac,hpair,hTest⟩ :=
    actual_projective_top_test_input f g base I J k l d p hf hg hpf hpg hd hdeg
      hsize hbad S u v s W lo hi hbds
  refine ⟨a,b,ha,hb,hcop,hfrac,hpair,?_⟩
  intro z hz
  exact all_mod_kernel_top_zero p A e hdet (topIndices S k l d u v s W)
    l d v s lo hi (a:ZMod p) (b:ZMod p)
    (fun w hw => (hTest w).2 (hTied w hw)) z hz

end AllKernels
end
end Conjectures.Erdos.P931.IntegerKernelLift

#print axioms Conjectures.Erdos.P931.IntegerKernelLift.reduceVec_residues
#print axioms Conjectures.Erdos.P931.IntegerKernelLift.reduce_mulVec
#print axioms Conjectures.Erdos.P931.IntegerKernelLift.reduceMat_det
#print axioms Conjectures.Erdos.P931.IntegerKernelLift.reduceMat_adjugate
#print axioms Conjectures.Erdos.P931.IntegerKernelLift.det_nonzero_of_mod_inverse
#print axioms Conjectures.Erdos.P931.IntegerKernelLift.block_integral_lift
#print axioms Conjectures.Erdos.P931.IntegerKernelLift.mulVec_split_columns
#print axioms Conjectures.Erdos.P931.IntegerKernelLift.integral_lift_mod_kernel
#print axioms Conjectures.Erdos.P931.IntegerKernelLift.homogeneousTopLinear_smul
#print axioms Conjectures.Erdos.P931.IntegerKernelLift.all_mod_kernel_top_zero
#print axioms Conjectures.Erdos.P931.IntegerKernelLift.actual_projective_all_kernel_test_input
#print axioms Conjectures.Erdos.P931.IntegerKernelLift.prime1009
