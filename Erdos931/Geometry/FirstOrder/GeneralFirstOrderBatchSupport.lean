module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderFastCover

@[expose] public section

/-!
# Reusable generated-data wrapper

All matrix residue checks, packed inverse verification and selected
column injectivity are proved once here. Concrete generated systems
only provide data and kernel-checkable booleans, then invoke the
existing exact witness and geometric criteria.
-/
namespace Conjectures.Erdos.P931.GeneralFirstOrder
open Finset
noncomputable section
variable {n N R S : ℕ}

/-- A compact deterministic key and binary lookup for generated row
caches. No claim about the lookup is assumed: fastCover_sound checks
every actual row it returns. -/
def cacheKey (l n : ℕ) (a : Need) : ℕ :=
  ((((((a.i*l+a.j)*(n+1)+a.x)*(n+1)+a.y)*(n+1)+a.r)*(n+1)+a.d)*(n+1)+a.t)

def cacheLookup (xs : Array (ℕ × CachedRelation R)) (key : ℕ) : CachedRelation R :=
  let fallback : CachedRelation R := ⟨0,1,1,[]⟩
  let rec go (lo hi fuel : ℕ) : CachedRelation R :=
    match fuel with
    | 0 => fallback
    | f+1 =>
      if lo < hi then
        let mid := (lo+hi)/2
        let item := (xs[mid]?).getD (0,fallback)
        if item.1=key then item.2
        else if key < item.1 then go lo mid f else go (mid+1) hi f
      else fallback
  go 0 xs.size (xs.size+1)

/-- Signed exact entries stored as zig-zag limbs for large generated
matrices. This is only a data representation: full augmented row
checks and the modular matrix binding remain the semantic verifier. -/
def unpackSigned (width packed j : ℕ) : ℤ :=
  let z := getLimb width packed j
  if z%2=0 then ((z/2:ℕ):ℤ) else -((z/2+1:ℕ):ℤ)

def rowMatrix (p : ℕ) (xs : List (List ℕ)) : Matrix (Fin S) (Fin S) (ZMod p) :=
  fun i j => ((xs.getD i.val []).getD j.val 0 : ZMod p)

/-- Residue cast used by the generated matrix binding check.  This is the
same general arithmetic lemma as `NineEight.residue_cast`, kept here so the
generated split modules do not import the old NineEight arithmetic module. -/
theorem residue_cast {p : ℕ} (hp : 0 < p) (z : ℤ) :
    ((z.emod (p:ℤ)).toNat : ZMod p) = (z:ZMod p) := by
  have hnn : 0 ≤ z.emod (p:ℤ) := Int.emod_nonneg _ (by omega)
  have hcast : ((z.emod (p:ℤ)).toNat : ZMod p) = (z.emod (p:ℤ) : ZMod p) := by
    have h1 := congrArg (fun t : ℤ => (t : ZMod p)) (Int.toNat_of_nonneg hnn)
    rwa [Int.cast_natCast] at h1
  rw [hcast]
  have hdiv : z = z.emod (p:ℤ)+(p:ℤ)*z.ediv (p:ℤ) :=
    (Int.emod_add_mul_ediv z (p:ℤ)).symm
  conv_rhs => rw [hdiv]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,add_zero]

def matrixBindCheck (p : ℕ) (U : Matrix (Fin R) (Fin N) ℤ)
    (keep : Fin S → Fin R) (chosen : Fin S → Fin N) (M : List (List ℕ)) : Bool :=
  (List.ofFn (fun i : Fin S =>
    (List.ofFn (fun j : Fin S => decide
      ((M.getD i.val []).getD j.val 0 =
        ((U (keep i) (chosen j)).emod (p:ℤ)).toNat))).all id)).all id

theorem matrixBindCheck_sound (p : ℕ) (hp : 0 < p) (U : Matrix (Fin R) (Fin N) ℤ)
    (keep : Fin S → Fin R) (chosen : Fin S → Fin N) (M : List (List ℕ))
    (h : matrixBindCheck p U keep chosen M=true) :
    rowMatrix p M = ((U.submatrix keep id).submatrix id chosen).map (Int.castRingHom (ZMod p)) := by
  ext i j
  have hi : ((List.ofFn (fun j : Fin S => decide
      ((M.getD i.val []).getD j.val 0 =
        ((U (keep i) (chosen j)).emod (p:ℤ)).toNat))).all id) ∈
      List.ofFn (fun i : Fin S => (List.ofFn (fun j : Fin S => decide
        ((M.getD i.val []).getD j.val 0 =
          ((U (keep i) (chosen j)).emod (p:ℤ)).toNat))).all id) :=
    List.mem_ofFn.mpr ⟨i,rfl⟩
  have hrow := List.all_eq_true.mp h _ hi
  have hj : decide ((M.getD i.val []).getD j.val 0 =
      ((U (keep i) (chosen j)).emod (p:ℤ)).toNat) ∈
      List.ofFn (fun j : Fin S => decide
        ((M.getD i.val []).getD j.val 0 =
          ((U (keep i) (chosen j)).emod (p:ℤ)).toNat)) :=
    List.mem_ofFn.mpr ⟨j,rfl⟩
  have e := of_decide_eq_true (List.all_eq_true.mp hrow _ hj)
  change ((M.getD i.val []).getD j.val 0:ZMod p) = (U (keep i) (chosen j):ZMod p)
  rw [e]
  exact residue_cast hp _

structure PackedDataOK (p : ℕ) (U : Matrix (Fin R) (Fin N) ℤ)
    (keep : Fin S → Fin R) (chosen : Fin S → Fin N)
    (M I : List (List ℕ)) : Prop where
  ilen : I.length=S
  mlen : M.length=S
  iwidth : I.all (fun r => decide (r.length≤S))=true
  ibound : I.all (fun r => r.all fun a => decide (a<p))=true
  mbound : M.all (fun r => r.all fun a => decide (a<p))=true
  nooverflow : S*(p-1)*(p-1)<1<<<30
  bind : matrixBindCheck p U keep chosen M=true
  check : (List.range S).all (fun i =>
    checkIdentityRow 30 p S i (packedLinComb (I.getD i []) (M.map (packLimbs 30))))=true

theorem inverse_of_packedData {p : ℕ} (hp : 1 < p) (U : Matrix (Fin R) (Fin N) ℤ)
    (keep : Fin S → Fin R) (chosen : Fin S → Fin N) (M I : List (List ℕ))
    (h : PackedDataOK p U keep chosen M I) :
    rowMatrix p I * ((U.submatrix keep id).submatrix id chosen).map (Int.castRingHom (ZMod p))=1 := by
  have hwidth : ∀ r ∈ I, r.length≤S := fun r hr =>
    of_decide_eq_true (List.all_eq_true.mp h.iwidth r hr)
  have hib : ∀ r ∈ I, ∀ a ∈ r, a<p := fun r hr a ha =>
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h.ibound r hr) a ha)
  have hmb : ∀ r ∈ M, ∀ a ∈ r, a<p := fun r hr a ha =>
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h.mbound r hr) a ha)
  have e := mod_inv_of_packed_check (R := S) (p := p) (B := 30) hp
    I M h.ilen h.mlen hwidth hib hmb h.nooverflow h.check
  rw [← matrixBindCheck_sound p (by omega) U keep chosen M h.bind]
  exact e

theorem injective_of_nodup (f : Fin S → Fin N) (h : (List.ofFn f).Nodup) :
    Function.Injective f := by
  intro i j hij
  have hi : i.val < (List.ofFn f).length := by simp
  have hj : j.val < (List.ofFn f).length := by simp
  have e : (List.ofFn f)[i.val]'hi = (List.ofFn f)[j.val]'hj := by simpa using hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff h).mp e)

theorem witness_of_batchData {p : ℕ} (hp : 1 < p)
    (k l A B : ℕ) (hA : 0 < A) (hB : 0 < B)
    (cols : Fin N → Col n) (top : Col n)
    (U : Matrix (Fin R) (Fin N) ℤ) (v : Fin R → ℤ)
    (cache : Need → CachedRelation R)
    (hcover : fastCoverCheckRows k l cols top U v cache (needs k l n A B)=true)
    (keep : Fin S → Fin R) (red : Fin R → List (Fin S × ℚ))
    (hred : reductionCheck U v keep red=true)
    (chosen : Fin S → Fin N) (hchosen : (List.ofFn chosen).Nodup)
    (M I : List (List ℕ)) (hdata : PackedDataOK p U keep chosen M I) :
    ∃ w : Fin N → ℚ, TaylorOK (centeredLabels k) (centeredLabels l) A B
      (withTop univ) (plus 1 w) (plus top cols) :=
  witness_of_deficient_modInv hp k l A B hA hB cols top U v
    (fun a => rationalTerms (cache a)) (fastCover_sound k l A B cols top U v cache hcover)
    keep red hred chosen (injective_of_nodup chosen hchosen) _
    (inverse_of_packedData hp U keep chosen M I hdata)

#print axioms matrixBindCheck_sound
#print axioms inverse_of_packedData
#print axioms injective_of_nodup
#print axioms witness_of_batchData
end
end Conjectures.Erdos.P931.GeneralFirstOrder

