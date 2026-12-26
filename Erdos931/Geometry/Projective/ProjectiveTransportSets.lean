module
public import Erdos931.Geometry.Projective.ProjectiveTransportMap

@[expose] public section

/-!
# Projective poles, marked preimages, and actual degree

The point sets are defined from actual reduced fractions. Membership
is equivalent to a strict sign of the actual local rational order;
the degree is exactly the total pole multiplicity. A single point
bijection transports both pole and marked sets and their multiplicities.
-/
namespace Conjectures.Erdos.P931.ProjectiveTransport
open Polynomial
noncomputable section
variable {K : Type*}

def finiteLift (s : Finset K) : Finset (Point K) :=
  s.map ⟨some, fun _ _ h => Option.some.inj h⟩

@[simp] theorem some_mem_lift (s : Finset K) (a : K) :
    some a ∈ finiteLift s ↔ a ∈ s := by
  constructor
  · intro h
    obtain ⟨t,ht,he⟩ := Finset.mem_map.mp h
    exact (Option.some.inj he) ▸ ht
  · intro h
    exact Finset.mem_map.mpr ⟨a,h,rfl⟩

@[simp] theorem none_not_mem_lift (s : Finset K) : none ∉ finiteLift s := by
  intro h
  obtain ⟨a,_,he⟩ := Finset.mem_map.mp h
  change some a = none at he
  cases he

variable [Field K] [DecidableEq K] [IsAlgClosed K]

def pPoles (f : RatFunc K) : Finset (Point K) :=
  if pOrder none f < 0 then insert none (finiteLift f.denom.roots.toFinset)
    else finiteLift f.denom.roots.toFinset

def pZeros (f : RatFunc K) : Finset (Point K) :=
  if 0 < pOrder none f then insert none (finiteLift f.num.roots.toFinset)
    else finiteLift f.num.roots.toFinset

def pMarks (f : RatFunc K) (S : Finset K) : Finset (Point K) :=
  S.biUnion (fun c => pZeros (f - RatFunc.C c))

def polePart (P : Point K) (f : RatFunc K) : ℤ :=
  max 0 (-pOrder P f)

def pDegree (f : RatFunc K) : ℤ :=
  max (f.num.natDegree : ℤ) (f.denom.natDegree : ℤ)

omit [DecidableEq K] [IsAlgClosed K] in
theorem not_both_eval_zero (f : RatFunc K) (a : K)
    (hn : f.num.eval a = 0) (hd : f.denom.eval a = 0) : False := by
  obtain ⟨u,v,he⟩ := RatFunc.isCoprime_num_denom f
  have h := congrArg (fun p : K[X] => p.eval a) he
  simp [eval_add,eval_mul,hn,hd] at h

omit [DecidableEq K] [IsAlgClosed K] in
theorem numMult_zero (f : RatFunc K) (hf : f ≠ 0) (a : K)
    (hd : 0 < rootMultiplicity a f.denom) : rootMultiplicity a f.num = 0 := by
  by_contra hn
  exact not_both_eval_zero f a
    ((rootMultiplicity_pos (RatFunc.num_ne_zero hf)).mp (Nat.pos_of_ne_zero hn))
    ((rootMultiplicity_pos f.denom_ne_zero).mp hd)

omit [DecidableEq K] [IsAlgClosed K] in
theorem denomMult_zero (f : RatFunc K) (hf : f ≠ 0) (a : K)
    (hn : 0 < rootMultiplicity a f.num) : rootMultiplicity a f.denom = 0 := by
  by_contra hd
  exact not_both_eval_zero f a
    ((rootMultiplicity_pos (RatFunc.num_ne_zero hf)).mp hn)
    ((rootMultiplicity_pos f.denom_ne_zero).mp (Nat.pos_of_ne_zero hd))

omit [IsAlgClosed K] in
theorem mem_pPoles (f : RatFunc K) (hf : f ≠ 0) (P : Point K) :
    P ∈ pPoles f ↔ pOrder P f < 0 := by
  cases P with
  | none =>
    by_cases h : pOrder none f < 0 <;> simp [pPoles,h]
  | some a =>
    have he : some a ∈ pPoles f ↔ a ∈ f.denom.roots.toFinset := by
      unfold pPoles
      split <;> simp
    rw [he, Multiset.mem_toFinset, mem_roots f.denom_ne_zero,
      ← rootMultiplicity_pos f.denom_ne_zero]
    change 0 < rootMultiplicity a f.denom ↔
      ((rootMultiplicity a f.num : ℤ) - rootMultiplicity a f.denom < 0)
    constructor
    · intro h
      rw [numMult_zero f hf a h, Nat.cast_zero, zero_sub]
      omega
    · omega

omit [IsAlgClosed K] in
theorem mem_pZeros (f : RatFunc K) (hf : f ≠ 0) (P : Point K) :
    P ∈ pZeros f ↔ 0 < pOrder P f := by
  cases P with
  | none => by_cases h : 0 < pOrder none f <;> simp [pZeros,h]
  | some a =>
    have he : some a ∈ pZeros f ↔ a ∈ f.num.roots.toFinset := by
      unfold pZeros
      split <;> simp
    rw [he, Multiset.mem_toFinset, mem_roots (RatFunc.num_ne_zero hf),
      ← rootMultiplicity_pos (RatFunc.num_ne_zero hf)]
    change 0 < rootMultiplicity a f.num ↔
      (0 < (rootMultiplicity a f.num : ℤ) - rootMultiplicity a f.denom)
    constructor
    · intro h
      rw [denomMult_zero f hf a h, Nat.cast_zero, sub_zero]
      omega
    · omega

omit [IsAlgClosed K] in
theorem mem_pMarks (f : RatFunc K) (hf : ∀ c : K, f ≠ RatFunc.C c)
    (S : Finset K) (P : Point K) :
    P ∈ pMarks f S ↔ ∃ c ∈ S, 0 < pOrder P (f-RatFunc.C c) := by
  unfold pMarks
  constructor
  · intro h
    obtain ⟨c,hc,he⟩ := Finset.mem_biUnion.mp h
    exact ⟨c,hc,(mem_pZeros _ (sub_ne_zero.mpr (hf c)) _).mp he⟩
  · rintro ⟨c,hc,he⟩
    exact Finset.mem_biUnion.mpr ⟨c,hc,(mem_pZeros _ (sub_ne_zero.mpr (hf c)) _).mpr he⟩

/-- The total degree of a rational map is exactly its pole divisor
degree. This is proved from the reduced denominator's root count,
not assumed as part of the coordinate-change hypothesis. -/
theorem pDegree_eq_sum (f : RatFunc K) (hf : f ≠ 0) :
    pDegree f = ∑ P ∈ pPoles f, polePart P f := by
  have hfinite : ∑ P ∈ finiteLift f.denom.roots.toFinset, polePart P f =
      (f.denom.natDegree : ℤ) := by
    rw [finiteLift, Finset.sum_map]
    calc
      _ = ∑ a ∈ f.denom.roots.toFinset, (rootMultiplicity a f.denom : ℤ) := by
        apply Finset.sum_congr rfl
        intro a ha
        have h := (rootMultiplicity_pos f.denom_ne_zero).mpr
          ((mem_roots f.denom_ne_zero).mp (Multiset.mem_toFinset.mp ha))
        change max 0 (-((rootMultiplicity a f.num : ℤ) - rootMultiplicity a f.denom)) = _
        rw [numMult_zero f hf a h, Nat.cast_zero, zero_sub, neg_neg, max_eq_right (by positivity)]
      _ = _ := by
        exact_mod_cast rootMultiplicity_sum f.denom f.denom.roots.toFinset
          (fun a h => Multiset.mem_toFinset.mpr h)
  unfold pPoles
  by_cases h : pOrder none f < 0
  · simp only [h, ↓reduceIte, Finset.sum_insert (none_not_mem_lift _), hfinite]
    change max (f.num.natDegree : ℤ) (f.denom.natDegree : ℤ) =
      max 0 (-(-((f.num.natDegree : ℤ)-f.denom.natDegree))) + f.denom.natDegree
    change -((f.num.natDegree : ℤ)-f.denom.natDegree) < 0 at h
    omega
  · simp only [h, ↓reduceIte, hfinite]
    change max (f.num.natDegree : ℤ) (f.denom.natDegree : ℤ) = f.denom.natDegree
    change ¬ -((f.num.natDegree : ℤ)-f.denom.natDegree) < 0 at h
    omega

omit [DecidableEq K] [IsAlgClosed K] in
theorem pDegree_pos (f : RatFunc K) (hf : ∀ c : K, f ≠ RatFunc.C c) :
    0 < pDegree f := by
  by_contra! h
  have e : f.num.natDegree = 0 ∧ f.denom.natDegree = 0 := by unfold pDegree at h; omega
  obtain ⟨c,hc⟩ := (RatFunc.eq_C_iff f).mpr e
  exact hf c hc

theorem pPoles_nonempty (f : RatFunc K) (hf : ∀ c : K, f ≠ RatFunc.C c) :
    (pPoles f).Nonempty := by
  by_contra h
  have hz : f ≠ 0 := by simpa only [map_zero] using hf 0
  have q := pDegree_eq_sum f hz
  have e : pPoles f = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  rw [e, Finset.sum_empty] at q
  exact (ne_of_gt (pDegree_pos f hf)) q

theorem map_equiv_finset {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) (S : Finset X) (T : Finset Y) (h : ∀ p, p ∈ S ↔ e p ∈ T) :
    S.map e.toEmbedding = T := by
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,he⟩ := Finset.mem_map.mp hp
    exact he ▸ (h q).mp hq
  · intro hp
    exact Finset.mem_map.mpr ⟨e.symm p,(h _).mpr (by simpa only [Equiv.apply_symm_apply]
      using hp),e.apply_symm_apply p⟩

theorem polePart_change (base P : Point K) {f : RatFunc K} (hf : f ≠ 0) :
    polePart P (parameterChange base f) = polePart (pointChange base P) f := by
  rw [polePart, polePart, parameterChange_order base P hf]

theorem pPoles_change (base : Point K) {f : RatFunc K} (hf : f ≠ 0) :
    (pPoles (parameterChange base f)).map (pointChange base).toEmbedding = pPoles f := by
  apply map_equiv_finset
  intro P
  rw [mem_pPoles _ ((_root_.map_ne_zero (parameterChange base)).mpr hf),
    mem_pPoles _ hf, parameterChange_order base P hf]

theorem pMarks_change (base : Point K) {f : RatFunc K} (hf : ∀ c : K, f ≠ RatFunc.C c)
    (S : Finset K) :
    (pMarks (parameterChange base f) S).map (pointChange base).toEmbedding = pMarks f S := by
  apply map_equiv_finset
  intro P
  rw [mem_pMarks _ (parameterChange_nonConstant base f hf), mem_pMarks _ hf]
  have e (c : K) :
      pOrder P (parameterChange base f - RatFunc.C c) =
        pOrder (pointChange base P) (f-RatFunc.C c) := by
    calc
      _ = pOrder P (parameterChange base (f - RatFunc.C c)) := by
        rw [map_sub,parameterChange_const]
      _ = _ := parameterChange_order base P (sub_ne_zero.mpr (hf c))
  simp only [e]

theorem pDegree_change (base : Point K) {f : RatFunc K} (hf : f ≠ 0) :
    pDegree (parameterChange base f) = pDegree f := by
  rw [pDegree_eq_sum _ ((_root_.map_ne_zero (parameterChange base)).mpr hf),
    pDegree_eq_sum _ hf, ← pPoles_change base hf, Finset.sum_map]
  exact Finset.sum_congr rfl (fun P _ => polePart_change base P hf)

#print axioms pDegree_eq_sum
#print axioms pPoles_nonempty
#print axioms pPoles_change
#print axioms pMarks_change
#print axioms pDegree_change
end
end Conjectures.Erdos.P931.ProjectiveTransport

