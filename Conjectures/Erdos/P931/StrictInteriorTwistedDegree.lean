module
public import Conjectures.Erdos.P931.StrictInteriorDistinctSupport
public import Conjectures.Erdos.P931.StrictInteriorTwistedGrid

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K] {n m : ℕ}

@[expose] def strictGroupedPoly (p : StrictShiftIndex n m→K[X]) (s : Fin (n+1)) :
    (RatFunc K)[X] :=
  ∑ v : Fin m, (p (s,v)).map (algebraMap K (RatFunc K)) *
    C ((algebraMap K[X] (RatFunc K) X)^v.val)

/-- A true twisted row, written as a polynomial in X over the
coefficient field K(Y). -/
@[expose] def strictTwistedPoly (H : K[X]) (p : StrictShiftIndex n m→K[X])
    (s : Fin (n+1)) : (RatFunc K)[X] :=
  (H.map (algebraMap K (RatFunc K)))^s.val*strictGroupedPoly p s

theorem strictTwistedRow_poly (H : K[X]) (p : StrictShiftIndex n m→K[X]) (s : Fin (n+1)) :
    strictTwistedRow H p s=
      algebraMap (RatFunc K)[X] (RatFunc (RatFunc K)) (strictTwistedPoly H p s) := by
  unfold strictTwistedRow strictTwistedPoly strictGroupedPoly
  rw [Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro v _
  have hC (c : RatFunc K) : algebraMap (RatFunc K)[X] (RatFunc (RatFunc K)) (C c)=
      algebraMap (RatFunc K) (RatFunc (RatFunc K)) c := by
    exact (IsScalarTower.algebraMap_apply (RatFunc K) (RatFunc K)[X] (RatFunc (RatFunc K)) c).symm
  simp [strictOuterEmbed,hC,map_mul,map_pow,mul_assoc]

theorem strictAPRootPoly_degree (k : ℕ) : (strictAPRootPoly (K:=K) k).natDegree=k := by
  unfold strictAPRootPoly
  rw [natDegree_prod_of_monic _ _ (fun _i _=>monic_X_sub_C _)]
  simp only [natDegree_X_sub_C,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  rfl

theorem strictAPRootPoly_monic (k : ℕ) : (strictAPRootPoly (K:=K) k).Monic :=
  monic_prod_of_monic _ _ (fun _i _=>monic_X_sub_C _)

theorem strictGroupedPoly_degree_bound (k : ℕ) (hk : 0<k)
    (p : StrictShiftIndex n m→K[X]) (hp : ∀ i,(p i).natDegree<k) (s : Fin (n+1)) :
    (strictGroupedPoly p s).natDegree<k := by
  unfold strictGroupedPoly
  have h : (∑ v : Fin m,(p (s,v)).map (algebraMap K (RatFunc K))*
      C ((algebraMap K[X] (RatFunc K) X)^v.val)).natDegree≤k-1 := by
    apply natDegree_sum_le_of_forall_le
    intro v _
    have hs := natDegree_mul_le (p:=(p (s,v)).map (algebraMap K (RatFunc K)))
      (q:=C ((algebraMap K[X] (RatFunc K) X)^v.val))
    rw [natDegree_C,natDegree_map_eq_of_injective (algebraMap K (RatFunc K)).injective] at hs
    have ht := hp (s,v)
    omega
  omega

/-- Every nonzero coordinate lies in its own disjoint X-degree band. -/
theorem strictTwistedPoly_degree_band (k : ℕ) (hk : 0<k)
    (p : StrictShiftIndex n m→K[X]) (hp : ∀ i,(p i).natDegree<k) (s : Fin (n+1))
    (hs : strictTwistedPoly (strictAPRootPoly k) p s≠0) :
    s.val*k≤(strictTwistedPoly (strictAPRootPoly k) p s).natDegree ∧
      (strictTwistedPoly (strictAPRootPoly k) p s).natDegree<(s.val+1)*k := by
  have hH : (strictAPRootPoly (K:=K) k).map (algebraMap K (RatFunc K))≠0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K (RatFunc K)).injective).mpr
      (strictAPRootPoly_monic k).ne_zero
  have hP : strictGroupedPoly p s≠0 := by
    intro h
    exact hs (by simp [strictTwistedPoly,h])
  have hd := strictGroupedPoly_degree_bound k hk p hp s
  unfold strictTwistedPoly
  rw [natDegree_mul (pow_ne_zero _ hH) hP,natDegree_pow,
    natDegree_map_eq_of_injective (algebraMap K (RatFunc K)).injective,strictAPRootPoly_degree]
  have he : (s.val+1)*k=s.val*k+k := by ring
  rw [he]
  omega

theorem strictTwistedPoly_distinct (k : ℕ) (hk : 0<k)
    (p : StrictShiftIndex n m→K[X]) (hp : ∀ i,(p i).natDegree<k)
    (s t : Fin (n+1)) (hs : strictTwistedPoly (strictAPRootPoly k) p s≠0)
    (ht : strictTwistedPoly (strictAPRootPoly k) p t≠0)
    (hdeg : (strictTwistedPoly (strictAPRootPoly k) p s).natDegree=
      (strictTwistedPoly (strictAPRootPoly k) p t).natDegree) : s=t := by
  obtain ⟨hsl,hsu⟩ := strictTwistedPoly_degree_band k hk p hp s hs
  obtain ⟨htl,htu⟩ := strictTwistedPoly_degree_band k hk p hp t ht
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · have he := Nat.mul_le_mul_right k (show s.val+1≤t.val by exact hlt)
    omega
  · have he := Nat.mul_le_mul_right k (show t.val+1≤s.val by exact hlt)
    omega

variable [CharZero K]

/-- Stability of the actual grouped rational row space forces at least
as many dimensions as the number of nonzero coordinates in any
actual integer-grid row with X-degrees < k. -/
theorem strictTwistedSpan_stable_support_rank (k : ℕ) (hk : 0<k) (h : K) (hh : h≠0)
    (N : Submodule K (StrictShiftIndex n m→K[X]))
    (hstab : strictSigmaSpace (strictRatShiftEquiv (algebraMap K (RatFunc K) h))
      (strictTwistedSpan (strictAPRootPoly k) N)=strictTwistedSpan (strictAPRootPoly k) N)
    (p : N) (hp : ∀ i,(p.val i).natDegree<k) (S : Finset (Fin (n+1)))
    (hS : ∀ s∈S,strictTwistedRow (strictAPRootPoly k) p.val s≠0) :
    S.card≤Module.finrank (RatFunc (RatFunc K)) (strictTwistedSpan (strictAPRootPoly k) N) := by
  let Q := strictTwistedPoly (strictAPRootPoly k) p.val
  have hQ (s : Fin (n+1)) (hs : s∈S) : Q s≠0 := by
    intro hzero
    apply hS s hs
    rw [strictTwistedRow_poly]
    change algebraMap (RatFunc K)[X] (RatFunc (RatFunc K)) (Q s)=0
    rw [hzero,map_zero]
  apply strictStableRows_support_rank (algebraMap K (RatFunc K) h)
    ((_root_.map_ne_zero (algebraMap K (RatFunc K))).mpr hh) _ hstab Q S hQ
  · intro s hs t ht he
    exact strictTwistedPoly_distinct k hk p.val hp s t (hQ s hs) (hQ t ht) he
  · have he : (fun s=>algebraMap (RatFunc K)[X] (RatFunc (RatFunc K)) (Q s))=
        strictTwistedRow (strictAPRootPoly k) p.val := by
      funext s
      exact (strictTwistedRow_poly _ _ _).symm
    rw [he]
    exact Submodule.subset_span ⟨p,rfl⟩

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictTwistedRow_poly
#print axioms Conjectures.Erdos.P931.strictAPRootPoly_degree
#print axioms Conjectures.Erdos.P931.strictGroupedPoly_degree_bound
#print axioms Conjectures.Erdos.P931.strictTwistedPoly_degree_band
#print axioms Conjectures.Erdos.P931.strictTwistedPoly_distinct
#print axioms Conjectures.Erdos.P931.strictTwistedSpan_stable_support_rank
