module
public import Conjectures.Erdos.P931.LowerEndpointBinomialResidue

/-!
# Actual lower-endpoint shared and exclusive marker geometry

The exact endpoint numerator equality implies that every late
marked root is also early marked. Its true multiplicity is one,
since the early Euler numerator already contains all but one
copies of the early root. At the parameter zero with one pole
the Euler factor instead contains all copies, so no late mark
can occur there. The admissible early-only root has parameter
zero and W=0. The final theorem combines these facts with the
verified binomial-square formula and the actual first fibre trace.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/- Endpoint numerator multiplicity balance, from an actual product
identity with nonzero factors. -/
omit [DecidableEq K] in
theorem endpointNumerator_mult_balance (p q : K[X]) (d e : ℕ)
    (hp : d<p.natDegree) (hq : e<q.natDegree)
    (S T : Finset K) (c a : K) (hc : c≠0)
    (hID : endpointMarkProduct p d S=
      C c*(endpointMarkProduct q e T*endpointEuler p d)) :
    rootMultiplicity a (endpointMarkProduct p d S)=
      rootMultiplicity a (endpointMarkProduct q e T)+
        rootMultiplicity a (endpointEuler p d) := by
  have hQ := endpointMarkProduct_nonzero q e hq T
  have hE := endpointEuler_nonzero p d hp
  have hC : (C c : K[X])≠0 := C_ne_zero.mpr hc
  rw [hID,rootMultiplicity_mul (mul_ne_zero hC (mul_ne_zero hQ hE)),
    rootMultiplicity_C,zero_add,rootMultiplicity_mul (mul_ne_zero hQ hE)]

/- The late root is truly simple, lies in an early marked fibre,
and is not at zero. No late simplicity assumption has been made. -/
omit [DecidableEq K] in
theorem endpointLateRoot_geometry (p q : K[X]) (d e : ℕ)
    (hp : d<p.natDegree) (hq : e<q.natDegree)
    (h0 : 0<d→p.coeff 0≠0) (S T : Finset K) (c a i : K) (hc : c≠0)
    (hi : i∈T) (ha : a∈(fibrePolynomial q e i).roots)
    (hID : endpointMarkProduct p d S=
      C c*(endpointMarkProduct q e T*endpointEuler p d)) :
    a≠0 ∧ rootMultiplicity a (fibrePolynomial q e i)=1 ∧
      ∃ j∈S, a∈(fibrePolynomial p d j).roots := by
  classical
  have hP := endpointMarkProduct_nonzero p d hp S
  have hQ := endpointMarkProduct_nonzero q e hq T
  have hfi := fibrePolynomial_nonzero q e hq i
  have hdiv : fibrePolynomial q e i∣endpointMarkProduct q e T :=
    Finset.dvd_prod_of_mem (fun j=>fibrePolynomial q e j) hi
  have hle := roots.le_of_dvd hQ hdiv
  have hmult : rootMultiplicity a (fibrePolynomial q e i) ≤
      rootMultiplicity a (endpointMarkProduct q e T) := by
    simpa only [count_roots] using (Multiset.le_iff_count.mp hle a)
  have hip : 0<rootMultiplicity a (fibrePolynomial q e i) :=
    (rootMultiplicity_pos hfi).mpr ((mem_roots hfi).mp ha)
  have hb := endpointNumerator_mult_balance p q d e hp hq S T c a hc hID
  have hpp : 0<rootMultiplicity a (endpointMarkProduct p d S) := by omega
  have hpr : a∈(endpointMarkProduct p d S).roots :=
    (mem_roots hP).mpr ((rootMultiplicity_pos hP).mp hpp)
  obtain ⟨j,hj,hja,hm⟩ := endpointMarkProduct_root p d hp h0 S a hpr
  have hlo := endpointEuler_mult_lower p d hp j a hja
  have hne : a≠0 := by
    intro haz
    subst a
    by_cases hd : d=0
    · subst d
      have hz := endpointEuler_zero_mult p hp j hja
      omega
    · exact (fibre_root_nonzero p d (h0 (Nat.pos_of_ne_zero hd))
        (Nat.pos_of_ne_zero hd) j 0 hja) rfl
  refine ⟨hne,?_ ,⟨j,hj,hja⟩⟩
  omega

local notation "ι" => (algebraMap K[X] (RatFunc K))

/- Clear a *given* true rational endpoint identity without
changing its constant; reusable when transporting its other
consequences. -/
omit [CharZero K] [DecidableEq K] in
theorem endpointNumerator_of_ratFunc_identity [IsAlgClosed K]
    (F G : RatFunc K) (S T : Finset K) (c : K)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hend : S.card*F.num.natDegree=T.card*G.num.natDegree+F.num.natDegree)
    (hID : endpointRFProduct F S=ι (C c)*endpointRFProduct G T*endpointRFEuler F) :
    endpointMarkProduct F.num F.denom.natDegree S =
      C c*(endpointMarkProduct G.num G.denom.natDegree T*
        endpointEuler F.num F.denom.natDegree) := by
  let d := F.denom.natDegree
  let e := G.denom.natDegree
  have hden := endpointDenominator_exponent F.num.natDegree G.num.natDegree
    d e S.card T.card hmode hend
  have hfrac := hID
  rw [endpointRFProduct_fraction F hFroots S,endpointRFProduct_fraction G hGroots T,
    endpointRFEuler_fraction F hFroots] at hfrac
  change ι (endpointMarkProduct F.num d S)/ι ((X:K[X])^(d*S.card)) =
    ι (C c)*(ι (endpointMarkProduct G.num e T)/ι ((X:K[X])^(e*T.card)))*
      (ι (endpointEuler F.num d)/ι ((X:K[X])^d)) at hfrac
  apply RatFunc.algebraMap_injective K
  have hn : ι ((X:K[X])^(d*S.card))≠0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr (pow_ne_zero _ X_ne_zero)
  apply (div_left_inj₀ hn).mp
  simp only [hden,pow_add,map_mul] at hfrac ⊢
  rw [mul_assoc (ι (C c)),div_mul_div_comm,← mul_div_assoc] at hfrac
  exact hfrac

/-- Actual marked-point geometry and the normalized square identity
with one constant. The last clause covers an early-only mark and
derives its location and zero contribution. -/
theorem actualEndpointMarkerGeometry [IsAlgClosed K]
    (F G : RatFunc K) (L q : ℕ) (hq : 0<q)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=K) (L+1), a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=K) q, a∈(G.num-C i*G.denom).roots)
    (hend : (L+1)*F.num.natDegree=q*G.num.natDegree+F.num.natDegree) :
    ∃ c : K, c≠0 ∧
      endpointRFProduct F (consecutiveLabels (L+1))=
        ι (C c)*endpointRFProduct G (consecutiveLabels q)*endpointRFEuler F ∧
      (∀ j : ℕ, j ≤ L → ∀ i : ℕ, i<q → ∀ a,
        a∈(F.num-C (j:K)*F.denom).roots →
        a∈(G.num-C (i:K)*G.denom).roots →
        (endpointNormalizedW L q c G a)^2 =
          (Nat.choose (q-1) i:K)^2/
            ((rootMultiplicity a (F.num-C (j:K)*F.denom):K)^2*(Nat.choose L j:K)^2)) ∧
      (∀ i : ℕ, i<q → ∀ a, a∈(G.num-C (i:K)*G.denom).roots →
        a≠0 ∧ rootMultiplicity a (G.num-C (i:K)*G.denom)=1 ∧
          ∃ j : ℕ, j ≤ L ∧ a∈(F.num-C (j:K)*F.denom).roots) ∧
      (∀ j : ℕ, j ≤ L → ∀ a, a∈(F.num-C (j:K)*F.denom).roots →
        (¬∃ i : ℕ, i<q ∧ a∈(G.num-C (i:K)*G.denom).roots) →
        a=0 ∧ endpointNormalizedW L q c G a=0) := by
  let S := consecutiveLabels (K:=K) (L+1)
  let T := consecutiveLabels (K:=K) q
  let d := F.denom.natDegree
  let e := G.denom.natDegree
  have hdenF : F.denom=X^d := ratFunc_denom_eq_X_pow F hFroots
  have hdenG : G.denom=X^e := ratFunc_denom_eq_X_pow G hGroots
  have hend' : S.card*F.num.natDegree=T.card*G.num.natDegree+F.num.natDegree := by
    simpa only [S,T,consecutiveLabels_card] using hend
  obtain ⟨c,hc,hID,hW⟩ := actualRatFunc_endpoint_binomial_square F G L q hq
    hFroots hGroots hF hG hmode hshare hend
  have hnum := endpointNumerator_of_ratFunc_identity F G S T c hFroots hGroots hmode hend' hID
  refine ⟨c,hc,hID,hW,?_ ,?_⟩
  · intro i hi a ha
    have hi' : (i:K)∈T := consecutiveLabels_mem_cast i q hi
    have hra : a∈(fibrePolynomial G.num e (i:K)).roots := by rwa [fibrePolynomial,← hdenG]
    obtain ⟨hne,hm,j,hj,hra'⟩ := endpointLateRoot_geometry F.num G.num d e hF hG
      (ratFunc_num_constant_ne_zero F hFroots) S T c a (i:K) hc hi' hra hnum
    obtain ⟨j',hj',hcast⟩ := Finset.mem_image.mp hj
    refine ⟨hne,?_ ,j',by have := Finset.mem_range.mp hj'; omega,?_⟩
    · rwa [hdenG,← fibrePolynomial]
    · rwa [hdenF,← fibrePolynomial,hcast]
  · intro j hj a ha hnone
    have hj' : (j:K)∈S := consecutiveLabels_mem_cast j (L+1) (by omega)
    have haz : a=0 := by
      by_contra! hne
      obtain ⟨i,hi,hri⟩ := hshare a hne ⟨(j:K),hj',ha⟩
      obtain ⟨i',hi',hcast⟩ := Finset.mem_image.mp hi
      exact hnone ⟨i',Finset.mem_range.mp hi',by rwa [hcast]⟩
    subst a
    have hd : d=0 := by
      by_contra! hne
      have hr : (0:K)∈(fibrePolynomial F.num d (j:K)).roots :=
        by rwa [fibrePolynomial,← hdenF]
      exact (fibre_root_nonzero F.num d (ratFunc_num_constant_ne_zero F hFroots
        (Nat.pos_of_ne_zero hne)) (Nat.pos_of_ne_zero hne) (j:K) 0 hr) rfl
    have he : G.denom.natDegree=0 := by
      rcases hmode with ⟨_,he⟩|⟨hM,_⟩
      · exact he
      · change F.num.natDegree=2*d at hM
        change d<F.num.natDegree at hF
        omega
    exact ⟨rfl,by simp [endpointNormalizedW,endpointEulerAt,endpointEuler,he]⟩

/-- Exact first trace, regrouped over the actual shared roots.
The inner sum selects a true late fibre containing the early root,
and is zero on an early-exclusive root. The terminal theorem of
the local module ensures the very same c and no new residue
hypothesis. -/
theorem actualFirstTrace_shared [IsAlgClosed K]
    (F G : RatFunc K) (L q : ℕ) (hq : 0<q)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=K) (L+1), a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=K) q, a∈(G.num-C i*G.denom).roots)
    (hend : (L+1)*F.num.natDegree=q*G.num.natDegree+F.num.natDegree) :
    ∃ c : K, ∃ P : K[X], c≠0 ∧
      endpointRFProduct F (consecutiveLabels (L+1))=
        ι (C c)*endpointRFProduct G (consecutiveLabels q)*endpointRFEuler F ∧
      F.num.natDegree*P.natDegree ≤ 2*G.num.natDegree ∧
      (∀ v, P.eval v =
        ∑ a∈(F.num-C v*F.denom).roots.toFinset,
          (rootMultiplicity a (F.num-C v*F.denom):K)*(endpointNormalizedW L q c G a)^2) ∧
      ∀ j : ℕ, j ≤ L →
        (Nat.choose L j:K)^2*P.eval (j:K) =
          ∑ a∈(F.num-C (j:K)*F.denom).roots.toFinset,
            ∑ i∈Finset.range q,
              if a∈(G.num-C (i:K)*G.denom).roots then
                (Nat.choose (q-1) i:K)^2/(rootMultiplicity a (F.num-C (j:K)*F.denom):K)
              else 0 := by
  obtain ⟨c,hc,hID,hW,hLate,hzero⟩ := actualEndpointMarkerGeometry F G L q hq
    hFroots hGroots hF hG hmode hshare hend
  obtain ⟨P,hP,hEval⟩ := actualWTrace_degree F G (((q-1).factorial:K)/(L.factorial:K)*c)
    hFroots hF hG hmode
  have hEval' : ∀ v, P.eval v =
      ∑ a∈(F.num-C v*F.denom).roots.toFinset,
        (rootMultiplicity a (F.num-C v*F.denom):K)*(endpointNormalizedW L q c G a)^2 := hEval
  refine ⟨c,P,hc,hID,hP,hEval',?_⟩
  intro j hj
  rw [hEval',Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' := Multiset.mem_toFinset.mp ha
  let m := (rootMultiplicity a (F.num-C (j:K)*F.denom):K)
  let Cj := (Nat.choose L j:K)
  let d := F.denom.natDegree
  let e := G.denom.natDegree
  have hdenF : F.denom=X^d := ratFunc_denom_eq_X_pow F hFroots
  have hdenG : G.denom=X^e := ratFunc_denom_eq_X_pow G hGroots
  have hf0 : F.num-C (j:K)*F.denom≠0 := by
    rw [hdenF,← fibrePolynomial]
    exact fibrePolynomial_nonzero F.num d hF (j:K)
  have hm : m≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt
    ((rootMultiplicity_pos hf0).mpr ((mem_roots hf0).mp ha')))
  have hchoose : Cj≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hj))
  change Cj^2*(m*(endpointNormalizedW L q c G a)^2) =
    ∑ i∈Finset.range q,
      if a∈(G.num-C (i:K)*G.denom).roots then (Nat.choose (q-1) i:K)^2/m else 0
  by_cases hlate : ∃ i : ℕ, i<q ∧ a∈(G.num-C (i:K)*G.denom).roots
  · obtain ⟨i,hi,hri⟩ := hlate
    have hsum : (∑ i'∈Finset.range q,
        if a∈(G.num-C (i':K)*G.denom).roots then (Nat.choose (q-1) i':K)^2/m else 0) =
        (Nat.choose (q-1) i:K)^2/m := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
      · rw [ite_eq_left hri]
      · intro i' _ hne
        apply ite_eq_right
        intro hri'
        have hane := (hLate i hi a hri).1
        have hr : a∈(fibrePolynomial G.num e (i:K)).roots :=
          by rwa [fibrePolynomial,← hdenG]
        have hr' : a∈(fibrePolynomial G.num e (i':K)).roots :=
          by rwa [fibrePolynomial,← hdenG]
        exact hne (Nat.cast_injective (fibreLabel_unique G.num e hG a (i':K) (i:K)
          (pow_ne_zero _ hane) hr' hr))
    have hpoint := hW j hj i hi a ha' hri
    change (endpointNormalizedW L q c G a)^2=(Nat.choose (q-1) i:K)^2/(m^2*Cj^2) at hpoint
    rw [hpoint,hsum]
    field_simp [hm,hchoose]
  · have hz := (hzero j hj a ha' hlate).2
    simp only [hz,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    exact ite_eq_right (fun hr => hlate ⟨i,Finset.mem_range.mp hi,hr⟩)

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNumerator_mult_balance
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointLateRoot_geometry
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNumerator_of_ratFunc_identity
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualEndpointMarkerGeometry
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualFirstTrace_shared
