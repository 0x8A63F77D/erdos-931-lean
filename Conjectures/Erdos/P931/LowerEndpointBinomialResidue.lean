module
public import Conjectures.Erdos.P931.LowerEndpointLocalResidue

/-!
# Consecutive-label factorials and normalized W² at actual shared points

For the labels 0,…,N, the product of the differences from j to the
other labels equals (-1)^(N-j) j! (N-j)!. This is proved by splitting
off the actual largest label, not by a precomputed table. The
factorial formula and binomial identity remove the common scalar in
the endpoint residue. The final theorem starts from the same actual
RatFunc endpoint hypotheses and true finite fibre roots as the
already verified local comparison.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial FiberNewtonTrace
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- q consecutive labels starting with zero, embedded in the
coefficient field. -/
def consecutiveLabels (q : ℕ) : Finset K :=
  (Finset.range q).image (fun n : ℕ => (n:K))

omit [CharZero K] in
theorem consecutiveLabels_succ (q : ℕ) :
    consecutiveLabels (K:=K) (q+1) =
      insert (q:K) (consecutiveLabels q) := by
  unfold consecutiveLabels
  rw [Finset.range_add_one,Finset.image_insert]

omit [CharZero K] in
theorem consecutiveLabels_mem_cast (j q : ℕ) (hj : j<q) :
    (j:K)∈consecutiveLabels q :=
  Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩

theorem consecutiveLabels_top_notMem (q : ℕ) :
    (q:K)∉consecutiveLabels q := by
  intro h
  obtain ⟨j,hj,hcast⟩ := Finset.mem_image.mp h
  exact (Nat.ne_of_lt (Finset.mem_range.mp hj)) (Nat.cast_injective hcast)

theorem consecutiveLabels_card (q : ℕ) :
    (consecutiveLabels (K:=K) q).card=q := by
  rw [consecutiveLabels,Finset.card_image_of_injective _ Nat.cast_injective,
    Finset.card_range]

omit [DecidableEq K] in
theorem descendingRangeProduct (n : ℕ) :
    ∏ i ∈ Finset.range n, ((n:K)-(i:K)) = (n.factorial:K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ' (fun i : ℕ => ((n+1:ℕ):K)-(i:K)) n]
    have h : (∏ i ∈ Finset.range n, (((n+1:ℕ):K)-((i+1:ℕ):K))) =
        ∏ i ∈ Finset.range n, ((n:K)-(i:K)) := by
      apply Finset.prod_congr rfl
      intro i _
      push_cast
      ring
    rw [h,ih,Nat.factorial_succ]
    push_cast
    ring

/-- The actual erased product for the label j, where r is the number
of larger labels. This induction keeps the set of earlier labels
and the distinguished label fixed. -/
theorem endpointLabelFactor_consecutive (j r : ℕ) :
    endpointLabelFactor (consecutiveLabels (K:=K) (j+r+1)) (j:K) =
      (-1:K)^r*(j.factorial:K)*(r.factorial:K) := by
  induction r with
  | zero =>
    simp only [Nat.add_zero,pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,mul_one]
    have hErase : (consecutiveLabels (K:=K) (j+1)).erase (j:K) =
        consecutiveLabels j := by
      rw [consecutiveLabels_succ]
      ext a
      simp only [Finset.mem_erase,Finset.mem_insert]
      constructor
      · rintro ⟨hne, heq | hm⟩
        · exact (hne heq).elim
        · exact hm
      · intro hm
        refine ⟨?_ ,Or.inr hm⟩
        intro heq
        subst a
        exact consecutiveLabels_top_notMem j hm
    rw [endpointLabelFactor,hErase,consecutiveLabels,
      Finset.prod_image (fun _ _ _ _ h => Nat.cast_injective h)]
    exact descendingRangeProduct j
  | succ r ih =>
    let q := j+r+1
    have htop : (q:K)≠(j:K) := by
      intro h
      have h' : q=j := Nat.cast_injective h
      dsimp only [q] at h'
      omega
    have hnot : (q:K)∉consecutiveLabels q := consecutiveLabels_top_notMem q
    have herase : (insert (q:K) (consecutiveLabels q)).erase (j:K) =
        insert (q:K) ((consecutiveLabels q).erase (j:K)) := by
      ext a
      simp only [Finset.mem_erase,Finset.mem_insert]
      constructor
      · rintro ⟨hne, heq | hm⟩
        · exact Or.inl heq
        · exact Or.inr ⟨hne,hm⟩
      · rintro (heq | ⟨hne,hm⟩)
        · exact ⟨fun he => htop (heq.symm.trans he),Or.inl heq⟩
        · exact ⟨hne,Or.inr hm⟩
    have hno : (q:K)∉(consecutiveLabels q).erase (j:K) :=
      fun h => hnot (Finset.mem_of_mem_erase h)
    unfold endpointLabelFactor at ih ⊢
    rw [show j+(r+1)+1=q+1 by rfl,consecutiveLabels_succ,herase,
      Finset.prod_insert hno,show q=j+r+1 by rfl,ih,Nat.factorial_succ,pow_succ]
    push_cast
    ring

/-- Squared factorial/binomial identity for the true label factor. -/
theorem endpointLabelFactor_choose_sq (n j : ℕ) (hj : j ≤ n) :
    (endpointLabelFactor (consecutiveLabels (K:=K) (n+1)) (j:K)*
      (Nat.choose n j:K))^2=(n.factorial:K)^2 := by
  have h := endpointLabelFactor_consecutive (K:=K) j (n-j)
  rw [Nat.add_sub_of_le hj] at h
  have hchoose : (Nat.choose n j:K)*(j.factorial:K)*((n-j).factorial:K) =
      (n.factorial:K) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hsign : ((-1:K)^(n-j))^2=1 := by
    rw [← pow_mul,Nat.mul_comm (n-j) 2,pow_mul]
    simp
  calc
    _ = ((-1:K)^(n-j)*((Nat.choose n j:K)*(j.factorial:K)*
        ((n-j).factorial:K)))^2 := by rw [h]; ring
    _ = _ := by rw [hchoose,mul_pow,hsign,one_mul]

/-- The paper's common scalar W=((q-1)!/L!) c·tG'. -/
def endpointNormalizedW (L q : ℕ) (c : K) (G : RatFunc K) (a : K) : K :=
  ((q-1).factorial:K)/(L.factorial:K)*c*endpointEulerAt G a

/-- The normalized square, with all denominators accounted for.
The sole local equality is the residue established by
actualRatFunc_endpoint_residue; no numeric identity is assumed. -/
theorem endpointResidue_normalized_square (L n j i : ℕ) (hj : j ≤ L) (hi : i ≤ n)
    (c m u : K) (hm : m≠0)
    (h : endpointLabelFactor (consecutiveLabels (K:=K) (L+1)) (j:K) =
      c*m*endpointLabelFactor (consecutiveLabels (n+1)) (i:K)*u) :
    ((n.factorial:K)/(L.factorial:K)*c*u)^2 =
      (Nat.choose n i:K)^2/(m^2*(Nat.choose L j:K)^2) := by
  let A := (L.factorial:K)
  let B := (n.factorial:K)
  let Cj := (Nat.choose L j:K)
  let Bi := (Nat.choose n i:K)
  let H := endpointLabelFactor (consecutiveLabels (K:=K) (L+1)) (j:K)
  let J := endpointLabelFactor (consecutiveLabels (K:=K) (n+1)) (i:K)
  have hH : (H*Cj)^2=A^2 := endpointLabelFactor_choose_sq L j hj
  have hJ : (J*Bi)^2=B^2 := endpointLabelFactor_choose_sq n i hi
  have hA : A≠0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L)
  have hC : Cj≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hj))
  change H=c*m*J*u at h
  have hprod : A^2*Bi^2=(B*c*u)^2*(m*Cj)^2 := by
    calc
      _ = (H*Cj)^2*Bi^2 := by rw [hH]
      _ = (c*m*u*Cj)^2*(J*Bi)^2 := by rw [h]; ring
      _ = _ := by rw [hJ]; ring
  change (B/A*c*u)^2=Bi^2/(m^2*Cj^2)
  field_simp [hA,hC,hm]
  linear_combination -hprod

local notation "ι" => (algebraMap K[X] (RatFunc K))

/-- The very same actual rational endpoint constant now gives the
binomial-square point formula at all actual shared marks of the
consecutive labels. Early multiplicity is the actual root count,
never a supplied multiplicity symbol. -/
theorem actualRatFunc_endpoint_binomial_square [IsAlgClosed K]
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
      ∀ j : ℕ, j ≤ L → ∀ i : ℕ, i<q → ∀ a,
        a∈(F.num-C (j:K)*F.denom).roots →
        a∈(G.num-C (i:K)*G.denom).roots →
        (endpointNormalizedW L q c G a)^2 =
          (Nat.choose (q-1) i:K)^2/
            ((rootMultiplicity a (F.num-C (j:K)*F.denom):K)^2*(Nat.choose L j:K)^2) := by
  let S := consecutiveLabels (K:=K) (L+1)
  let T := consecutiveLabels (K:=K) q
  have hend' : S.card*F.num.natDegree=T.card*G.num.natDegree+F.num.natDegree := by
    simpa only [S,T,consecutiveLabels_card] using hend
  obtain ⟨c,hc,hID,hres⟩ := actualRatFunc_endpoint_residue F G S T hFroots hGroots
    hF hG hmode hshare hend'
  refine ⟨c,hc,hID,?_⟩
  intro j hj i hi a ha hb
  have hj' : (j:K)∈S := consecutiveLabels_mem_cast j (L+1) (by omega)
  have hi' : (i:K)∈T := consecutiveLabels_mem_cast i q hi
  have hh := hres (j:K) hj' (i:K) hi' a ha hb
  have hf0 : F.num-C (j:K)*F.denom≠0 := by
    let d := F.denom.natDegree
    have hfden : F.denom=X^d := ratFunc_denom_eq_X_pow F hFroots
    rw [hfden,← fibrePolynomial]
    exact fibrePolynomial_nonzero F.num d hF (j:K)
  have hm : 0<rootMultiplicity a (F.num-C (j:K)*F.denom) :=
    (rootMultiplicity_pos hf0).mpr ((mem_roots hf0).mp ha)
  have hn : (rootMultiplicity a (F.num-C (j:K)*F.denom):K)≠0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hpoint : endpointLabelFactor (consecutiveLabels (K:=K) (L+1)) (j:K) =
      c*(rootMultiplicity a (F.num-C (j:K)*F.denom):K)*
      endpointLabelFactor (consecutiveLabels ((q-1)+1)) (i:K)*endpointEulerAt G a := by
    rwa [show q-1+1=q by omega]
  exact endpointResidue_normalized_square L (q-1) j i hj (by omega) c _ _ hn hpoint

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.consecutiveLabels_card
#print axioms Conjectures.Erdos.P931.LowerEndpoint.descendingRangeProduct
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointLabelFactor_consecutive
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointLabelFactor_choose_sq
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointResidue_normalized_square
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualRatFunc_endpoint_binomial_square
