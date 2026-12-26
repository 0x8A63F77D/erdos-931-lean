module
public import Conjectures.Erdos.P931.LowerEndpointInterpolationMoments
public import Conjectures.Erdos.P931.LowerEndpointLongTraceBounds

/-! Actual lower-endpoint finite interpolation contradiction. -/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators
noncomputable section

theorem interpolationNode_le (q L j : ℕ) (hj : j∈lowerNodes q L) : j≤L := by
  unfold lowerNodes at hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  have hi' := List.mem_range.mp hi
  have hs : L/2-L/q≤L/2 := Nat.sub_le _ _
  have hhalf : L/2≤L := Nat.div_le_self _ _
  change L/2-L/q+i≤L
  omega

theorem interpolationMagnitude_nonneg (q L j : ℕ) : 0 ≤ interpolationMagnitude q L j := by
  have hf (k : ℕ) : 0 ≤ interpolationFactor L j k := by
    unfold interpolationFactor
    positivity
  have hp (ns : List ℕ) : 0≤(ns.map (interpolationFactor L j)).prod := by
    induction ns with
    | nil => simp
    | cons k ns ih =>
      simpa only [List.map_cons,List.prod_cons] using mul_nonneg (hf k) ih
  exact hp _

private theorem mapSum_mul {α : Type*} (xs : List α) (c : ℚ) (f : α→ℚ) :
    (xs.map (fun x=>c*f x)).sum=c*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,mul_add]

private theorem mapSum_mono {α : Type*} (xs : List α) (f g : α→ℚ)
    (hle : ∀ x∈xs, f x≤g x) : (xs.map f).sum≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (hle _ (by simp)) (ih (fun y hy => hle _ (by simp [hy])))

private theorem mapSum_filter {α : Type*} (xs : List α) (p : α→Bool) (f : α→ℚ) :
    (xs.map (fun x => if p x then f x else 0)).sum=((xs.filter p).map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h,ih]

private theorem mapSum_mul_finSum {α : Type*} (xs : List α) (N : ℕ)
    (c : α→ℚ) (f : α→ℕ→ℚ) :
    (xs.map (fun x=>c x*(∑ n∈Finset.range N,f x n))).sum =
      ∑ n∈Finset.range N, (xs.map (fun x=>c x*f x n)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,Finset.mul_sum,Finset.sum_add_distrib]

private theorem interpolationFunctional_mul (q L : ℕ) (c : ℚ) (f : ℕ→ℚ) :
    interpolationFunctional q L (fun j => c*f j)=c*interpolationFunctional q L f := by
  unfold interpolationFunctional
  simp_rw [show ∀ j, interpolationSignWeight q L j * (c*f j)=
    c*(interpolationSignWeight q L j*f j) by intro j; ring]
  exact mapSum_mul _ _ _

theorem interpolationFunctional_positive (q L : ℕ) :
    centralWeight q * ((lowerNodes q L).map (interpolationPositiveWeight q L)).sum =
      interpolationBound q L := by
  unfold interpolationBound interpolationPositiveWeight
  congr 1
  simpa only [interpolationMagnitude,decide_eq_true_eq] using
    (mapSum_filter (lowerNodes q L) (fun j => decide ((j-(L/2-L/q))%2=0))
      (fun j => interpolationMagnitude q L j/(binom L j:ℚ)^2))

/-- The actual node symmetry turns arbitrary T into a sum of reflected
monomials, without requiring T to be one of any finite list. -/
theorem reflectedTrace_eval (T : ℚ[X]) (L j N : ℕ)
    (hdeg : T.natDegree<N) (hj : j≤L)
    (hsym : ∀ j : ℕ,j≤L → T.eval (j:ℚ)=T.eval ((L-j:ℕ):ℚ)) :
    T.eval (j:ℚ)=∑ n∈Finset.range N,T.coeff n*reflectedPower L j n := by
  calc
    _ = (T.eval (j:ℚ)+T.eval ((L-j:ℕ):ℚ))/2 := by rw [← hsym j hj]; ring
    _ = _ := by
      rw [Polynomial.eval_eq_sum_range' hdeg,Polynomial.eval_eq_sum_range' hdeg]
      rw [← Finset.sum_add_distrib,Finset.sum_div]
      apply Finset.sum_congr rfl
      intro n hn
      unfold reflectedPower
      ring

theorem interpolationTrace_exact (r : InterpRow) (hr : r∈interpRows)
    (L : ℕ) (hL : L∈interpLengths r) (T : ℚ[X])
    (hdeg : T.natDegree≤2*L/r.q)
    (hsym : ∀ j : ℕ,j≤L → T.eval (j:ℚ)=T.eval ((L-j:ℕ):ℚ)) :
    interpolationFunctional r.q L (fun j => T.eval (j:ℚ))=T.eval 0 := by
  let N := 2*L/r.q+1
  have hd : T.natDegree<N := by dsimp [N]; omega
  calc
    _ = interpolationFunctional r.q L
        (fun j => ∑ n∈Finset.range N,T.coeff n*reflectedPower L j n) := by
      unfold interpolationFunctional
      congr 1
      apply List.map_congr_left
      intro j hj
      exact congrArg (fun v=>interpolationSignWeight r.q L j*v)
        (reflectedTrace_eval T L j N hd (interpolationNode_le _ _ _ hj) hsym)
    _ = ∑ n∈Finset.range N,interpolationFunctional r.q L
        (fun j=>T.coeff n*reflectedPower L j n) :=
      mapSum_mul_finSum _ _ _ _
    _ = ∑ n∈Finset.range N,T.coeff n*reflectedPower L 0 n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [interpolationFunctional_mul,interpolationMoment_exact r hr L hL n
        (by have hh := Finset.mem_range.mp hn; dsimp [N] at hh; omega)]
    _ = T.eval 0 := by
      symm
      simpa only [Nat.cast_zero] using reflectedTrace_eval T L 0 N hd (Nat.zero_le _) hsym

theorem interpolationTerm_le (q L j : ℕ) (M Tj : ℚ) (hj : j≤L)
    (hT : 0≤Tj) (hupper : (Nat.choose L j:ℚ)^2*Tj≤M*centralWeight q) :
    interpolationSignWeight q L j*Tj≤
      (M*centralWeight q)*interpolationPositiveWeight q L j := by
  have hmag := interpolationMagnitude_nonneg q L j
  have hb : (0:ℚ)<(binom L j:ℚ)^2 := by
    rw [binom_eq_choose]
    have hb := Nat.choose_pos hj
    positivity
  rw [← binom_eq_choose] at hupper
  have hu : Tj≤M*centralWeight q/(binom L j:ℚ)^2 := by
    apply (le_div_iff₀ hb).mpr
    simpa only [mul_comm Tj] using hupper
  unfold interpolationSignWeight interpolationPositiveWeight
  split_ifs with h
  · calc
      _ ≤ interpolationMagnitude q L j*(M*centralWeight q/(binom L j:ℚ)^2) :=
        mul_le_mul_of_nonneg_left hu hmag
      _ = _ := by ring
  · simp only [mul_zero,neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hmag hT)

/-- Transfer the exact interpolation bound to the actual symmetric
trace with all node bounds, and use the original checked inequality. -/
theorem interpolationTrace_contradiction (r : InterpRow) (hr : r∈interpRows)
    (L : ℕ) (hL : interpStart r≤L) (hcut : L<r.cutoff)
    (T : ℚ[X]) (M : ℚ) (hM : 0<M)
    (hdeg : T.natDegree≤2*L/r.q)
    (hsym : ∀ j : ℕ,j≤L → T.eval (j:ℚ)=T.eval ((L-j:ℕ):ℚ))
    (hzero : M/4≤T.eval 0)
    (hnode : ∀ j : ℕ,j≤L → 0≤T.eval (j:ℚ) ∧
      (Nat.choose L j:ℚ)^2*T.eval (j:ℚ)≤M*centralWeight r.q) : False := by
  have hLs := (interpLengths_mem r L).mpr ⟨hL,hcut⟩
  have h : T.eval 0≤M*interpolationBound r.q L := by
    calc
      _ = interpolationFunctional r.q L (fun j => T.eval (j:ℚ)) :=
        (interpolationTrace_exact r hr L hLs T hdeg hsym).symm
      _ ≤ ((lowerNodes r.q L).map (fun j =>
        (M*centralWeight r.q)*interpolationPositiveWeight r.q L j)).sum := by
        unfold interpolationFunctional
        apply mapSum_mono
        intro j hj
        have hj' := interpolationNode_le _ _ _ hj
        exact interpolationTerm_le _ _ _ _ _ hj' (hnode j hj').1 (hnode j hj').2
      _ = M*interpolationBound r.q L := by
        rw [mapSum_mul,mul_assoc,interpolationFunctional_positive]
  have hm : M*((1:ℚ)/4)≤M*interpolationBound r.q L := by
    rw [show M*((1:ℚ)/4)=M/4 by ring]
    exact hzero.trans h
  apply interpolation_contradiction r hr L hL hcut
  by_contra! hbad
  exact (not_lt_of_ge hm) (mul_lt_mul_of_pos_left hbad hM)

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- Every one of the 104 finite interpolation lengths is excluded from
the actual normalized RatFunc model; the trace is constructed from
the original sharing and pole hypotheses. -/
theorem actualRatFunc_lowerEndpoint_interpolation [IsAlgClosed K]
    (F G : RatFunc K) (r : InterpRow) (hr : r∈interpRows) (L : ℕ)
    (hL : interpStart r≤L) (hcut : L<r.cutoff)
    (hq : 3≤r.q)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=K) (L+1), a∈(F.num-C j*F.denom).roots) →
      ∃ i∈consecutiveLabels (K:=K) r.q, a∈(G.num-C i*G.denom).roots)
    (hend : (L+1)*F.num.natDegree=r.q*G.num.natDegree+F.num.natDegree) :
    False := by
  have hL0 : 0<L := by
    unfold interpStart at hL
    omega
  have hM : 0<F.num.natDegree := by omega
  have hD : 0<G.num.natDegree := by omega
  obtain ⟨data⟩ := actualEndpointGridData F G L r.q (by omega)
    hFroots hGroots hF hG hmode hshare hend
  have heq : L*F.num.natDegree=r.q*G.num.natDegree := by
    rw [Nat.add_mul,one_mul] at hend
    omega
  obtain ⟨T,hdeg,_,hsym,hzero,hnode,_⟩ := endpointGrid_longTraceBounds
    data hq hL0 hM hD heq
  exact interpolationTrace_contradiction r hr L hL hcut T _
    (by exact_mod_cast hM) hdeg hsym hzero hnode

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.interpolationNode_le
#print axioms Conjectures.Erdos.P931.LowerEndpoint.interpolationMagnitude_nonneg
#print axioms Conjectures.Erdos.P931.LowerEndpoint.interpolationFunctional_positive
#print axioms Conjectures.Erdos.P931.LowerEndpoint.reflectedTrace_eval
#print axioms Conjectures.Erdos.P931.LowerEndpoint.interpolationTrace_exact
#print axioms Conjectures.Erdos.P931.LowerEndpoint.interpolationTerm_le
#print axioms Conjectures.Erdos.P931.LowerEndpoint.interpolationTrace_contradiction
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualRatFunc_lowerEndpoint_interpolation
