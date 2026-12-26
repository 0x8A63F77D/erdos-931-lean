module
public import Erdos931.Geometry.Interior.StrictInteriorShiftRows
public import Erdos931.Geometry.Interior.StrictInteriorRowDimension

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K]

@[expose] def strictAPLabel (k i : ℕ) : K := 2*(i:K)+1-(k:K)
@[expose] def strictAPRootPoly (k : ℕ) : K[X] :=
  ∏ i ∈ Finset.range k, (X-C (strictAPLabel k i))

/-- Exact cancellation of the overlapping factors in a step-two
translation of the entire early label polynomial. -/
theorem strictAPRootPoly_shift_pos (k : ℕ) :
    taylor (2:K) (strictAPRootPoly k)*(X-C ((k:K)-1))=
      strictAPRootPoly k*(X-C (-(k:K)-1)) := by
  cases k with
  | zero => simp [strictAPRootPoly]
  | succ n =>
    let f (i : ℕ) : K[X] := X-C (strictAPLabel (n+1) i)
    let g (i : ℕ) : K[X] := (f i).comp (X+C 2)
    have he (i : ℕ) : g (i+1)=f i := by
      simp only [g,f,sub_comp,X_comp,C_comp,strictAPLabel,Nat.cast_add,Nat.cast_one]
      rw [add_sub_assoc,← C_sub,sub_eq_add_neg X,← map_neg]
      congr 2
      ring
    have h0 : g 0=X-C (-((n+1:ℕ):K)-1) := by
      simp only [g,f,sub_comp,X_comp,C_comp,strictAPLabel,Nat.cast_zero,mul_zero,zero_add]
      rw [add_sub_assoc,← C_sub,sub_eq_add_neg X,← map_neg]
      congr 2
      ring
    have hn : f n=X-C (((n+1:ℕ):K)-1) := by
      simp only [f,strictAPLabel,Nat.cast_add,Nat.cast_one]
      congr 2
      ring
    unfold strictAPRootPoly
    rw [taylor_apply,prod_comp]
    change (∏ i∈Finset.range (n+1),g i)*(X-C (((n+1:ℕ):K)-1))=
      (∏ i∈Finset.range (n+1),f i)*(X-C (-((n+1:ℕ):K)-1))
    rw [Finset.prod_range_succ' g n,Finset.prod_range_succ f n]
    simp_rw [he,h0,hn]
    ring

theorem strictAPRootPoly_shift_neg (k : ℕ) :
    taylor (-2:K) (strictAPRootPoly k)*(X-C (1-(k:K)))=
      strictAPRootPoly k*(X-C ((k:K)+1)) := by
  cases k with
  | zero => simp [strictAPRootPoly]
  | succ n =>
    let f (i : ℕ) : K[X] := X-C (strictAPLabel (n+1) i)
    let g (i : ℕ) : K[X] := (f i).comp (X+C (-2))
    have he (i : ℕ) : g i=f (i+1) := by
      simp only [g,f,sub_comp,X_comp,C_comp,strictAPLabel,Nat.cast_add,Nat.cast_one]
      rw [add_sub_assoc,← C_sub,sub_eq_add_neg X,← map_neg]
      congr 2
      ring
    have h0 : f 0=X-C (1-((n+1:ℕ):K)) := by simp [f,strictAPLabel]
    have hn : g n=X-C (((n+1:ℕ):K)+1) := by
      rw [he]
      simp only [f,strictAPLabel,Nat.cast_add,Nat.cast_one]
      congr 2
      ring
    unfold strictAPRootPoly
    rw [taylor_apply,prod_comp]
    change (∏ i∈Finset.range (n+1),g i)*(X-C (1-((n+1:ℕ):K)))=
      (∏ i∈Finset.range (n+1),f i)*(X-C (((n+1:ℕ):K)+1))
    rw [Finset.prod_range_succ g n,Finset.prod_range_succ' f n,hn,h0]
    simp_rw [he]
    ring

variable [DecidableEq K]

@[expose] def strictAPLabels (k : ℕ) : Finset K :=
  (Finset.range k).image (strictAPLabel k)

theorem strictAPRootPoly_eval (k : ℕ) (x : K)
    (hx : x∈strictAPLabels k) : (strictAPRootPoly k : K[X]).eval x=0 := by
  unfold strictAPLabels at hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  unfold strictAPRootPoly
  rw [eval_prod]
  exact Finset.prod_eq_zero hi (by simp)

theorem strictAP_neighbor_pos (k : ℕ) (x : K)
    (hx : x∈strictAPLabels k) : x=(k:K)-1 ∨ x+2∈strictAPLabels k := by
  unfold strictAPLabels at hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  have ht := Finset.mem_range.mp hi
  by_cases hj : i+1<k
  · right
    refine Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr hj,?_⟩
    simp [strictAPLabel,Nat.cast_add]
    ring
  · left
    have he : i+1=k := by omega
    rw [← he]
    simp [strictAPLabel,Nat.cast_add]
    ring

theorem strictAP_neighbor_neg (k : ℕ) (x : K)
    (hx : x∈strictAPLabels k) : x=1-(k:K) ∨ x+(-2)∈strictAPLabels k := by
  unfold strictAPLabels at hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  have ht := Finset.mem_range.mp hi
  by_cases hj : i=0
  · left
    subst i
    simp [strictAPLabel]
  · right
    refine Finset.mem_image.mpr ⟨i-1,Finset.mem_range.mpr (by omega),?_⟩
    simp only [strictAPLabel,Nat.cast_sub (show 1 ≤ i by omega),Nat.cast_one]
    ring

omit [DecidableEq K] in
/-- Residues transport by the differentiated exact H identity.
This holds for the actual root-polynomial derivatives, not an
independently chosen set of grid coordinates. -/
theorem strictAP_derivative_transport (H : K[X]) (x h a b : K)
    (hH : taylor h H*(X-C b)=H*(X-C a))
    (hx : H.eval x=0) (hx' : H.eval (x+h)=0) (hb : x-b≠0) :
    H.derivative.eval (x+h)=(x-a)/(x-b)*H.derivative.eval x := by
  have he := congrArg (fun p : K[X]=>p.derivative.eval x) hH
  simp only [derivative_mul,eval_add,eval_mul,derivative_sub,derivative_X,derivative_C,
    sub_zero,taylor_apply,derivative_comp,derivative_add,add_zero,
    eval_comp,eval_X,eval_C,eval_sub,hx,hx',mul_one,one_mul] at he
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff hb).mpr (by rw [mul_comm (x-a)]; exact he)

@[expose] def strictAPResidue (k l : ℕ) (x y : K) : K :=
  (strictAPRootPoly k : K[X]).derivative.eval x /
    (strictAPRootPoly l : K[X]).derivative.eval y

/-- Both actual AP shifts preserve the first-order interpolation grid
of the true logarithmic differential residues. -/
theorem strictGridShift_AP_pos {n m : ℕ} (k l : ℕ)
    (p : StrictShiftIndex n m → K[X])
    (hp : ∀ x∈strictAPLabels k,∀ y∈strictAPLabels l,
      strictGridValue p x y (strictAPResidue k l x y)=0) :
    ∀ x∈strictAPLabels k,∀ y∈strictAPLabels l,
      strictGridValue (strictGridShift (2:K) (-(k:K)-1) ((k:K)-1) p) x y
        (strictAPResidue k l x y)=0 := by
  apply strictGridShift_preserves (strictAPLabels k) (strictAPLabels l) (strictAPResidue k l)
  · intro x hx y hy
    by_cases hb : x=(k:K)-1
    · exact Or.inl hb
    · have hmem := (strictAP_neighbor_pos k x hx).resolve_left hb
      refine Or.inr ⟨hmem,?_⟩
      have he := strictAP_derivative_transport (strictAPRootPoly k) x
        2 (-(k:K)-1) ((k:K)-1) (strictAPRootPoly_shift_pos k)
        (strictAPRootPoly_eval k x hx) (strictAPRootPoly_eval k _ hmem)
        (sub_ne_zero.mpr hb)
      unfold strictAPResidue
      rw [he,mul_div_assoc]
  · exact hp

theorem strictGridShift_AP_neg {n m : ℕ} (k l : ℕ)
    (p : StrictShiftIndex n m → K[X])
    (hp : ∀ x∈strictAPLabels k,∀ y∈strictAPLabels l,
      strictGridValue p x y (strictAPResidue k l x y)=0) :
    ∀ x∈strictAPLabels k,∀ y∈strictAPLabels l,
      strictGridValue (strictGridShift (-2:K) ((k:K)+1) (1-(k:K)) p) x y
        (strictAPResidue k l x y)=0 := by
  apply strictGridShift_preserves (strictAPLabels k) (strictAPLabels l) (strictAPResidue k l)
  · intro x hx y hy
    by_cases hb : x=1-(k:K)
    · exact Or.inl hb
    · have hmem := (strictAP_neighbor_neg k x hx).resolve_left hb
      refine Or.inr ⟨hmem,?_⟩
      have he := strictAP_derivative_transport (strictAPRootPoly k) x
        (-2) ((k:K)+1) (1-(k:K)) (strictAPRootPoly_shift_neg k)
        (strictAPRootPoly_eval k x hx) (strictAPRootPoly_eval k _ hmem)
        (sub_ne_zero.mpr hb)
      unfold strictAPResidue
      rw [he,mul_div_assoc]
  · exact hp

omit [DecidableEq K] in
/-- The degree cap grows by n, not n+1, because the leading terms
of the cleared translated difference cancel identically. -/
theorem strictGridShift_cap {n m : ℕ} (h a b : K)
    (d : StrictShiftIndex n m → ℕ) (p : StrictShiftIndex n m → K[X])
    (hp : p∈strictRows_cap d) :
    strictGridShift h a b p∈strictRows_cap (fun i=>d i+n) := by
  intro i r hr
  change d i+n≤r at hr
  by_cases hz : p i=0
  · simp [strictGridShift,strictShiftLayer,hz]
  · have hc : d i≠0 := by
      intro hd
      have hh := hp i (p i).natDegree (by omega)
      rw [coeff_natDegree,leadingCoeff_eq_zero] at hh
      exact hz hh
    have hd := strictRows_cap_natDegree d p hp i
    have ht : (p i).natDegree+(n+1)≤r := by omega
    apply coeff_eq_zero_of_degree_lt
    change (strictShiftLayer (n+1) i.1.val h a b (p i)).degree<(r:WithBot ℕ)
    exact lt_of_lt_of_le (strictShiftLayer_degree (n+1) i.1.val (Nat.le_of_lt i.1.isLt) h a b (p i) hz)
      (by exact_mod_cast ht)

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictAPRootPoly_shift_pos
#print axioms Conjectures.Erdos.P931.strictAPRootPoly_shift_neg
#print axioms Conjectures.Erdos.P931.strictAPRootPoly_eval
#print axioms Conjectures.Erdos.P931.strictAP_neighbor_pos
#print axioms Conjectures.Erdos.P931.strictAP_neighbor_neg
#print axioms Conjectures.Erdos.P931.strictAP_derivative_transport
#print axioms Conjectures.Erdos.P931.strictGridShift_AP_pos
#print axioms Conjectures.Erdos.P931.strictGridShift_AP_neg
#print axioms Conjectures.Erdos.P931.strictGridShift_cap
