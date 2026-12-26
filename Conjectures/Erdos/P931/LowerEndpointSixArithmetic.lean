module
public import Conjectures.Erdos.P931.LowerEndpointArithmetic

/-!
# The exact discrete reciprocal bounds for six early labels

Here the third trace contributes a multiplicity-weighted correction.
The maximum on t=0,1,1/2,... uses the adjacent integers to the vertex
in reciprocal coordinates, just as in the frozen proof. The six
published rows and their reflected rows are checked in exact Q.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open scoped BigOperators

def reciprocalValue (u v x : ℚ) : ℚ := u*(1/x)-v*(1/x)^2

def reciprocalBound (u v : ℚ) : ℚ :=
  max (max 0 (u-v)) (if 0<u ∧ u<2*v then
    let n := (⌊2*v/u⌋:ℤ)
    max (reciprocalValue u v (n:ℚ)) (reciprocalValue u v ((n:ℚ)+1))
  else 0)

theorem reciprocalBound_nonneg (u v : ℚ) : 0≤reciprocalBound u v :=
  (le_max_left (0:ℚ) (u-v)).trans (le_max_left _ _)

private theorem quadratic_decreasing_after_vertex (u v x y : ℚ)
    (hv : 0≤v) (hxy : x≤y) (hvert : u≤2*v*x) :
    u*y-v*y^2≤u*x-v*x^2 := by
  have hs : u≤v*(x+y) := by
    nlinarith only [hvert,mul_nonneg hv (sub_nonneg.mpr hxy)]
  have hp := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hs)
  have hid : (u*x-v*x^2)-(u*y-v*y^2)=(y-x)*(v*(x+y)-u) := by ring
  exact sub_nonneg.mp (by rw [hid]; exact hp)

private theorem quadratic_increasing_before_vertex (u v x y : ℚ)
    (hv : 0≤v) (hxy : x≤y) (hvert : 2*v*y≤u) :
    u*x-v*x^2≤u*y-v*y^2 := by
  have hs : v*(x+y)≤u := by
    nlinarith only [hvert,mul_nonneg hv (sub_nonneg.mpr hxy)]
  have hp := mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hs)
  have hid : (u*y-v*y^2)-(u*x-v*x^2)=(y-x)*(u-v*(x+y)) := by ring
  exact sub_nonneg.mp (by rw [hid]; exact hp)

/-- At an interior concave vertex the reciprocal argument lies on one
side of one of the two adjacent reciprocal candidates. Otherwise the
already proved continuous endpoint bound is enough. -/
theorem reciprocalQuadratic_le_bound (u v : ℚ) (e : ℕ) (he : 0<e) :
    reciprocalValue u v (e:ℚ)≤reciprocalBound u v := by
  have heq : (0:ℚ)<(e:ℚ) := by exact_mod_cast he
  have ht1 : (1:ℚ)/(e:ℚ)≤1 := by
    apply (div_le_iff₀ heq).mpr
    simpa only [one_mul] using (show (1:ℚ)≤(e:ℚ) by exact_mod_cast (Nat.succ_le_of_lt he))
  by_cases hc : 0<u ∧ u<2*v
  · have hv : 0<v := by linarith [hc.1,hc.2]
    let n : ℤ := ⌊2*v/u⌋
    have hn1 : (1:ℤ)≤n := by
      apply Int.le_floor.mpr
      simpa only [Int.cast_one] using
        (show (1:ℚ)≤2*v/u from (le_div_iff₀ hc.1).mpr (by linarith [hc.2]))
    have hnq : (0:ℚ)<(n:ℚ) := by exact_mod_cast (show 0<n by omega)
    have hnlo : (n:ℚ)≤2*v/u := Int.floor_le _
    have hnhi : 2*v/u<(n:ℚ)+1 := Int.lt_floor_add_one _
    have hvlo : u≤2*v*(1/(n:ℚ)) := by
      have hx := (le_div_iff₀ hc.1).mp hnlo
      rw [← mul_div_assoc,mul_one]
      exact (le_div_iff₀ hnq).mpr (by simpa only [mul_comm u] using hx)
    have hvhi : 2*v*(1/((n:ℚ)+1))≤u := by
      have hx := (div_lt_iff₀ hc.1).mp hnhi
      have hy : 0<(n:ℚ)+1 := by linarith
      rw [← mul_div_assoc,mul_one]
      exact (div_le_iff₀ hy).mpr (by simpa only [mul_comm u] using hx.le)
    unfold reciprocalBound
    rw [ite_eq_left hc]
    change reciprocalValue u v (e:ℚ)≤
      max (max 0 (u-v))
        (max (reciprocalValue u v (n:ℚ)) (reciprocalValue u v ((n:ℚ)+1)))
    by_cases hside : (e:ℤ)≤n
    · have hsideq : (e:ℚ)≤(n:ℚ) := by exact_mod_cast hside
      have ht : (1:ℚ)/(n:ℚ)≤1/(e:ℚ) := one_div_le_one_div_of_le heq hsideq
      have hh : reciprocalValue u v (e:ℚ)≤reciprocalValue u v (n:ℚ) :=
        quadratic_decreasing_after_vertex u v (1/(n:ℚ)) (1/(e:ℚ)) hv.le ht hvlo
      exact hh.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hsideq : (n:ℚ)+1≤(e:ℚ) := by
        exact_mod_cast (show n+1≤(e:ℤ) by omega)
      have hnp : 0<(n:ℚ)+1 := by linarith
      have ht : (1:ℚ)/(e:ℚ)≤1/((n:ℚ)+1) :=
        one_div_le_one_div_of_le hnp hsideq
      have hh : reciprocalValue u v (e:ℚ)≤reciprocalValue u v ((n:ℚ)+1) :=
        quadratic_increasing_before_vertex u v (1/(e:ℚ)) (1/((n:ℚ)+1)) hv.le ht hvhi
      exact hh.trans ((le_max_right _ _).trans (le_max_right _ _))
  · have hh := quadratic_le_bound u v (1/(e:ℚ)) (by positivity) ht1
    unfold quadraticBound at hh
    unfold reciprocalValue reciprocalBound
    rw [ite_eq_right hc] at hh ⊢
    exact hh

structure SixRow where
  q : ℕ
  h : ℕ
  scale : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  f : ℤ
  g : ℤ
  m : ℤ
  u : ℤ
  v : ℤ
  surplus : ℤ
  deriving DecidableEq, Repr

def sixBaseRows : List SixRow :=
  [⟨3,0,20000,3295,575,-296,-27,-698,2197,0,91,0,70⟩,
   ⟨3,1,1000,144,14,-13,-1,-177,141,0,7,0,17⟩,
   ⟨3,2,1000,80,-8,-8,0,-280,166,0,12,0,187⟩,
   ⟨4,0,1000,33,-5,-5,0,-496,66,21,2,-1,172⟩,
   ⟨4,1,1000,33,-6,-5,0,-549,65,22,4,-1,136⟩,
   ⟨4,2,1000,33,-3,-5,0,-330,68,14,6,-1,127⟩]

/-- Reflection of early labels, X→−X and j→5−j. The odd sign
in the alternating trace changes P to −P(−X). -/
def sixReflect (r : SixRow) : SixRow :=
  {r with h := 5-r.h, b := -r.b, d := -r.d, f := -r.f, m := -r.m, v := -r.v}

def sixRows : List SixRow := sixBaseRows ++ sixBaseRows.map sixReflect

def sixX (j : ℕ) : ℚ := 5-2*(j:ℚ)
def sixA (r : SixRow) (j : ℕ) : ℚ :=
  (r.a:ℚ)+(r.b:ℚ)*sixX j+(r.c:ℚ)*(sixX j)^2+(r.d:ℚ)*(sixX j)^3
def sixP (r : SixRow) (j : ℕ) : ℚ :=
  (r.f:ℚ)+(r.g:ℚ)*sixX j+(r.m:ℚ)*(sixX j)^2
def sixK (r : SixRow) (j : ℕ) : ℚ :=
  (-1:ℚ)^j*(binom 5 j:ℚ)*((j:ℚ)-(r.h:ℚ))*((r.u:ℚ)+(r.v:ℚ)*sixX j)
def sixU (r : SixRow) (j : ℕ) (z : ℚ) : ℚ :=
  (r.scale:ℚ)-sixA r j*(z-lateMean r.q)
def sixV (r : SixRow) (j : ℕ) (z : ℚ) : ℚ :=
  (-1:ℚ)^j*sixP r j*z/(binom 5 j:ℚ)
def sixExpression (r : SixRow) (j : ℕ) (z t : ℚ) : ℚ :=
  sixU r j z*t-sixV r j z*t^2-sixK r j*(z-1)

def sixBound (r : SixRow) (j : ℕ) : ℤ :=
  ⌈max (reciprocalBound (sixU r j 1) (sixV r j 1))
      (reciprocalBound (sixU r j (centralWeight r.q)) (sixV r j (centralWeight r.q))-
        sixK r j*(centralWeight r.q-1))⌉

def sixSum (r : SixRow) : ℤ := ∑ j∈Finset.range 6,sixBound r j

def sixDegreeA (r : SixRow) : ℕ := if r.d≠0 then 3 else 2
def sixDegreeP (r : SixRow) : ℕ := if r.m≠0 then 2 else 1
def sixDegreeK (r : SixRow) : ℕ := if r.v≠0 then 2 else 1

def sixRowCheck (r : SixRow) : Bool :=
  decide ((r.q=3 ∨ r.q=4) ∧ r.h≤5 ∧
    sixDegreeA r*r.q<10 ∧ sixDegreeP r+10/r.q<5 ∧
    sixDegreeK r+10/r.q<5 ∧ r.scale*5-sixSum r=r.surplus ∧ 0<r.surplus)

private theorem sixRows_checked_atom_0 : sixRowCheck (⟨3,0,20000,3295,575,-296,-27,-698,2197,0,91,0,70⟩) = true := by decide +kernel

private theorem sixRows_checked_atom_1 : sixRowCheck (⟨3,1,1000,144,14,-13,-1,-177,141,0,7,0,17⟩) = true := by decide +kernel

private theorem sixRows_checked_atom_2 : sixRowCheck (⟨3,2,1000,80,-8,-8,0,-280,166,0,12,0,187⟩) = true := by decide +kernel

private theorem sixRows_checked_atom_3 : sixRowCheck (⟨4,0,1000,33,-5,-5,0,-496,66,21,2,-1,172⟩) = true := by decide +kernel

private theorem sixRows_checked_atom_4 : sixRowCheck (⟨4,1,1000,33,-6,-5,0,-549,65,22,4,-1,136⟩) = true := by decide +kernel

private theorem sixRows_checked_atom_5 : sixRowCheck (⟨4,2,1000,33,-3,-5,0,-330,68,14,6,-1,127⟩) = true := by decide +kernel

private theorem sixRows_checked_atom_6 : sixRowCheck (sixReflect (⟨3,0,20000,3295,575,-296,-27,-698,2197,0,91,0,70⟩)) = true := by decide +kernel

private theorem sixRows_checked_atom_7 : sixRowCheck (sixReflect (⟨3,1,1000,144,14,-13,-1,-177,141,0,7,0,17⟩)) = true := by decide +kernel

private theorem sixRows_checked_atom_8 : sixRowCheck (sixReflect (⟨3,2,1000,80,-8,-8,0,-280,166,0,12,0,187⟩)) = true := by decide +kernel

private theorem sixRows_checked_atom_9 : sixRowCheck (sixReflect (⟨4,0,1000,33,-5,-5,0,-496,66,21,2,-1,172⟩)) = true := by decide +kernel

private theorem sixRows_checked_atom_10 : sixRowCheck (sixReflect (⟨4,1,1000,33,-6,-5,0,-549,65,22,4,-1,136⟩)) = true := by decide +kernel

private theorem sixRows_checked_atom_11 : sixRowCheck (sixReflect (⟨4,2,1000,33,-3,-5,0,-330,68,14,6,-1,127⟩)) = true := by decide +kernel

theorem sixRows_checked : sixRows.all sixRowCheck = true := by
  change (sixRowCheck (⟨3,0,20000,3295,575,-296,-27,-698,2197,0,91,0,70⟩) && (sixRowCheck (⟨3,1,1000,144,14,-13,-1,-177,141,0,7,0,17⟩) && (sixRowCheck (⟨3,2,1000,80,-8,-8,0,-280,166,0,12,0,187⟩) && (sixRowCheck (⟨4,0,1000,33,-5,-5,0,-496,66,21,2,-1,172⟩) && (sixRowCheck (⟨4,1,1000,33,-6,-5,0,-549,65,22,4,-1,136⟩) && (sixRowCheck (⟨4,2,1000,33,-3,-5,0,-330,68,14,6,-1,127⟩) && (sixRowCheck (sixReflect (⟨3,0,20000,3295,575,-296,-27,-698,2197,0,91,0,70⟩)) && (sixRowCheck (sixReflect (⟨3,1,1000,144,14,-13,-1,-177,141,0,7,0,17⟩)) && (sixRowCheck (sixReflect (⟨3,2,1000,80,-8,-8,0,-280,166,0,12,0,187⟩)) && (sixRowCheck (sixReflect (⟨4,0,1000,33,-5,-5,0,-496,66,21,2,-1,172⟩)) && (sixRowCheck (sixReflect (⟨4,1,1000,33,-6,-5,0,-549,65,22,4,-1,136⟩)) && (sixRowCheck (sixReflect (⟨4,2,1000,33,-3,-5,0,-330,68,14,6,-1,127⟩)) && true)))))))))))) = true
  simp only [sixRows_checked_atom_0, sixRows_checked_atom_1, sixRows_checked_atom_2, sixRows_checked_atom_3, sixRows_checked_atom_4, sixRows_checked_atom_5, sixRows_checked_atom_6, sixRows_checked_atom_7, sixRows_checked_atom_8, sixRows_checked_atom_9, sixRows_checked_atom_10, sixRows_checked_atom_11, Bool.true_and]

theorem sixRow_facts (r : SixRow) (hr : r∈sixRows) :
    (r.q=3 ∨ r.q=4) ∧ r.h≤5 ∧
    sixDegreeA r*r.q<10 ∧ sixDegreeP r+10/r.q<5 ∧
    sixDegreeK r+10/r.q<5 ∧ r.scale*5-sixSum r=r.surplus ∧ 0<r.surplus :=
  of_decide_eq_true (List.all_eq_true.mp sixRows_checked r hr)

theorem sixRow_exists (q h : ℕ) (hq : q=3 ∨ q=4) (hh : h≤5) :
    ∃ r∈sixRows,r.q=q ∧ r.h=h := by
  have hmem : (q,h)∈sixRows.map (fun r=>(r.q,r.h)) := by
    rcases hq with rfl|rfl <;> interval_cases h <;> decide +kernel
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hmem
  exact ⟨r,hr,congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem sixExpression_affine (r : SixRow) (j : ℕ) (z t : ℚ) :
    sixExpression r j z t =
      ((r.scale:ℚ)+sixA r j*lateMean r.q)*t+sixK r j+
      (-(sixA r j*t)-((-1:ℚ)^j*sixP r j/(binom 5 j:ℚ))*t^2-sixK r j)*z := by
  unfold sixExpression sixU sixV
  simp only [div_eq_mul_inv]
  ring

theorem sixExpression_le_bound (r : SixRow) (j e : ℕ) (z : ℚ)
    (hz0 : 1≤z) (hz1 : z≤centralWeight r.q) (he : 0<e) :
    sixExpression r j z (1/(e:ℚ))≤(sixBound r j:ℚ) := by
  let t : ℚ := 1/(e:ℚ)
  have haff := affine_interval_bound
    (((r.scale:ℚ)+sixA r j*lateMean r.q)*t+sixK r j)
    (-(sixA r j*t)-((-1:ℚ)^j*sixP r j/(binom 5 j:ℚ))*t^2-sixK r j)
    z 1 (centralWeight r.q) hz0 hz1
  rw [← sixExpression_affine r j z t,← sixExpression_affine r j 1 t,
    ← sixExpression_affine r j (centralWeight r.q) t] at haff
  have h₁ := reciprocalQuadratic_le_bound (sixU r j 1) (sixV r j 1) e he
  have h₂ := reciprocalQuadratic_le_bound (sixU r j (centralWeight r.q))
    (sixV r j (centralWeight r.q)) e he
  unfold reciprocalValue at h₁ h₂
  unfold sixExpression at haff
  unfold sixBound
  refine haff.trans ((max_le ?_ ?_).trans (Int.le_ceil _))
  · have h₁' : sixU r j 1*t-sixV r j 1*t^2-sixK r j*(1-1)≤
      reciprocalBound (sixU r j 1) (sixV r j 1) := by
      simpa only [sub_self,mul_zero,sub_zero] using h₁
    exact h₁'.trans (le_max_left _ _)
  · exact (sub_le_sub_right h₂ _).trans (le_max_right _ _)

theorem sixBound_nonneg (r : SixRow) (j : ℕ) : 0≤sixBound r j := by
  unfold sixBound
  rw [← Int.ceil_zero (R:=ℚ)]
  exact Int.ceil_mono ((reciprocalBound_nonneg _ _).trans (le_max_left _ _))

theorem sixPoint_bound (r : SixRow) (j i e : ℕ) (hq : 0<r.q)
    (hi : i<r.q) (he : 0<e) :
    (r.scale:ℚ)-sixA r j*(lateWeight r.q i-lateMean r.q)-
      sixV r j (lateWeight r.q i)/(e:ℚ)-
      ((e:ℚ)*sixK r j*(lateWeight r.q i-1))≤(e:ℚ)*(sixBound r j:ℚ) := by
  have heq : (0:ℚ)<(e:ℚ) := by exact_mod_cast he
  have hz := lateWeight_bounds hq hi
  have h := mul_le_mul_of_nonneg_left
    (sixExpression_le_bound r j e (lateWeight r.q i) hz.1 hz.2 he) heq.le
  have hid :
      (e:ℚ)*sixExpression r j (lateWeight r.q i) (1/(e:ℚ)) =
        (r.scale:ℚ)-sixA r j*(lateWeight r.q i-lateMean r.q)-
        sixV r j (lateWeight r.q i)/(e:ℚ)-
        ((e:ℚ)*sixK r j*(lateWeight r.q i-1)) := by
    unfold sixExpression sixU
    field_simp [heq.ne']
  rw [hid] at h
  exact h

/-- Use all three actual trace cancellations. Each label fibre is
charged at most M copies of the same nonnegative bound H_j. -/
theorem sixCase_contradiction {ι : Type*} (r : SixRow) (hr : r∈sixRows)
    (s : Finset ι) (j i e : ι→ℕ) (M : ℚ) (hM : 0<M)
    (hj : ∀ p∈s,j p≤5) (hi : ∀ p∈s,i p<r.q)
    (he : ∀ p∈s,0<e p)
    (hcard : (s.card:ℚ)=5*M)
    (hFiber : ∀ k≤5,(∑ p∈s with j p=k,(e p:ℚ))≤M)
    (hTraceA : ∑ p∈s,sixA r (j p)*(lateWeight r.q (i p)-lateMean r.q)=0)
    (hTraceP : ∑ p∈s,sixV r (j p) (lateWeight r.q (i p))/(e p:ℚ)=0)
    (hTraceK : ∑ p∈s,(e p:ℚ)*sixK r (j p)*(lateWeight r.q (i p)-1)=0) :
    False := by
  classical
  obtain ⟨hq,_,_,_,_,hgap,hpos⟩ := sixRow_facts r hr
  have hq' : 0<r.q := by rcases hq with h|h <;> omega
  have hsum := Finset.sum_le_sum (fun p hp =>
    sixPoint_bound r (j p) (i p) (e p) hq' (hi p hp) (he p hp))
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hTraceA,hTraceP,
    hTraceK,sub_zero,hcard] at hsum
  have htotal : (r.scale:ℚ)*5*M≤∑ p∈s,(e p:ℚ)*(sixBound r (j p):ℚ) := by
    calc
      _ = 5*M*(r.scale:ℚ) := by ring
      _ ≤ _ := hsum
  have hmap : ∀ p∈s,j p∈Finset.range 6 :=
    fun p hp=>Finset.mem_range.mpr (by have := hj p hp; omega)
  have hsplit : (∑ p∈s,(e p:ℚ)*(sixBound r (j p):ℚ)) =
      ∑ k∈Finset.range 6,(∑ p∈s with j p=k,(e p:ℚ))*(sixBound r k:ℚ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap
      (fun p=>(e p:ℚ)*(sixBound r (j p):ℚ))]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  have hcap : (∑ k∈Finset.range 6,(∑ p∈s with j p=k,(e p:ℚ))*(sixBound r k:ℚ))≤
      M*(sixSum r:ℚ) := by
    rw [sixSum,Int.cast_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hkl : k≤5 := by have := Finset.mem_range.mp hk; omega
    exact mul_le_mul_of_nonneg_right (hFiber k hkl)
      (by exact_mod_cast sixBound_nonneg r k)
  rw [hsplit] at htotal
  have hgap' : sixSum r<r.scale*5 := by omega
  have hgapq : (sixSum r:ℚ)<(r.scale:ℚ)*5 := by exact_mod_cast hgap'
  have hlt : M*(sixSum r:ℚ)<(r.scale:ℚ)*5*M := by
    rw [mul_comm M]
    exact mul_lt_mul_of_pos_right hgapq hM
  exact (not_le_of_gt hlt) (htotal.trans hcap)

end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.reciprocalQuadratic_le_bound
#print axioms Conjectures.Erdos.P931.LowerEndpoint.sixRows_checked
#print axioms Conjectures.Erdos.P931.LowerEndpoint.sixRow_exists
#print axioms Conjectures.Erdos.P931.LowerEndpoint.sixExpression_le_bound
#print axioms Conjectures.Erdos.P931.LowerEndpoint.sixPoint_bound
#print axioms Conjectures.Erdos.P931.LowerEndpoint.sixCase_contradiction
