module
public import Conjectures.Erdos.P931.FourThreeFibers
public import Conjectures.Erdos.P931.FourThreeZero
public import Conjectures.Erdos.P931.FourThreeYInfinity
public import Conjectures.Erdos.P931.FourThreeDivisor

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Polynomial Exclusive
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def early : Finset K := {-3,-1,1,3}
def late : Finset K := {-2,0,2}

theorem memEarly (i : K) : i ∈ early ↔ H i = 0 := by
  rw [(normalizedRoots i 0).1]
  simp [early]

theorem memLate (j : K) : j ∈ late ↔ L j = 0 := by
  rw [(normalizedRoots 0 j).2.1]
  simp [late]

theorem cards : (early (K := K)).card = 4 ∧ (late (K := K)).card = 3 := by
  norm_num [early,late,Finset.card_insert_of_notMem]

variable (F G : InfinityPoleMap K)
def exceptional := F.poles ∪ ((F.marks early \ G.marks late) ∪ (G.marks late \ F.marks early))

omit [CharZero K] in
theorem atMark (S : Finset K) (a : K) (ha : a ∈ F.marks S) :
    ∃ i ∈ S, ∃ X : LS K, localRatAlg a F.map = seriesConstant i + X ∧
      0 < mult F S a ∧ jetOrder (mult F S a) X ∧ X.coeff (mult F S a) ≠ 0 := by
  have e := fun hp => Finset.disjoint_left.mp (F.marks_disjoint_poles S) ha hp
  obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp ha
  refine ⟨i,hi,localRatAlg a F.map - seriesConstant i,(add_sub_cancel _ _).symm,?_⟩
  rw [multAt F S a i hi h]
  exact ⟨(rootMultiplicity_pos (F.fiberPoly_ne_zero i)).mpr
    ((mem_roots (F.fiberPoly_ne_zero i)).mp (Multiset.mem_toFinset.mp h)),fiberLead F a i e⟩

variable {ι : Type*} {n : ℕ}
def jets (A B : ℕ) (s : Finset ι) (w : ι → K) (c : ι → Col n) :=
  ∀ i ∈ early, ∀ j ∈ late, ∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
    ∀ l ∈ support s c, l.c+2*l.f+(A+l.r)*x+(B+l.d)*y < n →
      taylor s w c i j ((y:K)*(4*i^3-20*i)/(x*(3*j^2-4))) ((4*i^3-20*i)/x) l = 0

theorem commonBound (a : K) (hf : a ∈ F.marks early) (hg : a ∈ G.marks late)
    (A B : ℕ) (s : Finset ι) (w : ι → K) (c : ι → Col n)
    (ht : jets A B s w c) (nz : coefficient F.map G.map s w c ≠ 0) :
    -(A:ℤ)*mult F early a-B*mult G late a ≤ finiteOrder (coefficient F.map G.map s w c) a := by
  obtain ⟨i,hi,X,hX,m,ex,cx⟩ := atMark F early a hf
  obtain ⟨j,hj,Y,hY,d,ey,cy⟩ := atMark G late a hg
  let g := Nat.gcd (mult F early a) (mult G late a)
  let x := mult F early a / g
  let y := mult G late a / g
  have h : 0 < g := Nat.gcd_pos_of_pos_left _ m
  have e : g*x = mult F early a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have f : g*y = mult G late a := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have p : 0 < x := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at e; omega)
  have q : 0 < y := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at f; omega)
  have cp : Nat.Coprime x y := Nat.coprime_div_gcd_div_gcd h
  have e' : (mult F early a : ℤ) = (g:ℤ)*x := by exact_mod_cast e.symm
  have f' : (mult G late a : ℤ) = (g:ℤ)*y := by exact_mod_cast f.symm
  rw [e'] at ex cx ⊢
  rw [f'] at ey cy ⊢
  exact finiteShared ((memEarly i).mp hi) ((memLate j).mp hj) g x y h p q ex ey cx cy
    n A B s w c (ht i hi j hj x y p q cp) a F.map G.map nz hX hY

theorem earlyForm (a : K) (hf : a ∈ F.marks early) :
    let X := localRatAlg a F.map
    jetOrder (-1) (LaurentSeries.derivative K X / H X) := by
  obtain ⟨i,hi,X,e,p,x,y⟩ := atMark F early a hf
  have h := (memEarly i).mp hi
  rw [e]
  exact (markH h ((normalizedRoots i 0).2.2.1 h) (by exact_mod_cast p) x y).1

theorem lateForm (a : K) (hg : a ∈ G.marks late) :
    let Y := localRatAlg a G.map
    jetOrder (-1) (LaurentSeries.derivative K Y / L Y) := by
  obtain ⟨j,hj,Y,e,p,x,y⟩ := atMark G late a hg
  have h := (memLate j).mp hj
  rw [e]
  exact (markL h ((normalizedRoots 0 j).2.2.2 h) (by exact_mod_cast p) x y).1

theorem finiteAway (a : K) (hf : a ∉ F.poles) (hg : a ∉ G.poles)
    (A B : ℕ) (s : Finset ι) (w : ι → K) (c : ι → Col n)
    (hn : 0 < n) (ht : jets A B s w c) (nz : coefficient F.map G.map s w c ≠ 0) :
    -(A:ℤ)*mult F early a-B*mult G late a-n*(if a ∈ exceptional F G then 1 else 0)
      ≤ finiteOrder (coefficient F.map G.map s w c) a := by
  have r := finiteRegular a F.map G.map s w c hn nz (regularMap F a hf) (regularMap G a hg)
  have u : -(A:ℤ)*mult F early a-B*mult G late a ≤ 0 := by
    rw [neg_mul]
    exact sub_nonpos.mpr (le_trans (neg_nonpos.mpr (by positivity)) (by positivity))
  by_cases x : a ∈ F.marks early
  · by_cases y : a ∈ G.marks late
    · have t : a ∉ exceptional F G := by simp [exceptional,hf,x,y]
      simp only [t,↓reduceIte,mul_zero,sub_zero]
      exact commonBound F G a x y A B s w c ht nz
    have v := offL (regularMap G a hg) (fun h => y ((markValue G late a hg).mpr
      ((memLate _).mpr h)))
    have b := r.2 (Or.inr ⟨earlyForm F a x,v⟩)
    have t : a ∈ exceptional F G := by simp [exceptional,x,y]
    simp only [t,↓reduceIte,mul_one]
    omega
  have v := offH (regularMap F a hf) (fun h => x ((markValue F early a hf).mpr
    ((memEarly _).mpr h)))
  by_cases y : a ∈ G.marks late
  · have b := r.2 (Or.inl ⟨v,lateForm G a y⟩)
    have t : a ∈ exceptional F G := by simp [exceptional,x,y]
    simp only [t,↓reduceIte,mul_one]
    omega
  have b := r.1 v (offL (regularMap G a hg) (fun h => y ((markValue G late a hg).mpr
    ((memLate _).mpr h))))
  split <;> omega

def admissible (m d : ℤ) (A B : ℕ) (s : Finset ι) (l : ι → Col n) (c : Col n) :=
  weight c m d < (3*(n:ℤ)-4*A)*m-3*B*d ∧
  ∀ i ∈ s, weight (l i) m d < weight c m d ∨
    (weight (l i) m d = weight c m d ∧ 2*d = 3*m ∧ 0 < (l i).t)

theorem criterion [IsAlgClosed K] (hp : F.poles = G.poles)
    (hj : (exceptional F G).card ≤ 1)
    (A B : ℕ) (s : Finset ι) (w : ι → K) (l : ι → Col n) (c : Col n)
    (hn : 0 < n) (hc : c.t = 0)
    (ht : jets A B (withTop s) (plus 1 w) (plus c l))
    (hw : admissible ((F.M:ℤ)-F.Q) ((G.M:ℤ)-G.Q) A B s l c)
    (hfin : ∀ a ∈ F.poles, admissible (pole F a) (pole G a) A B s l c) : False := by
  let ψ := coefficient F.map G.map (withTop s) (plus 1 w) (plus c l)
  obtain ⟨nz,e⟩ := infinityCoefficient (mapPositive F) (mapPositive G) (mapNe F)
    (mapNe G) (mapInfinity F) (mapInfinity G) c hc s w l hw.2
  let T := finiteSupport ψ ∪ F.poles ∪ F.marks early ∪ G.marks late ∪ exceptional F G
  have u : F.poles ⊆ T := by unfold T; grind
  have v : G.poles ⊆ T := hp ▸ u
  have x : F.marks early ⊆ T := by unfold T; grind
  have y : G.marks late ⊆ T := by unfold T; grind
  have q : finiteSupport ψ ⊆ T := by unfold T; grind
  apply divisorContradiction ψ nz T q (fun a => mult F early a) (fun a => mult G late a)
    (fun a => pole F a) (fun a => pole G a) (fun a => if a ∈ exceptional F G then 1 else 0)
    A B n ((F.M:ℤ)-F.Q) ((G.M:ℤ)-G.Q) (by positivity)
  · rw [← Nat.cast_sum,← Nat.cast_sum,multTotal F _ _ x,poleTotal F _ u,(cards (K := K)).1]
    push_cast
    ring
  · rw [← Nat.cast_sum,← Nat.cast_sum,multTotal G _ _ y,poleTotal G _ v,(cards (K := K)).2]
    push_cast
    ring
  · rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast le_trans (Finset.card_le_card (show T.filter (· ∈ exceptional F G) ⊆
      exceptional F G from fun _ h => (Finset.mem_filter.mp h).2)) hj
  · intro a _
    by_cases ha : a ∈ F.poles
    · have hb : a ∈ G.poles := hp ▸ ha
      have t := finiteCoefficient a (m := pole F a) (d := pole G a)
        (by exact_mod_cast (polePos F a).mpr ha)
        (by exact_mod_cast (polePos G a).mpr hb) (mapNe F) (mapNe G)
        (poleOrder F a ha) (poleOrder G a hb) c hc s w l (hfin a ha).2 nz
      have r : a ∈ exceptional F G := Finset.mem_union_left _ ha
      simp only [r,↓reduceIte,mul_one]
      unfold ψ
      linarith [(hfin a ha).1,show (0:ℤ) ≤ A * (mult F early a:ℤ) by positivity,
        show (0:ℤ) ≤ B * (mult G late a:ℤ) by positivity]
    have hb : a ∉ G.poles := hp ▸ ha
    rw [Nat.eq_zero_of_not_pos (mt (polePos F a).mp ha),
      Nat.eq_zero_of_not_pos (mt (polePos G a).mp hb)]
    simp only [Nat.cast_zero,mul_zero,zero_add,zero_sub,← neg_mul]
    exact finiteAway F G a ha hb A B _ _ _ hn ht nz
  unfold ψ
  rw [e]
  linarith [hw.1]

#print axioms criterion
#print axioms finiteAway
#print axioms commonBound
#print axioms cards
end Conjectures.Erdos.P931.FourThree
