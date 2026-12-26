module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderCore

@[expose] public section

/-!
# Actual finite fibers and first-order n-differential bounds

The actual normalized RatFunc maps determine the marked points, local
multiplicities, logarithmic residues, and Taylor centres. The only
finite polynomial input is TaylorOK for the original supported rows.
-/
namespace Conjectures.Erdos.P931.GeneralFirstOrder
open Polynomial
open scoped LaurentSeries BigOperators
noncomputable section
variable {K : Type*} [Field K] {n : ℕ} {ι : Type*}

def coefficient (I J : Finset K) (F G : RatFunc K)
    (s : Finset ι) (w : ι → K) (c : ι → Col n) : RatFunc K :=
  clearedEval s (fun a => algebraMap K (RatFunc K) (w a)) c F G
    (markedLogForm I F) (markedLogForm J G)

theorem localCoefficient (I J : Finset K) (F G : RatFunc K)
    (s : Finset ι) (w : ι → K) (c : ι → Col n) (a : K) :
    localRatAlg a (coefficient I J F G s w c) =
      clearedEval s (fun i => seriesConstant (w i)) c (localRatAlg a F) (localRatAlg a G)
        (localRatAlg a (markedLogForm I F)) (localRatAlg a (markedLogForm J G)) := by
  unfold coefficient clearedEval
  simp only [map_sum,map_mul,localRatAlg_constant,clearedMono,map_pow]

theorem localOrder (a : K) (f : RatFunc K) (hf : f ≠ 0) :
    (localRatAlg a f).order = finiteOrder f a := by
  rw [localRatAlg_eq,ratLocalSeries_order a f hf]

theorem localBound (a : K) {f : RatFunc K} (hf : f ≠ 0) {m : ℤ}
    (h : jetOrder m (localRatAlg a f)) : m ≤ finiteOrder f a := by
  rw [← localOrder a f hf]
  exact order_of_jetOrder h ((map_ne_zero_iff _ (localRatAlg_injective a)).mpr hf)

theorem localExact (a : K) {f : RatFunc K} (hf : f ≠ 0) :
    jetOrder (finiteOrder f a) (localRatAlg a f) ∧
      (localRatAlg a f).coeff (finiteOrder f a) ≠ 0 := by
  rw [← localOrder a f hf]
  exact ⟨jetOrder_of_order le_rfl, HahnSeries.coeff_order_eq_zero.not.mpr
    ((_root_.map_ne_zero (localRatAlg a)).mpr hf)⟩

theorem clearedRegular (s : Finset ι) (w : ι → K) (c : ι → Col n)
    {X Y o p : LS K} (hx : jetOrder 0 X) (hy : jetOrder 0 Y)
    (d : ℤ) (ho : jetOrder d o) (hp : jetOrder d p) :
    jetOrder ((n:ℤ)*d) (clearedEval s (fun a => seriesConstant (w a)) c X Y o p) := by
  unfold clearedEval
  apply orderSum
  intro i _
  have h := jetOrder_mul (seriesConstant_order (w i))
    (jetOrder_mul (jetOrder_mul (polePowLeading o ho (n-(c i).s)).1
      (jetOrder_mul (polePowLeading X hx (c i).u).1 (polePowLeading Y hy (c i).v).1))
        (polePowLeading p hp (c i).s).1)
  unfold clearedMono
  apply lower h
  rw [Nat.cast_sub (c i).bound]
  ring_nf
  exact le_rfl

variable [DecidableEq K]

omit [DecidableEq K] in
theorem mapNe (F : InfinityPoleMap K) : F.map ≠ 0 := by
  intro h
  have e := F.degree_lt
  rw [h,RatFunc.num_zero,natDegree_zero] at e
  omega

omit [DecidableEq K] in
theorem subLabelFraction (F : InfinityPoleMap K) (c : K) :
    F.map-algebraMap K (RatFunc K) c =
      algebraMap K[X] (RatFunc K) (F.fiberPoly c)/algebraMap K[X] (RatFunc K) F.map.denom := by
  have hq := RatFunc.algebraMap_ne_zero F.map.denom_ne_zero
  conv_lhs => rw [← RatFunc.num_div_denom F.map]
  rw [InfinityPoleMap.fiberPoly,map_sub,map_mul,sub_div,mul_div_cancel_right₀ _ hq,
    RatFunc.algebraMap_C,← RatFunc.algebraMap_eq_C]

omit [DecidableEq K] in
theorem subLabelNe (F : InfinityPoleMap K) (c : K) : F.map-algebraMap K (RatFunc K) c ≠ 0 := by
  rw [subLabelFraction]
  exact div_ne_zero (RatFunc.algebraMap_ne_zero (F.fiberPoly_ne_zero c))
    (RatFunc.algebraMap_ne_zero F.map.denom_ne_zero)

theorem finitePoleAbsent (F : InfinityPoleMap K) (a : K) (h : a ∉ F.poles) :
    rootMultiplicity a F.map.denom = 0 := by
  rw [← count_roots]
  exact Multiset.count_eq_zero_of_notMem (fun h' => h (Multiset.mem_toFinset.mpr h'))

theorem mapRegular (F : InfinityPoleMap K) (a : K) (ha : a ∉ F.poles) :
    jetOrder 0 (localRatAlg a F.map) := by
  apply jetOrder_of_order
  rw [localOrder a F.map (mapNe F),finiteOrder,finitePoleAbsent F a ha,Nat.cast_zero,sub_zero]
  exact Int.natCast_nonneg _

theorem offLabelUnit (F : InfinityPoleMap K) (a c : K) (hp : a ∉ F.poles)
    (hc : a ∉ F.fiberSet c) :
    jetOrder 0 (localRatAlg a (F.map-algebraMap K (RatFunc K) c)) ∧
      (localRatAlg a (F.map-algebraMap K (RatFunc K) c)).coeff 0 ≠ 0 := by
  have hmult : rootMultiplicity a (F.fiberPoly c) = 0 := by
    rw [← count_roots]
    exact Multiset.count_eq_zero_of_notMem (fun h => hc (Multiset.mem_toFinset.mpr h))
  have horder := finiteOrder_of_fraction a _ (F.fiberPoly_ne_zero c) F.map.denom_ne_zero
    (subLabelNe F c) (subLabelFraction F c)
  rw [finitePoleAbsent F a hp,hmult,Nat.cast_zero,sub_zero] at horder
  have e := localExact a (subLabelNe F c)
  rw [horder] at e
  exact e

theorem logRegular (F : InfinityPoleMap K) (S : Finset K) (a : K)
    (hp : a ∉ F.poles) (hm : a ∉ F.marks S) :
    jetOrder 0 (localRatAlg a (markedLogForm S F.map)) := by
  let v (c : K) := localRatAlg a (F.map-algebraMap K (RatFunc K) c)
  let Q := ∏ c ∈ S, v c
  have hu (c) (hc : c ∈ S) : jetOrder 0 (v c) ∧ (v c).coeff 0 ≠ 0 :=
    offLabelUnit F a c hp (fun h => hm (Finset.mem_biUnion.mpr ⟨c,hc,h⟩))
  have hQ := jetOrder_prod_zero S v (fun c hc => (hu c hc).1)
  have hQc : Q.coeff 0 ≠ 0 := by
    change (∏ c ∈ S, v c).coeff 0 ≠ 0
    rw [hQ.2]
    exact Finset.prod_ne_zero_iff.mpr (fun c hc => (hu c hc).2)
  have hQ0 := HahnSeries.ne_zero_of_coeff_ne_zero hQc
  have hQord := exactOrder_of_coeff hQ.1 hQc
  have hd := localRegularDerivative (mapRegular F a hp)
  rw [markedLogForm,map_div₀ (localRatAlg a),localRatDerivative_commutes,map_prod (localRatAlg a)]
  change jetOrder 0 (LaurentSeries.derivative K (localRatAlg a F.map)/Q)
  by_cases hz : LaurentSeries.derivative K (localRatAlg a F.map) = 0
  · rw [hz,zero_div]
    exact jetOrder_zero _
  · apply jetOrder_of_order
    rw [order_div_exact hz hQ0,hQord,sub_zero]
    exact order_of_jetOrder hd hz

def mult (F : InfinityPoleMap K) (S : Finset K) (a : K) : ℕ :=
  ∑ i ∈ S, rootMultiplicity a (F.fiberPoly i)

theorem multAt (F : InfinityPoleMap K) (S : Finset K) (a i : K) (hi : i ∈ S)
    (ha : a ∈ F.fiberSet i) :
    mult F S a = rootMultiplicity a (F.fiberPoly i) := by
  unfold mult
  apply Finset.sum_eq_single_of_mem i hi
  intro j _ hji
  by_contra! e
  have hj : a ∈ F.fiberSet j := Multiset.mem_toFinset.mpr
    ((mem_roots (F.fiberPoly_ne_zero j)).mpr
      ((rootMultiplicity_pos (F.fiberPoly_ne_zero j)).mp (Nat.pos_of_ne_zero e)))
  exact Finset.disjoint_left.mp (F.fiberSet_disjoint hji) hj ha

theorem multTotal [IsAlgClosed K] (F : InfinityPoleMap K) (S T : Finset K) (h : F.marks S ⊆ T) :
    ∑ a ∈ T, mult F S a = S.card * F.M := by
  unfold mult
  rw [Finset.sum_comm]
  calc
    _ = ∑ _i ∈ S, F.M := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [rootMultiplicity_sum _ T (fun a ha => h (Finset.mem_biUnion.mpr
        ⟨i,hi,Multiset.mem_toFinset.mpr ha⟩)),F.fiberPoly_degree]
    _ = _ := by simp

def pole (F : InfinityPoleMap K) (a : K) := rootMultiplicity a F.map.denom

theorem polePos (F : InfinityPoleMap K) (a : K) : 0 < pole F a ↔ a ∈ F.poles := by
  rw [pole,rootMultiplicity_pos F.map.denom_ne_zero,InfinityPoleMap.poles,Multiset.mem_toFinset,
    mem_roots F.map.denom_ne_zero]

theorem poleOrder (F : InfinityPoleMap K) (a : K) (ha : a ∈ F.poles) :
    finiteOrder F.map a = -(pole F a : ℤ) := by
  have e := (rootMultiplicity_pos F.map.denom_ne_zero).mp ((polePos F a).mpr ha)
  have h : rootMultiplicity a F.map.num = 0 := by
    by_contra! hn
    exact F.not_both_eval_zero a ((rootMultiplicity_pos (RatFunc.num_ne_zero (mapNe F))).mp
      (Nat.pos_of_ne_zero hn)) e
  simp [finiteOrder,h,pole]

theorem poleTotal [IsAlgClosed K] (F : InfinityPoleMap K) (T : Finset K) (h : F.poles ⊆ T) :
    ∑ a ∈ T, pole F a = F.Q :=
  rootMultiplicity_sum _ _ (fun _ ha => h (Multiset.mem_toFinset.mpr ha))

variable [CharZero K]

theorem atMark (F : InfinityPoleMap K) (S : Finset K) (a : K) (ha : a ∈ F.marks S) :
    ∃ i ∈ S, 0 < mult F S a ∧
      jetOrder (mult F S a : ℤ) (localRatAlg a F.map-seriesConstant i) ∧
      jetOrder (-1) (localRatAlg a (markedLogForm S F.map)) ∧
      (localRatAlg a (markedLogForm S F.map)).coeff (-1) = (mult F S a : K)/labelWeight S i := by
  obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp ha
  refine ⟨i,hi,?_⟩
  rw [multAt F S a i hi h]
  have hm := (rootMultiplicity_pos (F.fiberPoly_ne_zero i)).mpr
    ((mem_roots (F.fiberPoly_ne_zero i)).mp (Multiset.mem_toFinset.mp h))
  have e := fiber_finiteOrder F a i h
  have hX := (localExact a e.1).1
  rw [e.2,map_sub,localRatAlg_constant] at hX
  have r := markedLogForm_residue_of_fiber S F a i hi h
  rw [← localRatAlg_eq] at r
  exact ⟨hm,hX,r.1,r.2⟩

theorem ratioShift (I J : Finset K) (i j : K) (g x y : ℕ)
    (hg : 0 < g) (hx : 0 < x) (hy : 0 < y)
    {o p : LS K} (ho : jetOrder (-1) o) (hp : jetOrder (-1) p)
    (oa : o.coeff (-1) = (g:K)*x/labelWeight I i)
    (pb : p.coeff (-1) = (g:K)*y/labelWeight J j) :
    o ≠ 0 ∧ jetOrder 1 (p/o-seriesConstant (centre I J i j x y)) := by
  have gn : (g:K) ≠ 0 := by exact_mod_cast hg.ne'
  have xn : (x:K) ≠ 0 := by exact_mod_cast hx.ne'
  have yn : (y:K) ≠ 0 := by exact_mod_cast hy.ne'
  have η := labelWeight_ne I i
  have μ := labelWeight_ne J j
  have ha : o.coeff (-1) ≠ 0 := oa.trans_ne (div_ne_zero (mul_ne_zero gn xn) η)
  have hb : p.coeff (-1) ≠ 0 := pb.trans_ne (div_ne_zero (mul_ne_zero gn yn) μ)
  have h := coeff_div_at_bound hp ho hb ha
  rw [sub_self,oa,pb] at h
  have e : (p/o).coeff 0 = centre I J i j x y := by
    rw [h.2,centre]
    field_simp
  refine ⟨HahnSeries.ne_zero_of_coeff_ne_zero ha,?_⟩
  have q := jetOrder_sub h.1 (seriesConstant_order (centre I J i j x y))
  apply jetOrder_succ q
  rw [HahnSeries.coeff_sub,seriesConstant_coeff,e,sub_self]

theorem commonBound (I J : Finset K) (F G : InfinityPoleMap K) (a : K)
    (hf : a ∈ F.marks I) (hg : a ∈ G.marks J)
    (A B : ℕ) (s : Finset ι) (w : ι → K) (c : ι → Col n)
    (ht : TaylorOK I J A B s w c)
    (nz : coefficient I J F.map G.map s w c ≠ 0) :
    -(A:ℤ)*mult F I a-B*mult G J a ≤
      finiteOrder (coefficient I J F.map G.map s w c) a := by
  obtain ⟨i,hi,hm,hX,ho,oa⟩ := atMark F I a hf
  obtain ⟨j,hj,hd,hY,hp,pb⟩ := atMark G J a hg
  let g := Nat.gcd (mult F I a) (mult G J a)
  let x := mult F I a/g
  let y := mult G J a/g
  have hG : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have ex : g*x = mult F I a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ey : g*y = mult G J a := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hx : 0 < x := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at ex; omega)
  have hy : 0 < y := Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at ey; omega)
  have hc : Nat.Coprime x y := Nat.coprime_div_gcd_div_gcd hG
  have exZ : (mult F I a : ℤ) = (g:ℤ)*x := by exact_mod_cast ex.symm
  have eyZ : (mult G J a : ℤ) = (g:ℤ)*y := by exact_mod_cast ey.symm
  have exK : (mult F I a : K) = (g:K)*x := by exact_mod_cast ex.symm
  have eyK : (mult G J a : K) = (g:K)*y := by exact_mod_cast ey.symm
  rw [exZ] at hX
  rw [eyZ] at hY
  rw [exK] at oa
  rw [eyK] at pb
  let X := localRatAlg a F.map
  let Y := localRatAlg a G.map
  let o := localRatAlg a (markedLogForm I F.map)
  let p := localRatAlg a (markedLogForm J G.map)
  obtain ⟨hon,hz⟩ := ratioShift I J i j g x y hG hx hy ho hp oa pb
  have e := sharedTaylorOrder s w c i j (centre I J i j x y) A B g x y hG hX hY hz
    (ht i hi j hj x y hx hy hc)
  change jetOrder (n-A*(g:ℤ)*x-B*(g:ℤ)*y)
    (eval s (fun a => seriesConstant (w a)) c (seriesConstant i+(X-seriesConstant i))
      (seriesConstant j+(Y-seriesConstant j))
      (seriesConstant (centre I J i j x y)+(p/o-seriesConstant (centre I J i j x y)))) at e
  rw [add_sub_cancel,add_sub_cancel,add_sub_cancel] at e
  apply localBound a nz
  rw [localCoefficient,← clearEval _ _ _ _ _ _ _ hon]
  have h := jetOrder_mul (polePowLeading o ho n).1 e
  rw [exZ,eyZ]
  apply lower h
  ring_nf
  exact le_rfl

def exceptional (I J : Finset K) (F G : InfinityPoleMap K) : Finset K :=
  F.poles ∪ ((F.marks I \ G.marks J) ∪ (G.marks J \ F.marks I))

theorem finiteAway (I J : Finset K) (F G : InfinityPoleMap K) (a : K)
    (hf : a ∉ F.poles) (hg : a ∉ G.poles) (A B : ℕ)
    (s : Finset ι) (w : ι → K) (c : ι → Col n)
    (ht : TaylorOK I J A B s w c) (nz : coefficient I J F.map G.map s w c ≠ 0) :
    -(A:ℤ)*mult F I a-B*mult G J a-n*(if a ∈ exceptional I J F G then 1 else 0)
      ≤ finiteOrder (coefficient I J F.map G.map s w c) a := by
  have hx := mapRegular F a hf
  have hy := mapRegular G a hg
  by_cases hm : a ∈ F.marks I
  · by_cases hk : a ∈ G.marks J
    · have h : a ∉ exceptional I J F G := by simp [exceptional,hf,hm,hk]
      simpa only [h,↓reduceIte,mul_zero,sub_zero] using commonBound I J F G a hm hk A B s w c ht nz
    · obtain ⟨i,hi,h1,h2,ho,h3⟩ := atMark F I a hm
      have hp := logRegular G J a hg hk
      have q := clearedRegular s w c hx hy (-1) ho (lower hp (by omega))
      have h := localBound a nz (by rw [localCoefficient]; exact q)
      have he : a ∈ exceptional I J F G := by simp [exceptional,hm,hk]
      simp only [he,↓reduceIte,mul_one]
      nlinarith [show (0:ℤ) ≤ A*(mult F I a:ℤ) by positivity,
        show (0:ℤ) ≤ B*(mult G J a:ℤ) by positivity]
  · by_cases hk : a ∈ G.marks J
    · obtain ⟨j,hj,h1,h2,hp,h3⟩ := atMark G J a hk
      have ho := logRegular F I a hf hm
      have q := clearedRegular s w c hx hy (-1) (lower ho (by omega)) hp
      have h := localBound a nz (by rw [localCoefficient]; exact q)
      have he : a ∈ exceptional I J F G := by simp [exceptional,hm,hk]
      simp only [he,↓reduceIte,mul_one]
      nlinarith [show (0:ℤ) ≤ A*(mult F I a:ℤ) by positivity,
        show (0:ℤ) ≤ B*(mult G J a:ℤ) by positivity]
    · have q := clearedRegular s w c hx hy 0 (logRegular F I a hf hm) (logRegular G J a hg hk)
      have h := localBound a nz (by rw [localCoefficient]; exact q)
      have he : a ∉ exceptional I J F G := by simp [exceptional,hf,hm,hk]
      simp only [he,↓reduceIte,mul_zero,sub_zero]
      nlinarith [show (0:ℤ) ≤ A*(mult F I a:ℤ) by positivity,
        show (0:ℤ) ≤ B*(mult G J a:ℤ) by positivity]

#print axioms localCoefficient
#print axioms multTotal
#print axioms atMark
#print axioms ratioShift
#print axioms commonBound
#print axioms finiteAway
end
end Conjectures.Erdos.P931.GeneralFirstOrder

