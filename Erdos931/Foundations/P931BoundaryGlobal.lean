module
public import Erdos931.Foundations.P931BoundaryLocal
import Mathlib.FieldTheory.RatFunc.Degree

/-! Descend any three deleted geometric points to a common finite number
field and use the actual shared-support avoidance theorem. -/
public section
noncomputable section
namespace P931.UpstreamCurve
open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Transcendence.Arith
open NumberField Polynomial
open scoped Polynomial

theorem boundary_bad_map_iff {A B : Type} [Field A] [Field B] (e : A →+* B)
    (p q : Fin 2 → A[X]) (k : Fin 2 → ℕ) (z : Option A) :
    boundaryBad (fun i => (p i).map e) (fun i => (q i).map e) k (z.map e) ↔
      boundaryBad p q k z := by
  cases z <;>
    simp only [boundaryBad, Option.map_none, Option.map_some, natDegree_map,
      boundaryChart, boundaryCenter, Option.getD_none, Option.getD_some, reflect_map,
      eval_add, eval_mul, eval_C, ← map_zero e, eval_map_apply,
      ← map_natCast e, ← map_mul, ← map_add, ne_eq, e.injective.eq_iff]

open P931.UpstreamRadical in
theorem no_three_deleted_geometric_points
    (p q : Fin 2 → ℚ[X]) (k : Fin 2 → ℕ) (a : ℕ → ℚ) (x : ℕ → Fin 2 → ℤ)
    (hs : ∀ n, SharedBlockSupport k (x n))
    (hvalue : ∀ (n : ℕ) i, (n : ℤ) < x n i ∧ (q i).eval (a n) ≠ 0 ∧
      (p i).eval (a n) = (x n i : ℚ)*(q i).eval (a n))
    (u v w : Option K) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : boundaryBad (fun i => (p i).map (algebraMap ℚ K)) (fun i => (q i).map (algebraMap ℚ K)) k u)
    (hv : boundaryBad (fun i => (p i).map (algebraMap ℚ K)) (fun i => (q i).map (algebraMap ℚ K)) k v)
    (hw : boundaryBad (fun i => (p i).map (algebraMap ℚ K)) (fun i => (q i).map (algebraMap ℚ K)) k w) : False := by
  classical
  let z : Fin 3 → Option K := ![u,v,w]
  let b : Fin 3 → K := fun i => (z i).getD 0
  let D := jointField b
  let _ : NumberField D := numberField_jointField (Set.finite_range b)
  let zD : Fin 3 → Option D := fun i => if z i = none then none else some (jointRep b i)
  have hzD (i : Fin 3) : (zD i).map D.val.toRingHom = z i := by
    cases h : z i <;> simp [zD,h,b,D,coe_jointRep]
  let pD := fun i : Fin 2 => (p i).map (algebraMap ℚ D)
  let qD := fun i : Fin 2 => (q i).map (algebraMap ℚ D)
  have hmap (f : ℚ[X]) :
      (f.map (algebraMap ℚ D)).map D.val.toRingHom = f.map (algebraMap ℚ K) := by
    rw [Polynomial.map_map]
    rfl
  have hzBad (i : Fin 3) : boundaryBad pD qD k (zD i) := by
    apply (boundary_bad_map_iff D.val.toRingHom pD qD k (zD i)).mp
    simp only [pD,qD,hmap,hzD]
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  have h01 : zD 0 ≠ zD 1 := by
    intro h
    exact huv ((hzD 0).symm.trans ((congrArg (Option.map D.val.toRingHom) h).trans (hzD 1)))
  have h02 : zD 0 ≠ zD 2 := by
    intro h
    exact huw ((hzD 0).symm.trans ((congrArg (Option.map D.val.toRingHom) h).trans (hzD 2)))
  have h12 : zD 1 ≠ zD 2 := by
    intro h
    exact hvw ((hzD 1).symm.trans ((congrArg (Option.map D.val.toRingHom) h).trans (hzD 2)))
  let T := {t : D | ∃ y : Fin 2 → ℤ, (∀ i, 1 ≤ y i) ∧ SharedBlockSupport k y ∧
      (∀ i, (pD i).eval t = (y i : D)*(qD i).eval t) ∧ (∀ i, (qD i).eval t ≠ 0)}
  have hT : T.Finite := finite_parameters_with_three_actual_bad_points pD qD k
    (zD 0) (zD 1) (zD 2) h01 h02 h12 (hzBad 0) (hzBad 1) (hzBad 2)
  have hm (n : ℕ) : algebraMap ℚ D (a n) ∈ T := by
    refine ⟨x n,fun i => by have h := (hvalue n i).1; omega,hs n,?_ ,?_⟩
    · intro i
      simp only [pD,qD,eval_map_apply]
      rw [(hvalue n i).2.2,map_mul,map_intCast]
    · intro i
      simp only [qD,eval_map_apply]
      exact fun h => (hvalue n i).2.1 ((algebraMap ℚ D).injective (by simpa using h))
  let R := (algebraMap ℚ D) ⁻¹' T
  have hR : R.Finite := hT.preimage (algebraMap ℚ D).injective.injOn
  exact finite_parameter_set_contradicts_unbounded_values (p 0) (q 0) a (fun n => x n 0)
    (fun n => hvalue n 0) R hR hm

theorem set_finite_card_le_two_of_no_three {A : Type} (T : Set A)
    (h : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, u ≠ v → u ≠ w → v ≠ w → False) :
    T.Finite ∧ T.ncard ≤ 2 := by
  classical
  by_cases hs : T.Subsingleton
  · exact ⟨hs.finite, ((Set.ncard_le_one_iff hs.finite).mpr (fun ha hb => hs ha hb)).trans (by decide)⟩
  · obtain ⟨u,hu,v,hv,huv⟩ := Set.not_subsingleton_iff.mp hs
    have he : T = {u,v} := by
      ext w
      constructor
      · intro hw
        by_contra hn
        have hne : w ≠ u ∧ w ≠ v := by simpa using hn
        exact h u hu v hv w hw huv hne.1.symm hne.2.symm
      · rintro (rfl|rfl) <;> assumption
    rw [he,Set.ncard_pair huv]
    exact ⟨Set.toFinite _,le_rfl⟩

open P931.UpstreamRadical in
theorem deleted_geometric_points_card_le_two
    (p q : Fin 2 → ℚ[X]) (k : Fin 2 → ℕ) (a : ℕ → ℚ) (x : ℕ → Fin 2 → ℤ)
    (hs : ∀ n, SharedBlockSupport k (x n))
    (hvalue : ∀ (n : ℕ) i, (n : ℤ) < x n i ∧ (q i).eval (a n) ≠ 0 ∧
      (p i).eval (a n) = (x n i : ℚ)*(q i).eval (a n)) :
    let T := {z : Option K | boundaryBad (fun i => (p i).map (algebraMap ℚ K))
      (fun i => (q i).map (algebraMap ℚ K)) k z}
    T.Finite ∧ T.ncard ≤ 2 := by
  apply set_finite_card_le_two_of_no_three
  intro u hu v hv w hw huv huw hvw
  exact no_three_deleted_geometric_points p q k a x hs hvalue u v w huv huw hvw hu hv hw

theorem chart_num_or_den_nonzero (f : RatFunc K) (z : Option K) :
    let d := max f.num.natDegree f.denom.natDegree
    let P := boundaryChart f.num d z
    let Q := boundaryChart f.denom d z
    P.eval (boundaryCenter z) ≠ 0 ∨ Q.eval (boundaryCenter z) ≠ 0 := by
  cases z with
  | some b =>
    change f.num.eval b ≠ 0 ∨ f.denom.eval b ≠ 0
    by_cases h : f.denom.eval b = 0
    · left
      intro hn
      obtain ⟨u,v,hc⟩ := RatFunc.isCoprime_num_denom f
      have he := congrArg (fun p : K[X] => p.eval b) hc
      simp [hn,h] at he
    · exact Or.inr h
  | none =>
    change (f.num.reflect (max f.num.natDegree f.denom.natDegree)).eval 0 ≠ 0 ∨
      (f.denom.reflect (max f.num.natDegree f.denom.natDegree)).eval 0 ≠ 0
    rw [finite_place_reflect_const,finite_place_reflect_const]
    by_cases h : f.num.natDegree ≤ f.denom.natDegree
    · right
      rw [max_eq_right h,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr f.denom_ne_zero
    · left
      rw [max_eq_left (by omega),coeff_natDegree]
      apply leadingCoeff_ne_zero.mpr
      intro hn
      rw [hn,natDegree_zero] at h
      omega

theorem chart_den_zero_iff_actual_pole (f : RatFunc K) (z : Option K) :
    (boundaryChart f.denom (max f.num.natDegree f.denom.natDegree) z).eval
      (boundaryCenter z) = 0 ↔ rationalPoleAt f z := by
  cases z with
  | some b => rfl
  | none =>
    change (f.denom.reflect (max f.num.natDegree f.denom.natDegree)).eval 0 = 0 ↔
      f.denom.natDegree < f.num.natDegree
    rw [finite_place_reflect_const]
    constructor
    · intro h
      by_contra! hn
      rw [max_eq_right hn,coeff_natDegree] at h
      exact (leadingCoeff_ne_zero.mpr f.denom_ne_zero) h
    · intro h
      rw [max_eq_left h.le]
      exact coeff_eq_zero_of_natDegree_lt h

theorem actual_mark_iff_chart (f : RatFunc K) (hf : Nonconstant f) (z : Option K) (c : K) :
    rationalValueAt f z c ↔
      let d := max f.num.natDegree f.denom.natDegree
      let P := boundaryChart f.num d z
      let Q := boundaryChart f.denom d z
      Q.eval (boundaryCenter z) ≠ 0 ∧ P.eval (boundaryCenter z) = c*Q.eval (boundaryCenter z) := by
  cases z with
  | some b => rfl
  | none =>
    have hsub : f - algebraMap K (RatFunc K) c ≠ 0 := sub_ne_zero.mpr (hf.ne c)
    let A := f.num-C c*f.denom
    have hA : A ≠ 0 := by
      intro h
      exact hsub (by rw [ratFunc_aeval_sub_const,show f.num-C c*f.denom = 0 from h,map_zero,zero_div])
    have hdeg : (f-algebraMap K (RatFunc K) c).intDegree =
        (A.natDegree : ℤ) - f.denom.natDegree := by
      rw [ratFunc_aeval_sub_const,RatFunc.aeval_X_left_eq_algebraMap,RatFunc.aeval_X_left_eq_algebraMap,
        RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hA) (RatFunc.algebraMap_ne_zero f.denom_ne_zero),
        RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial]
    change (f = algebraMap K (RatFunc K) c ∨
      (f-algebraMap K (RatFunc K) c).num.natDegree < (f-algebraMap K (RatFunc K) c).denom.natDegree) ↔ _
    rw [or_iff_right (hf.ne c)]
    have hdg : ((f-algebraMap K (RatFunc K) c).num.natDegree <
        (f-algebraMap K (RatFunc K) c).denom.natDegree) ↔ A.natDegree < f.denom.natDegree := by
      unfold RatFunc.intDegree at hdeg
      omega
    rw [hdg]
    change A.natDegree < f.denom.natDegree ↔
      (f.denom.reflect (max f.num.natDegree f.denom.natDegree)).eval 0 ≠ 0 ∧
      (f.num.reflect (max f.num.natDegree f.denom.natDegree)).eval 0 =
        c * (f.denom.reflect (max f.num.natDegree f.denom.natDegree)).eval 0
    rw [finite_place_reflect_const,finite_place_reflect_const]
    have hAn : A.natDegree ≤ max f.num.natDegree f.denom.natDegree :=
      (natDegree_sub_le _ _).trans (max_le_max_left _ (natDegree_C_mul_le _ _))
    have he : A.coeff (max f.num.natDegree f.denom.natDegree) =
      f.num.coeff (max f.num.natDegree f.denom.natDegree) -
        c*f.denom.coeff (max f.num.natDegree f.denom.natDegree) := by
      simp [A,coeff_C_mul]
    constructor
    · intro h
      have hfdeg : f.num.natDegree ≤ f.denom.natDegree := by
        by_contra! H
        have hh : A.natDegree = f.num.natDegree :=
          natDegree_sub_eq_left_of_natDegree_lt ((natDegree_C_mul_le _ _).trans_lt H)
        omega
      rw [max_eq_right hfdeg,coeff_natDegree]
      refine ⟨leadingCoeff_ne_zero.mpr f.denom_ne_zero,?_⟩
      rw [max_eq_right hfdeg] at he
      have hh := coeff_eq_zero_of_natDegree_lt h
      rw [hh,coeff_natDegree] at he
      exact sub_eq_zero.mp he.symm
    · rintro ⟨hQ,hP⟩
      have hfdeg : f.num.natDegree ≤ f.denom.natDegree := by
        by_contra! H
        rw [max_eq_left H.le,coeff_eq_zero_of_natDegree_lt H] at hQ
        exact hQ rfl
      have hz : A.coeff (max f.num.natDegree f.denom.natDegree) = 0 := by
        rw [he,hP,sub_self]
      rw [max_eq_right hfdeg] at hAn hz
      by_contra! h
      have heq : A.natDegree = f.denom.natDegree := le_antisymm hAn h
      rw [← heq,coeff_natDegree] at hz
      exact (leadingCoeff_ne_zero.mpr hA) hz

@[expose] def actualMarkedSet (f : RatFunc K) (k : ℕ) : Set (Option K) :=
  {z | ∃ a : ℕ, a < k ∧ rationalValueAt f z (-(a : K))}

theorem actual_marked_not_pole (f : RatFunc K) (hf : Nonconstant f) (k : ℕ)
    (z : Option K) (hz : z ∈ actualMarkedSet f k) : ¬ rationalPoleAt f z := by
  obtain ⟨a,ha,hv⟩ := hz
  have he := (actual_mark_iff_chart f hf z (-(a : K))).mp hv
  exact fun h => he.1 ((chart_den_zero_iff_actual_pole f z).mpr h)

theorem actual_boundary_subset_deleted (f : Fin 2 → RatFunc K) (k : Fin 2 → ℕ)
    (hf : ∀ i, Nonconstant (f i)) :
    let M := fun i => actualMarkedSet (f i) (k i)
    {z : Option K | rationalPoleAt (f 0) z ∨ rationalPoleAt (f 1) z} ∪
      ((M 0 \ M 1) ∪ (M 1 \ M 0)) ⊆
    {z : Option K | boundaryBad (fun i => (f i).num) (fun i => (f i).denom) k z} := by
  classical
  dsimp only
  intro z hz
  let P := fun i : Fin 2 => boundaryChart (f i).num (max (f i).num.natDegree (f i).denom.natDegree) z
  let Q := fun i : Fin 2 => boundaryChart (f i).denom (max (f i).num.natDegree (f i).denom.natDegree) z
  let b := boundaryCenter z
  change (∃ i, (Q i).eval b = 0 ∧ (P i).eval b ≠ 0) ∨ _
  by_cases hp : ∃ i, rationalPoleAt (f i) z
  · left
    obtain ⟨i,hi⟩ := hp
    have hQ : (Q i).eval b = 0 := (chart_den_zero_iff_actual_pole (f i) z).mpr hi
    exact ⟨i,hQ,(chart_num_or_den_nonzero (f i) z).resolve_right (not_not_intro hQ)⟩
  · right
    push Not at hp
    have hQ (i : Fin 2) : (Q i).eval b ≠ 0 :=
      fun h => hp i ((chart_den_zero_iff_actual_pole (f i) z).mp h)
    have hm (i : Fin 2) (a : ℕ) :
        rationalValueAt (f i) z (-(a : K)) ↔ (P i + C (a : K)*Q i).eval b = 0 := by
      rw [actual_mark_iff_chart (f i) (hf i) z]
      change (Q i).eval b ≠ 0 ∧ (P i).eval b = -(a : K)*(Q i).eval b ↔ _
      rw [and_iff_right (hQ i),eval_add,eval_mul,eval_C]
      constructor <;> intro h <;> linear_combination h
    have he (i j : Fin 2) (hi : z ∈ actualMarkedSet (f i) (k i))
        (hj : z ∉ actualMarkedSet (f j) (k j)) :
        ∃ i j : Fin 2, ∃ a : ℕ, a < k i ∧
          (P i + C (a : K)*Q i).eval b = 0 ∧
          (∀ l, (Q l).eval b ≠ 0) ∧
          (∀ c < k j, (P j + C (c : K)*Q j).eval b ≠ 0) := by
      obtain ⟨a,ha,hu⟩ := hi
      exact ⟨i,j,a,ha,(hm i a).mp hu,hQ,fun c hc h => hj ⟨c,hc,(hm j c).mpr h⟩⟩
    rcases hz with (hh | hh) | (hh | hh)
    · exact (hp 0 hh).elim
    · exact (hp 1 hh).elim
    · exact he 0 1 hh.1 hh.2
    · exact he 1 0 hh.1 hh.2

open P931.UpstreamRadical in
theorem actual_mark_budget
    (f : Fin 2 → RatFunc K) (p q : Fin 2 → ℚ[X]) (k : Fin 2 → ℕ)
    (a : ℕ → ℚ) (x : ℕ → Fin 2 → ℤ)
    (hf : ∀ i, Nonconstant (f i))
    (hp : ∀ i, (p i).map (algebraMap ℚ K) = (f i).num)
    (hq : ∀ i, (q i).map (algebraMap ℚ K) = (f i).denom)
    (hs : ∀ n, SharedBlockSupport k (x n))
    (hvalue : ∀ (n : ℕ) i, (n : ℤ) < x n i ∧ (q i).eval (a n) ≠ 0 ∧
      (p i).eval (a n) = (x n i : ℚ)*(q i).eval (a n))
    (hcommon : ∀ z, rationalPoleAt (f 0) z ↔ rationalPoleAt (f 1) z) :
    let U := {z : Option K | rationalPoleAt (f 0) z}
    let M := fun i => actualMarkedSet (f i) (k i)
    let E := (M 0 \ M 1) ∪ (M 1 \ M 0)
    E.Finite ∧ U.ncard + E.ncard ≤ 2 := by
  let U := {z : Option K | rationalPoleAt (f 0) z}
  let M := fun i => actualMarkedSet (f i) (k i)
  let E := (M 0 \ M 1) ∪ (M 1 \ M 0)
  have hsub : U ∪ E ⊆
      {z : Option K | boundaryBad (fun i => (p i).map (algebraMap ℚ K))
        (fun i => (q i).map (algebraMap ℚ K)) k z} := by
    intro z hz
    simp only [Set.mem_ofPred_eq,hp,hq]
    apply actual_boundary_subset_deleted f k hf
    rcases hz with hz|hz
    · exact Or.inl (Or.inl hz)
    · exact Or.inr hz
  obtain ⟨hfin,hcard⟩ := deleted_geometric_points_card_le_two p q k a x hs hvalue
  have hUE : (U ∪ E).Finite := hfin.subset hsub
  have hU : U.Finite := hUE.subset Set.subset_union_left
  have hE : E.Finite := hUE.subset Set.subset_union_right
  have hd : Disjoint U E := by
    refine Set.disjoint_left.mpr ?_
    intro z hz he
    rcases he with he|he
    · exact actual_marked_not_pole (f 0) (hf 0) (k 0) z he.1 hz
    · exact actual_marked_not_pole (f 1) (hf 1) (k 1) z he.1 ((hcommon z).mp hz)
  refine ⟨hE,?_⟩
  rw [← Set.ncard_union_eq hd hU hE]
  exact (Set.ncard_le_ncard hsub hfin).trans hcard

open P931.UpstreamRadical in
theorem infinite_shared_block_actual_mark_budget
    (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x) :
    ∃ f : Fin 2 → RatFunc K, ∃ p q : Fin 2 → ℚ[X], ∃ a : ℕ → ℚ,
      ∃ x : ℕ → Fin 2 → ℤ,
      (∀ i, Nonconstant (f i)) ∧
      IntermediateField.adjoin K (Set.range f) = ⊤ ∧
      (∀ i, (p i).map (algebraMap ℚ K) = (f i).num ∧
        (q i).map (algebraMap ℚ K) = (f i).denom ∧ IsCoprime (p i) (q i) ∧ (q i).Monic) ∧
      (∀ n, x n ∈ S) ∧
      (∀ (n : ℕ) (i : Fin 2), (n : ℤ) < x n i ∧ (q i).eval (a n) ≠ 0 ∧
        (p i).eval (a n) = (x n i : ℚ) * (q i).eval (a n)) ∧
      ((∃ z : Option K, (∀ i, {v : Option K | rationalPoleAt (f i) v} = {z}) ∧
        (∀ b : K, z = some b → Complex.conjAe (poleEmbedding b) = poleEmbedding b)) ∨
      (∃ b c : K, b ≠ c ∧
        Complex.conjAe (poleEmbedding b) = poleEmbedding b ∧
        Complex.conjAe (poleEmbedding c) = poleEmbedding c ∧
        (∀ i, {v : Option K | rationalPoleAt (f i) v} = {some b,some c}) ∧
        (∀ i, 0 < ((f i).denom).rootMultiplicity b ∧
          ((f i).denom).rootMultiplicity b = ((f i).denom).rootMultiplicity c))) ∧
      (let U := {z : Option K | rationalPoleAt (f 0) z}
       let M := fun i => actualMarkedSet (f i) (k i)
       let E := (M 0 \ M 1) ∪ (M 1 \ M 0)
       E.Finite ∧ U.ncard + E.ncard ≤ 2) := by
  obtain ⟨f,p,q,a,x,hf,hgen,hcoef,hx,hvalue,hpoles⟩ :=
    infinite_shared_block_actual_common_poles k hk S hS hgood
  refine ⟨f,p,q,a,x,hf,hgen,hcoef,hx,hvalue,hpoles,?_⟩
  have hcommon (z : Option K) : rationalPoleAt (f 0) z ↔ rationalPoleAt (f 1) z := by
    have hset : {v : Option K | rationalPoleAt (f 0) v} =
        {v : Option K | rationalPoleAt (f 1) v} := by
      rcases hpoles with ⟨_,h,_⟩|⟨_,_,_,_,_,h,_⟩
      · exact (h 0).trans (h 1).symm
      · exact (h 0).trans (h 1).symm
    change z ∈ {v : Option K | rationalPoleAt (f 0) v} ↔
      z ∈ {v : Option K | rationalPoleAt (f 1) v}
    rw [hset]
  exact actual_mark_budget f p q k a x hf (fun i => (hcoef i).1) (fun i => (hcoef i).2.1)
    (fun n => (hgood _ (hx n)).2) hvalue hcommon

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.boundary_bad_map_iff
#print axioms P931.UpstreamCurve.no_three_deleted_geometric_points
#print axioms P931.UpstreamCurve.set_finite_card_le_two_of_no_three
#print axioms P931.UpstreamCurve.deleted_geometric_points_card_le_two

#print axioms P931.UpstreamCurve.chart_num_or_den_nonzero
#print axioms P931.UpstreamCurve.chart_den_zero_iff_actual_pole
#print axioms P931.UpstreamCurve.actual_mark_iff_chart

#print axioms P931.UpstreamCurve.actual_marked_not_pole
#print axioms P931.UpstreamCurve.actual_boundary_subset_deleted
#print axioms P931.UpstreamCurve.actual_mark_budget

#print axioms P931.UpstreamCurve.infinite_shared_block_actual_mark_budget
