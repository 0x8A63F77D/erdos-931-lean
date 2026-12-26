module
public import Erdos931.Geometry.Projective.P931ConjugatePoles
import Mathlib.NumberTheory.Height.NumberField
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification

/-! Finiteness of the fixed-number-field unit equation, as a direct consumer
of the official joint radical theorem and Mathlib Northcott. -/
public section
noncomputable section
namespace P931.UpstreamCurve
open NumberField Polynomial
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open scoped Polynomial

variable (L : Type) [Field L] [NumberField L]

theorem fixed_number_field_unit_equation_finite (S : Finset (Place L)) :
    {z : L | z ≠ 0 ∧ z ≠ 1 ∧ ∀ v : FinPlace L, Place.fin v ∉ S →
      v.abv z = 1 ∧ v.abv (1-z) = 1}.Finite := by
  classical
  obtain ⟨P,hP,hC⟩ := jointRadicalBound Unit (1/2 : ℝ) (by norm_num)
  obtain ⟨C,hC⟩ := hC 1 (by norm_num)
  let e := MvPolynomial.uniqueAlgEquiv ℚ Unit
  let q : ℚ[X] := e P
  have hq : q ≠ 0 := fun h => hP (e.injective (by simpa [q] using h))
  let Q := q.map (algebraMap ℚ L)
  have hQ : Q ≠ 0 := Polynomial.map_ne_zero hq
  let A : Place L → ℝ := fun v => if v ∈ S then step v else 0
  have hA : Gauge.Light A := (Gauge.light_place A).mpr
    (S.finite_toSet.subset (fun v hv => by
      by_contra hn
      change v ∉ S at hn
      exact hv (by simp [A,hn])))
  let B : ℝ := 2*(Gauge.mean A+C*cost 1 L)*Module.finrank ℚ L
  have hfin : {z : L | Height.logHeight₁ z ≤ B}.Finite := Northcott.finite_le B
  apply (hfin.union (Q.roots.toFinset.finite_toSet)).subset
  intro z hz
  let zz : Unit → L := fun _ => z
  have h0 : ∀ i, zz i ≠ 0 := fun _ => hz.1
  have h1 : ∀ i, zz i ≠ 1 := fun _ => hz.2.1
  have he : Q.eval z = MvPolynomial.aeval zz P := by
    rw [show Q = q.map (algebraMap ℚ L) from rfl, eval_map]
    simpa only [q,e,zz, MvPolynomial.aeval_def] using
      (MvPolynomial.eval₂_const_uniqueAlgEquiv (f := P) (φ := algebraMap ℚ L) (a := z))
  by_cases hzero : MvPolynomial.aeval zz P = 0
  · right
    exact Multiset.mem_toFinset.mpr ((mem_roots hQ).mpr (he.trans hzero))
  · left
    have hu := hC L zz hzero h0 h1
    have hle : Gauge.mean (jointRad zz) ≤ Gauge.mean A := by
      apply Gauge.mean_mono (light_jointRad h0 h1) hA
      intro v
      cases v with
      | inf v =>
        unfold A jointRad
        split_ifs <;> simp [step]
      | fin v =>
        by_cases hv : Place.fin v ∈ S
        · simp only [A, ite_eq_left hv, jointRad]
          split_ifs
          · exact step_nonneg _
          · exact le_rfl
        · simp only [A, ite_eq_right hv, jointRad]
          have hunit : ∀ i, (Place.fin v).abv (zz i) = 1 ∧ (Place.fin v).abv (1-zz i) = 1 := fun _ => hz.2.2 v hv
          rw [ite_eq_left hunit]
    have hh : (1/2 : ℝ)*height z ≤ Gauge.mean A+C*cost 1 L := by
      have h := hu.trans (add_le_add_left hle _)
      norm_num [zz] at h
      linarith
    rw [height_eq] at hh
    have hp : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := L)
    change Height.logHeight₁ z ≤ B
    dsimp [B]
    apply (div_le_iff₀ hp).mp
    linarith

@[expose] def projectiveRep (z : Option L) : L × L :=
  match z with
  | some b => (b,1)
  | none => (1,0)

@[expose] def projectiveBracket (X Y : L × L) : L := X.1*Y.2-X.2*Y.1

theorem projectiveBracket_ne_zero (a b : Option L) (h : a ≠ b) :
    projectiveBracket L (projectiveRep L a) (projectiveRep L b) ≠ 0 := by
  cases a <;> cases b <;> simp_all [projectiveRep,projectiveBracket,sub_ne_zero]

@[expose] def boundaryCrossRatio (a b c : Option L) (t : L) : L :=
  let A := projectiveRep L a
  let B := projectiveRep L b
  let C := projectiveRep L c
  projectiveBracket L (t,1) A * projectiveBracket L B C /
    (projectiveBracket L (t,1) C * projectiveBracket L B A)

theorem boundaryCrossRatio_sub_one (a b c : Option L) (t : L)
    (hba : b ≠ a) (htc : some t ≠ c) :
    1 - boundaryCrossRatio L a b c t =
      projectiveBracket L (t,1) (projectiveRep L b) *
        projectiveBracket L (projectiveRep L c) (projectiveRep L a) /
      (projectiveBracket L (t,1) (projectiveRep L c) *
        projectiveBracket L (projectiveRep L b) (projectiveRep L a)) := by
  have h1 := projectiveBracket_ne_zero L (some t) c htc
  have h2 := projectiveBracket_ne_zero L b a hba
  change projectiveBracket L (t,1) (projectiveRep L c) ≠ 0 at h1
  unfold boundaryCrossRatio
  field_simp
  unfold projectiveBracket
  ring

theorem boundaryCrossRatio_injective_on (a b c : Option L)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Set.InjOn (boundaryCrossRatio L a b c) {t : L | some t ≠ c} := by
  intro t ht u hu h
  have h1 := projectiveBracket_ne_zero L (some t) c ht
  have h2 := projectiveBracket_ne_zero L (some u) c hu
  have h3 := projectiveBracket_ne_zero L b a hab.symm
  have h4 := projectiveBracket_ne_zero L b c hbc
  have h5 := projectiveBracket_ne_zero L a c hac
  change projectiveBracket L (t,1) (projectiveRep L c) ≠ 0 at h1
  change projectiveBracket L (u,1) (projectiveRep L c) ≠ 0 at h2
  unfold boundaryCrossRatio at h
  have he := (div_eq_div_iff (mul_ne_zero h1 h3) (mul_ne_zero h2 h3)).mp h
  have hz : (t-u) * projectiveBracket L (projectiveRep L a) (projectiveRep L c) *
      projectiveBracket L (projectiveRep L b) (projectiveRep L c) *
      projectiveBracket L (projectiveRep L b) (projectiveRep L a) = 0 := by
    unfold projectiveBracket at he ⊢
    linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp hz).resolve_right h3)).resolve_right h4)).resolve_right h5)

theorem boundaryCrossRatio_unit (a b c : Option L) (t : L)
    (hba : b ≠ a) (htc : some t ≠ c) (v : FinPlace L) (R : ℝ) (hR : 0 < R)
    (ha : v.abv (projectiveBracket L (t,1) (projectiveRep L a)) = R)
    (hb : v.abv (projectiveBracket L (t,1) (projectiveRep L b)) = R)
    (hc : v.abv (projectiveBracket L (t,1) (projectiveRep L c)) = R)
    (hBA : v.abv (projectiveBracket L (projectiveRep L b) (projectiveRep L a)) = 1)
    (hBC : v.abv (projectiveBracket L (projectiveRep L b) (projectiveRep L c)) = 1)
    (hCA : v.abv (projectiveBracket L (projectiveRep L c) (projectiveRep L a)) = 1) :
    v.abv (boundaryCrossRatio L a b c t) = 1 ∧
      v.abv (1-boundaryCrossRatio L a b c t) = 1 := by
  constructor
  · simp only [boundaryCrossRatio,map_div₀,map_mul,ha,hBA,hBC,hc,mul_one,div_self hR.ne']
  · rw [boundaryCrossRatio_sub_one L a b c t hba htc]
    simp only [map_div₀,map_mul,hb,hCA,hc,hBA,mul_one,div_self hR.ne']

theorem finite_projective_parameters_avoiding_three
    (a b c : Option L) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (S : Finset (Place L)) :
    {t : L | some t ≠ a ∧ some t ≠ b ∧ some t ≠ c ∧
      ∀ v : FinPlace L, Place.fin v ∉ S →
        (∀ z ∈ ({a,b,c} : Set (Option L)),
        v.abv (projectiveBracket L (t,1) (projectiveRep L z)) =
          max 1 (v.abv t))}.Finite := by
  classical
  let U := {v : Place L | v.abv (projectiveBracket L (projectiveRep L b) (projectiveRep L a)) ≠ 1}
  let V := {v : Place L | v.abv (projectiveBracket L (projectiveRep L b) (projectiveRep L c)) ≠ 1}
  let W := {v : Place L | v.abv (projectiveBracket L (projectiveRep L c) (projectiveRep L a)) ≠ 1}
  have hU : U.Finite := Place.hasFiniteMulSupport (projectiveBracket_ne_zero L b a hab.symm)
  have hV : V.Finite := Place.hasFiniteMulSupport (projectiveBracket_ne_zero L b c hbc)
  have hW : W.Finite := Place.hasFiniteMulSupport (projectiveBracket_ne_zero L c a hac.symm)
  let D := S ∪ hU.toFinset ∪ hV.toFinset ∪ hW.toFinset
  apply Set.Finite.of_finite_image (f := boundaryCrossRatio L a b c)
  · apply (fixed_number_field_unit_equation_finite L D).subset
    rintro z ⟨t,ht,rfl⟩
    have hta := projectiveBracket_ne_zero L (some t) a ht.1
    have htb := projectiveBracket_ne_zero L (some t) b ht.2.1
    have htc := projectiveBracket_ne_zero L (some t) c ht.2.2.1
    change projectiveBracket L (t,1) (projectiveRep L a) ≠ 0 at hta
    change projectiveBracket L (t,1) (projectiveRep L b) ≠ 0 at htb
    change projectiveBracket L (t,1) (projectiveRep L c) ≠ 0 at htc
    refine ⟨?_,?_,?_⟩
    · exact div_ne_zero (mul_ne_zero hta (projectiveBracket_ne_zero L b c hbc))
        (mul_ne_zero htc (projectiveBracket_ne_zero L b a hab.symm))
    · intro h
      have hh := boundaryCrossRatio_sub_one L a b c t hab.symm ht.2.2.1
      rw [h, sub_self] at hh
      exact (div_ne_zero (mul_ne_zero htb (projectiveBracket_ne_zero L c a hac.symm))
        (mul_ne_zero htc (projectiveBracket_ne_zero L b a hab.symm))) hh.symm
    · intro v hv
      have hh : Place.fin v ∉ S ∧ Place.fin v ∉ hU.toFinset ∧
          Place.fin v ∉ hV.toFinset ∧ Place.fin v ∉ hW.toFinset := by
        simpa [D,or_assoc] using hv
      have hba : v.abv (projectiveBracket L (projectiveRep L b) (projectiveRep L a)) = 1 := by
        by_contra hn
        exact hh.2.1 (hU.mem_toFinset.mpr hn)
      have hbc' : v.abv (projectiveBracket L (projectiveRep L b) (projectiveRep L c)) = 1 := by
        by_contra hn
        exact hh.2.2.1 (hV.mem_toFinset.mpr hn)
      have hca : v.abv (projectiveBracket L (projectiveRep L c) (projectiveRep L a)) = 1 := by
        by_contra hn
        exact hh.2.2.2 (hW.mem_toFinset.mpr hn)
      exact boundaryCrossRatio_unit L a b c t hab.symm ht.2.2.1 v _ (by positivity)
        (ht.2.2.2 v hh.1 a (by simp)) (ht.2.2.2 v hh.1 b (by simp))
        (ht.2.2.2 v hh.1 c (by simp)) hba hbc' hca
  · intro t ht u hu he
    exact boundaryCrossRatio_injective_on L a b c hab hac hbc ht.2.2.1 hu.2.2.1 he

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.fixed_number_field_unit_equation_finite

#print axioms P931.UpstreamCurve.projectiveBracket_ne_zero
#print axioms P931.UpstreamCurve.boundaryCrossRatio_sub_one
#print axioms P931.UpstreamCurve.boundaryCrossRatio_injective_on
#print axioms P931.UpstreamCurve.boundaryCrossRatio_unit

#print axioms P931.UpstreamCurve.finite_projective_parameters_avoiding_three
