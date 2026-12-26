module
public import Conjectures.Erdos.P931.IntegerBipolarMotion

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators

/-- On an even-degree polynomial with positive leading coefficient,
the paired inverse branches move in alternating directions when
the level increases. This uses the exact root product and the
common Rolle separators, not an unproved monotonicity assertion. -/
theorem integerBipolar_alternating_motion
    {d : ℕ} (P : ℝ[X]) (a b : ℝ) (hab : a<b)
    (hp : 0<P.leadingCoeff) (hdeg : 0<P.natDegree)
    (A B : Fin (2*d)→ℝ)
    (hAe : Finset.univ.val.map A=(P-C a).roots) (ha : (P-C a).Splits)
    (hBv : ∀ j,P.eval (B j)=b)
    (hsep : ∀ i j,i<j→A i<B j ∧ B i<A j) :
    ∀ i,(i.val%2=0→B i<A i) ∧ (i.val%2=1→A i<B i) := by
  classical
  intro i
  let L := Finset.Iio i
  let R := Finset.Ioi i
  have hU : (Finset.univ:Finset (Fin (2*d)))=insert i (L ∪ R) := by
    ext j
    simp only [L,R,Finset.mem_univ,Finset.mem_insert,Finset.mem_union,Finset.mem_Iio,Finset.mem_Ioi,true_iff]
    rcases lt_trichotomy j i with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hi : i∉L∪R := by simp [L,R]
  have hdis : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro j hL hR
    have h1 := Finset.mem_Iio.mp hL
    have h2 := Finset.mem_Ioi.mp hR
    exact (not_lt_of_ge h1.le) h2
  let U := ∏ j∈L,(B i-A j)
  let V := ∏ j∈R,(A j-B i)
  have hUpos : 0<U := Finset.prod_pos (fun j hj=>sub_pos.mpr (hsep j i (Finset.mem_Iio.mp hj)).1)
  have hVpos : 0<V := Finset.prod_pos (fun j hj=>sub_pos.mpr (hsep i j (Finset.mem_Ioi.mp hj)).2)
  have hRprod : ∏ j∈R,(B i-A j)=(-1:ℝ)^R.card*V := by
    calc
      _=∏ j∈R,(-1:ℝ)*(A j-B i) := Finset.prod_congr rfl (fun j _=>by ring)
      _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const]
  have hprod := root_enum_eval_product P a A hAe ha hdeg (B i)
  rw [hBv i,hU,Finset.prod_insert hi,Finset.prod_union hdis,hRprod] at hprod
  have hcard : R.card=2*d-1-i.val := Fin.card_Ioi i
  have hiN : i.val<2*d := i.isLt
  constructor
  · intro he
    have hodd : Odd R.card := by
      rw [hcard]
      exact ⟨(2*d-1-i.val)/2,by omega⟩
    rw [hodd.neg_one_pow] at hprod
    have h : b-a=-(P.leadingCoeff*U*V)*(B i-A i) := by
      rw [hprod]
      dsimp only [U]
      ring
    by_contra! hn
    have hn' := mul_nonpos_of_nonpos_of_nonneg (show -(P.leadingCoeff*U*V)≤0 by exact neg_nonpos.mpr (by positivity))
      (sub_nonneg.mpr hn)
    linarith only [h,hn',hab]
  · intro he
    have heven : Even R.card := by
      rw [hcard]
      exact ⟨(2*d-1-i.val)/2,by omega⟩
    rw [heven.neg_one_pow,one_mul] at hprod
    have h : b-a=(P.leadingCoeff*U*V)*(B i-A i) := by
      rw [hprod]
      dsimp only [U]
      ring
    by_contra! hn
    have hn' := mul_nonpos_of_nonneg_of_nonpos (show 0≤P.leadingCoeff*U*V by positivity)
      (sub_nonpos.mpr hn)
    linarith only [h,hn',hab]

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.integerBipolar_alternating_motion
