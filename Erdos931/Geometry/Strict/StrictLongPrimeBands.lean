module
public import Erdos931.Geometry.Strict.StrictLongPrimeClasses

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931

/-- Five disjoint Bertrand bands. Their lower end is k/48,
which still yields p*(p−1)>5k for k>12000. -/
theorem strictLongPrime_bands (k : ℕ) (hk : 12000<k) :
    ∃ p : Fin 5→ℕ, Function.Injective p ∧ ∀ i,
      (p i).Prime ∧ 48*(p i)>k ∧ p i<k ∧ 5*(p i-1)≤4*(k-1) ∧ 250<p i := by
  obtain ⟨p0,h0,h0l,h0u⟩ := Nat.exists_prime_lt_and_le_two_mul (k/3) (by omega)
  obtain ⟨p1,h1,h1l,h1u⟩ := Nat.exists_prime_lt_and_le_two_mul (k/6) (by omega)
  obtain ⟨p2,h2,h2l,h2u⟩ := Nat.exists_prime_lt_and_le_two_mul (k/12) (by omega)
  obtain ⟨p3,h3,h3l,h3u⟩ := Nat.exists_prime_lt_and_le_two_mul (k/24) (by omega)
  obtain ⟨p4,h4,h4l,h4u⟩ := Nat.exists_prime_lt_and_le_two_mul (k/48) (by omega)
  let p : Fin 5→ℕ := ![p0,p1,p2,p3,p4]
  refine ⟨p,?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢ <;> omega
  · intro i
    fin_cases i <;> dsimp [p] <;> refine ⟨by assumption,by omega,by omega,by omega,by omega⟩

/-- Product of any two of the primes in the selected bands exceeds
both the possible small degree and the three nearby early lengths. -/
theorem strictLongPrimeBand_product (k p q : ℕ)
    (hp : 48*p>k) (hq : 250<q) :
    4*k<p*q ∧ k+2<p*q := by
  have h := Nat.mul_le_mul_left p (show 250≤q by omega)
  omega

/-- Of five distinct primes in these bands, at most three divide
one of k,k+1,k+2.  Thus two genuine good primes remain. -/
theorem strictLongPrime_good_pair (k : ℕ) (hk : 12000<k) :
    ∃ p q : ℕ,p≠q ∧
      p.Prime ∧ 48*p>k ∧ p<k ∧ 5*(p-1)≤4*(k-1) ∧ 250<p ∧
      (∀ j : Fin 3,¬p∣k+j.val) ∧
      q.Prime ∧ 48*q>k ∧ q<k ∧ 5*(q-1)≤4*(k-1) ∧ 250<q ∧
      (∀ j : Fin 3,¬q∣k+j.val) := by
  classical
  obtain ⟨p,hp,hall⟩ := strictLongPrime_bands k hk
  let bad := (Finset.univ : Finset (Fin 5)).filter (fun i=>∃ j : Fin 3,p i∣k+j.val)
  let good := (Finset.univ : Finset (Fin 5)).filter (fun i=>¬∃ j : Fin 3,p i∣k+j.val)
  have hbad (i : bad) : ∃ j : Fin 3,p i.val∣k+j.val := (Finset.mem_filter.mp i.property).2
  let f : bad→Fin 3 := fun i=>Classical.choose (hbad i)
  have hfi : Function.Injective f := by
    intro i j he
    by_contra! hn
    have hv : i.val≠j.val := fun h=>hn (Subtype.ext h)
    have hpq : p i.val≠p j.val := fun h=>hv (hp h)
    have hd1 : p i.val∣k+(f i).val := Classical.choose_spec (hbad i)
    have hd2 : p j.val∣k+(f i).val := by rw [he]; exact Classical.choose_spec (hbad j)
    have hc := (Nat.coprime_primes (hall i.val).1 (hall j.val).1).mpr hpq
    have hh := Nat.le_of_dvd (show 0<k+(f i).val by omega) (hc.mul_dvd_of_dvd_of_dvd hd1 hd2)
    have hb := (strictLongPrimeBand_product k (p i.val) (p j.val) (hall i.val).2.1 (hall j.val).2.2.2.2).2
    have := (f i).isLt
    omega
  have hb : bad.card≤3 := by
    have h := Fintype.card_le_of_injective f hfi
    simpa using h
  have hdis : Disjoint bad good := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
  have hu : bad∪good=Finset.univ := by
    ext i
    simp only [bad,good,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    tauto
  have hc : bad.card+good.card=5 := by
    rw [←Finset.card_union_of_disjoint hdis,hu]
    simp
  have hg : 1<good.card := by omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hg
  have hgi : ∀ z : Fin 3,¬p i∣k+z.val := by simpa [good] using hi
  have hgj : ∀ z : Fin 3,¬p j∣k+z.val := by simpa [good] using hj
  obtain ⟨h1,h2,h3,h4,h5⟩ := hall i
  obtain ⟨h6,h7,h8,h9,h10⟩ := hall j
  exact ⟨p i,p j,fun h=>hij (hp h),h1,h2,h3,h4,h5,hgi,h6,h7,h8,h9,h10,hgj⟩

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLongPrime_bands
#print axioms Conjectures.Erdos.P931.strictLongPrime_good_pair
