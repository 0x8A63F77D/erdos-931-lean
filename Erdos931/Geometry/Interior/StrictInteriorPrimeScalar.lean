module
public import Erdos931.Geometry.Interior.StrictInteriorLongLate

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
noncomputable section

/-- Exact integer form of Nagura's prime interval theorem. This is an
explicit external number-theoretic input, not a new Lean axiom. -/
def strictNagura : Prop :=
  ∀ x : ℕ,25≤x→∃ p : ℕ,p.Prime ∧ x<p ∧ 5*p<6*x

/-- A sufficient prime choice from the paper, in wholly integral form. -/
def strictLongPrime (k p : ℕ) : Prop :=
  p.Prime ∧ 3≤p ∧ p<k ∧ k+3≤2*p ∧ 5*(p-1)≤4*(k-1) ∧ 9*k<p*(p-1)

theorem strictLongPrime_pair (hN : strictNagura) (k : ℕ) (hk : 25≤k) :
    ∃ p q : ℕ,p<q ∧ strictLongPrime k p ∧ strictLongPrime k q := by
  by_cases h48 : 48≤k
  · let x := (k+2)/2
    have hx : 25≤x := by dsimp [x]; omega
    obtain ⟨p,hp,hxp,hp6⟩ := hN x hx
    obtain ⟨q,hq,hpq,hq6⟩ := hN p (by omega)
    have hxk : 2*x≤k+2 ∧ k+1≤2*x := by dsimp [x]; omega
    have hsmall (a : ℕ) (ha : p≤a) (haq : a≤q) (hprime : a.Prime) :
        strictLongPrime k a := by
      have hlow : k+3≤2*a := by omega
      have hu : 5*(a-1)≤4*(k-1) := by omega
      have hakt : a<k := by omega
      have hsq : 9*k<a*(a-1) := by
        have ha0 : 19≤a-1 := by omega
        have hmul := Nat.mul_le_mul_left a ha0
        omega
      exact ⟨hprime,by omega,hakt,hlow,hu,hsq⟩
    exact ⟨p,q,hpq,hsmall p le_rfl (by omega) hp,hsmall q (by omega) le_rfl hq⟩
  · have hfix (a b p q : ℕ) (ha : a≤k) (hb : k≤b)
        (hp : p.Prime) (hq : q.Prime) (hpq : p<q)
        (hpa : 3≤p) (hqa : q<a) (hpb : b+3≤2*p)
        (hqb : 5*(q-1)≤4*(a-1)) (hpd : 9*b<p*(p-1))
        (hqd : 9*b<q*(q-1)) :
        ∃ p q : ℕ,p<q ∧ strictLongPrime k p ∧ strictLongPrime k q :=
      ⟨p,q,hpq,⟨hp,hpa,by omega,by omega,by omega,by omega⟩,
        ⟨hq,by omega,by omega,by omega,by omega,by omega⟩⟩
    by_cases h30 : k≤30
    · exact hfix 25 30 17 19 hk h30 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    by_cases h35 : k≤35
    · exact hfix 31 35 19 23 (by omega) h35 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    by_cases h43 : k≤43
    · exact hfix 36 43 23 29 (by omega) h43 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hfix 44 47 29 31 (by omega) (by omega) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Three distinct residue classes with exactly one label each.
This supplies c_p(L)=1 without relying on any numerical sorting. -/
def strictThreeSingleClasses (L p : ℕ) : Prop :=
  ∃ r : Fin 3→ℕ, Function.Injective r ∧
    ∀ i, r i<p ∧ r i<L ∧ ∀ a<L,a%p=r i→a=r i

theorem strictThreeSingleClasses_of_window (L p : ℕ) (hL : 3≤L)
    (hp : 3≤p) (h : L+3≤2*p) : strictThreeSingleClasses L p := by
  let r : Fin 3→ℕ := fun i=>min L p-3+i.val
  refine ⟨r,?_,?_⟩
  · intro i j hij
    apply Fin.ext
    change min L p-3+i.val=min L p-3+j.val at hij
    omega
  · intro i
    have hi := i.isLt
    have hm : 3≤min L p := le_min hL hp
    have hrl : r i<L := by dsimp [r]; omega
    have hrp : r i<p := by dsimp [r]; omega
    have hrL : L≤r i+p := by
      dsimp [r]
      rcases le_total L p with he|he
      · rw [min_eq_left he]; omega
      · rw [min_eq_right he]; omega
    refine ⟨hrp,hrl,?_⟩
    intro a ha ham
    have he := Nat.mod_add_div a p
    rw [ham] at he
    by_cases hz : a/p=0
    · simp [hz] at he
      omega
    · have hh := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hz)
      simp at hh
      omega

/-- The actual disk-tree inequality specialized to primes with
three singleton classes. This is the precise still-unported geometry
interface. No inequality is introduced as an axiom. -/
def strictLongDiskInequality (k l M D : ℕ) : Prop :=
  ∀ p : ℕ,p.Prime→3≤p→p<k→strictThreeSingleClasses k p→
    strictThreeSingleClasses l p→D<p*p→(min l p-1)*D>(p-1)*M→
    (p*(p-1)-k)*(M%p)≤D

theorem strictLongPrime_divides (k l M D p : ℕ) (hl : 10≤l) (hlk : l≤k)
    (_hM : 0<M) (hMD : M<D) (hsmall : M≤4*(l-3))
    (hlo : (k-1)*M<l*D) (hhi : (l-1)*D<k*M)
    (hP : strictLongPrime k p) (hDisk : strictLongDiskInequality k l M D) : p∣M := by
  obtain ⟨hp,hp3,hpk,hwindow,hupper,hsq⟩ := hP
  have hD : D<4*k := by
    by_contra! h
    have he := Nat.mul_le_mul_left (l-1) h
    have hf := Nat.mul_le_mul_left k hsmall
    have hh : (l-1)*(4*k)≥k*(4*(l-3)) := by
      have hc := Nat.mul_le_mul_left (4*k) (show l-3≤l-1 by omega)
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hc
    omega
  have hpD : D<p*p := by
    have he := Nat.mul_le_mul_left p (show p-1≤p by omega)
    omega
  have hJ : (p-1)*M<(min l p-1)*D := by
    rcases le_total p l with hpl | hlp
    · rw [min_eq_right hpl]
      exact Nat.mul_lt_mul_of_pos_left hMD (by omega)
    · rw [min_eq_left hlp]
      have ha : (p-1)*l≤(l-1)*(k-1) := by
        have he := Nat.mul_le_mul_right l hupper
        have hz := Nat.mul_le_mul_right (k-1) (show 4*l≤5*(l-1) by omega)
        have hh : 5*((p-1)*l)≤5*((l-1)*(k-1)) := by nlinarith only [he,hz]
        omega
      have he := Nat.mul_le_mul_right M ha
      have hf := Nat.mul_lt_mul_of_pos_left hlo (show 0<l-1 by omega)
      have hh : l*((p-1)*M)<l*((l-1)*D) := by nlinarith only [he,hf]
      exact Nat.lt_of_mul_lt_mul_left hh
  have hineq := hDisk p hp hp3 hpk
    (strictThreeSingleClasses_of_window k p (by omega) hp3 hwindow)
    (strictThreeSingleClasses_of_window l p (by omega) hp3 (by omega)) hpD hJ
  have hrem : M%p=0 := by
    by_contra Hz
    have hh := Nat.mul_le_mul_left (p*(p-1)-k) (show 1≤M%p by omega)
    simp at hh
    omega
  exact Nat.dvd_of_mod_eq_zero hrem

/-- Small-prime scalar conclusion, with only Nagura and the explicit
disk-tree interface as inputs. -/
theorem strictLong_smallPrime_degree (k l M D : ℕ) (hk : 25≤k) (hl : 10≤l)
    (hlk : l≤k) (hM : 0<M) (hMD : M<D)
    (hlo : (k-1)*M<l*D) (hhi : (l-1)*D<k*M)
    (hN : strictNagura) (hDisk : strictLongDiskInequality k l M D) : 4*(l-3)<M := by
  by_contra! hsmall
  obtain ⟨p,q,hpq,hp,hq⟩ := strictLongPrime_pair hN k hk
  have hd := strictLongPrime_divides k l M D p hl hlk hM hMD hsmall hlo hhi hp hDisk
  have he := strictLongPrime_divides k l M D q hl hlk hM hMD hsmall hlo hhi hq hDisk
  have hc : p.Coprime q := (Nat.coprime_primes hp.1 hq.1).mpr (by omega)
  have hprod := hc.mul_dvd_of_dvd_of_dvd hd he
  have hle := Nat.le_of_dvd hM hprod
  have hs := hp.2.2.2.2.2
  have hh := Nat.mul_le_mul_left p (show p-1≤q by omega)
  omega

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- Long-late exclusion with precisely the two outstanding inputs:
Nagura's theorem and the special-case nonarchimedean disk inequality. -/
theorem strictLongLate_of_primeInputs (k l : ℕ) (F G : InfinityPoleMap K)
    (hk : 25≤k) (hl : 10≤l) (hlk : l≤k) (hMD : F.M<G.M)
    (hlo : ((k:ℤ)-1)*(F.M:ℤ)<(l:ℤ)*G.M)
    (hhi : ((l:ℤ)-1)*(G.M:ℤ)<(k:ℤ)*F.M)
    (hp : F.poles=G.poles)
    (hj : (exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (hN : strictNagura) (hDisk : strictLongDiskInequality k l F.M G.M) : False := by
  have hk1 : ((k-1:ℕ):ℤ)=(k:ℤ)-1 := by omega
  have hl1 : ((l-1:ℕ):ℤ)=(l:ℤ)-1 := by omega
  have hlow : (k-1)*F.M<l*G.M := by
    rw [← hk1] at hlo
    exact_mod_cast hlo
  have hhigh : (l-1)*G.M<k*F.M := by
    rw [← hl1] at hhi
    exact_mod_cast hhi
  have hlarge := strictLong_smallPrime_degree k l F.M G.M hk hl hlk F.M_pos hMD hlow hhigh hN hDisk
  exact strictCubic_longLate_exclusion k l F G hk hl hlo hhi hp hj hinf hfin hgen hlarge

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLongPrime_pair
#print axioms Conjectures.Erdos.P931.strictThreeSingleClasses_of_window
#print axioms Conjectures.Erdos.P931.strictLongPrime_divides
#print axioms Conjectures.Erdos.P931.strictLong_smallPrime_degree

#print axioms Conjectures.Erdos.P931.strictLongLate_of_primeInputs
