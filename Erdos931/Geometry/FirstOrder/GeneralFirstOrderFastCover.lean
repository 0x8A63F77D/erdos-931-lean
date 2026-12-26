module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderDeficient
public import Erdos931.FiveThree.Case1.FiveThreeCase1Bridge

@[expose] public section

/-!
# Computation-only acceleration of the exact full-row checker

Each raw Need supplies the exact cached centre numerator/denominator,
a positive common denominator of its sparse row relation, and
integer combination coefficients. The cache is checked against the
actual rational centre once per Need. Every entry is then checked
by integer arithmetic. The theorem reduces this computation to the
existing rational coverCheck, without changing its semantics.
-/
namespace Conjectures.Erdos.P931.GeneralFirstOrder
open Finset
noncomputable section
variable {n N R : ℕ}

structure CachedRelation (R : ℕ) where
  p : ℤ
  q : ℕ
  den : ℕ
  terms : List (Fin R × ℤ)

def cachedEntry (k l : ℕ) (a : Need) (m : Col n) (p : ℤ) (q : ℕ) : ℤ :=
  if a.t ≤ m.s then
    ((fastChoose m.u a.r:ℤ)*(labelZ k a.i)^(m.u-a.r)) *
      ((fastChoose m.v a.d:ℤ)*(labelZ l a.j)^(m.v-a.d)) *
      (fastChoose m.s a.t:ℤ) * p^(m.s-a.t) * (q:ℤ)^(n-m.s)
  else 0

theorem cachedEntry_eq (k l : ℕ) (a : Need) (m : Col n) :
    cachedEntry k l a m (needCentre k l a).num (needCentre k l a).den =
      intEntry k l a m := by simp only [cachedEntry,intEntry,bin,fastChoose_eq_choose]

def intCombine (ts : List (Fin R × ℤ)) (v : Fin R → ℤ) : ℤ :=
  (ts.map (fun t => t.2*v t.1)).sum

def rationalTerms (a : CachedRelation R) : List (Fin R × ℚ) :=
  a.terms.map (fun t => (t.1,(t.2:ℚ)/a.den))

theorem combine_integer_scaled (a : CachedRelation R) (v : Fin R → ℤ) :
    combine (rationalTerms a) (fun i => (v i:ℚ)) =
      (intCombine a.terms v:ℚ)/(a.den:ℚ) := by
  unfold rationalTerms
  generalize a.den = D
  generalize a.terms = ts
  induction ts with
  | nil => simp [combine,intCombine]
  | cons t ts ih =>
    change (t.2:ℚ)/(D:ℚ)*(v t.1:ℚ)+
      combine (ts.map fun t => (t.1,(t.2:ℚ)/(D:ℚ))) (fun i => (v i:ℚ)) =
        ((t.2*v t.1+intCombine ts v : ℤ):ℚ)/(D:ℚ)
    rw [Int.cast_add,Int.cast_mul,ih,add_div]
    ring

theorem rationalEntry_of_scaled (a : CachedRelation R) (entry : ℤ) (v : Fin R → ℤ)
    (hd : 0 < a.den) (h : (a.den:ℤ)*entry = intCombine a.terms v) :
    (entry:ℚ)=combine (rationalTerms a) (fun i => (v i:ℚ)) := by
  have hn : (a.den:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : (a.den:ℚ)*(entry:ℚ) = (intCombine a.terms v:ℚ) := by exact_mod_cast h
  rw [combine_integer_scaled,eq_div_iff hn,mul_comm]
  exact e

def fastRowCheck (k l : ℕ) (cols : Fin N → Col n) (top : Col n)
    (U : Matrix (Fin R) (Fin N) ℤ) (v : Fin R → ℤ)
    (a : Need) (rel : CachedRelation R) : Bool :=
  decide (rel.p=(needCentre k l a).num ∧ rel.q=(needCentre k l a).den ∧ 0<rel.den ∧
    (rel.den:ℤ)*cachedEntry k l a top rel.p rel.q = intCombine rel.terms v ∧
    ∀ j : Fin N, (rel.den:ℤ)*cachedEntry k l a (cols j) rel.p rel.q =
      intCombine rel.terms (fun i => U i j))

def fastCoverCheckRows (k l : ℕ) (cols : Fin N → Col n) (top : Col n)
    (U : Matrix (Fin R) (Fin N) ℤ) (v : Fin R → ℤ)
    (cache : Need → CachedRelation R) (as : List Need) : Bool :=
  as.all fun a => fastRowCheck k l cols top U v a (cache a)

theorem fastCover_sound (k l A B : ℕ) (cols : Fin N → Col n) (top : Col n)
    (U : Matrix (Fin R) (Fin N) ℤ) (v : Fin R → ℤ)
    (cache : Need → CachedRelation R)
    (h : fastCoverCheckRows k l cols top U v cache (needs k l n A B)=true) :
    coverCheck k l A B cols top U v (fun a => rationalTerms (cache a))=true := by
  apply List.all_eq_true.mpr
  intro a ha
  have hrow : fastRowCheck k l cols top U v a (cache a)=true :=
    List.all_eq_true.mp h a ha
  obtain ⟨hp,hq,hd,hv,hu⟩ := of_decide_eq_true hrow
  rw [hp,hq,cachedEntry_eq] at hv
  apply decide_eq_true
  refine ⟨rationalEntry_of_scaled (cache a) _ v hd hv,?_⟩
  intro j
  have e := hu j
  rw [hp,hq,cachedEntry_eq] at e
  exact rationalEntry_of_scaled (cache a) _ _ hd e

/-- Optional division of a large finite check into a few measured
chunks; no change to the covered list. -/
theorem fastCover_append (k l : ℕ) (cols : Fin N → Col n) (top : Col n)
    (U : Matrix (Fin R) (Fin N) ℤ) (v : Fin R → ℤ)
    (cache : Need → CachedRelation R) (as bs : List Need)
    (ha : fastCoverCheckRows k l cols top U v cache as=true)
    (hb : fastCoverCheckRows k l cols top U v cache bs=true) :
    fastCoverCheckRows k l cols top U v cache (as++bs)=true := by
  unfold fastCoverCheckRows at *
  rw [List.all_append,ha,hb]
  rfl

#print axioms combine_integer_scaled
#print axioms rationalEntry_of_scaled
#print axioms fastCover_sound
#print axioms fastCover_append
end
end Conjectures.Erdos.P931.GeneralFirstOrder

