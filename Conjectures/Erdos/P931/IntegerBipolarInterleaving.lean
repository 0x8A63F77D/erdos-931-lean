module
public import Conjectures.Erdos.P931.IntegerBipolarRolle
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Fin.Basic

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators

@[expose] def orderedRealRoots (P : ℝ[X]) (n : ℕ) (h : P.roots.card=n) : Fin n→ℝ :=
  fun i=>(P.roots.sort (·≤·)).get ⟨i.val,by rw [Multiset.length_sort,h]; exact i.isLt⟩

theorem orderedRealRoots_mono (P : ℝ[X]) (n : ℕ) (h : P.roots.card=n) :
    Monotone (orderedRealRoots P n h) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl|hh
  · rfl
  · unfold orderedRealRoots
    exact (Multiset.pairwise_sort _ _).rel_get_of_lt hh

theorem orderedRealRoots_enum (P : ℝ[X]) (n : ℕ) (h : P.roots.card=n) :
    Finset.univ.val.map (orderedRealRoots P n h)=P.roots := by
  rw [Fin.univ_val_map]
  have he : List.ofFn (orderedRealRoots P n h)=P.roots.sort (·≤·) := by
    apply List.ext_getElem
    · rw [List.length_ofFn,Multiset.length_sort,h]
    · intro i hi hj
      rw [List.getElem_ofFn]
      rfl
  rw [he,Multiset.sort_eq]

theorem orderedRealRoots_mem (P : ℝ[X]) (n : ℕ) (h : P.roots.card=n) (i : Fin n) :
    orderedRealRoots P n h i∈P.roots := by
  rw [← orderedRealRoots_enum P n h]
  exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩

theorem root_enum_count (P : ℝ[X]) (n : ℕ) (A : Fin n→ℝ)
    (h : Finset.univ.val.map A=P.roots) (x : ℝ) :
    P.roots.count x=(Finset.univ.filter fun i=>x=A i).card := by
  rw [← h,Multiset.count_map]
  rfl

/-- The sorted multiset of roots of a split polynomial interlaces the
sorted distinct derivative roots, counting repeated critical
endpoints in both neighboring branches. -/
theorem integerBipolar_interleaving
    (P : ℝ[X]) (n : ℕ) (hdeg : P.natDegree=n+2)
    (hP : P.Splits) (hD : P.derivative.roots.Nodup) :
    ∃ A : Fin (n+2)→ℝ, ∃ D : Fin (n+1)→ℝ,
      Monotone A ∧ StrictMono D ∧
      Finset.univ.val.map A=P.roots ∧ Finset.univ.val.map D=P.derivative.roots ∧
      ∀ i : Fin (n+1),A i.castSucc≤D i ∧ D i≤A i.succ := by
  classical
  have hcard : P.roots.card=n+2 := hP.natDegree_eq_card_roots.symm.trans hdeg
  have hdercard : P.derivative.roots.card=n+1 := by
    have hb := P.card_roots_le_derivative
    rw [hcard] at hb
    have hc := card_roots' P.derivative
    rw [natDegree_derivative,hdeg] at hc
    omega
  have hp : P≠0 := by intro h; rw [h,natDegree_zero] at hdeg; omega
  have hdp : P.derivative≠0 := by
    intro h; have e := congrArg natDegree h
    rw [natDegree_derivative,hdeg,natDegree_zero] at e
    omega
  let A := orderedRealRoots P (n+2) hcard
  have hA := orderedRealRoots_mono P (n+2) hcard
  have hAe := orderedRealRoots_enum P (n+2) hcard
  have hAm (i : Fin (n+2)) : A i∈P.roots := orderedRealRoots_mem P (n+2) hcard i
  have hcount (x : ℝ) : P.roots.count x≤2 := by
    have h := rootMultiplicity_sub_one_le_derivative_rootMultiplicity P x
    rw [← count_roots,← count_roots] at h
    have h' := Multiset.nodup_iff_count_le_one.mp hD x
    omega
  have hno3 (i j k : Fin (n+2)) (hij : i<j) (hjk : j<k)
      (h1 : A i=A j) (h2 : A j=A k) : False := by
    have he := root_enum_count P (n+2) A hAe (A j)
    have hsub : ({i,j,k}:Finset (Fin (n+2)))⊆Finset.univ.filter (fun a=>A j=A a) := by
      intro a ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl|rfl <;> simp [h1,h2]
    have hc : ({i,j,k}:Finset (Fin (n+2))).card=3 := by
      rw [Finset.card_insert_of_notMem (by simp [hij.ne,(hij.trans hjk).ne]),
        Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hjk.ne),
        Finset.card_singleton]
    have hh := Finset.card_le_card hsub
    rw [hc,← he] at hh
    have hbound := hcount (A j)
    omega
  have hchoice (i : Fin (n+1)) :
      ∃ c∈P.derivative.roots, A i.castSucc≤c ∧ c≤A i.succ ∧
        (A i.castSucc<A i.succ→A i.castSucc<c ∧ c<A i.succ) := by
    have hl : A i.castSucc≤A i.succ := hA (by change i.val ≤ i.val+1; omega)
    by_cases ht : A i.castSucc<A i.succ
    · obtain ⟨c,hc,hz⟩ := exists_deriv_eq_zero ht P.continuousOn
        (((mem_roots hp).mp (hAm i.castSucc)).trans ((mem_roots hp).mp (hAm i.succ)).symm)
      have hmem : c∈P.derivative.roots := by
        rw [mem_roots hdp,IsRoot,← P.deriv]
        exact hz
      exact ⟨c,hmem,hc.1.le,hc.2.le,fun _=>hc⟩
    · have he := le_antisymm hl (le_of_not_gt ht)
      have hcc := root_enum_count P (n+2) A hAe (A i.castSucc)
      have hsub : ({i.castSucc,i.succ}:Finset (Fin (n+2)))⊆
          Finset.univ.filter (fun a=>A i.castSucc=A a) := by
        intro a ha
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with rfl|rfl <;> simp [he]
      have hc : ({i.castSucc,i.succ}:Finset (Fin (n+2))).card=2 := by
        rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton]; intro hz; have := congrArg Fin.val hz; simp at this),
          Finset.card_singleton]
      have hh := Finset.card_le_card hsub
      rw [hc,← hcc] at hh
      have hmul := rootMultiplicity_sub_one_le_derivative_rootMultiplicity P (A i.castSucc)
      rw [← count_roots,← count_roots] at hmul
      have hpos : 0<P.derivative.roots.count (A i.castSucc) := by omega
      exact ⟨A i.castSucc,Multiset.count_pos.mp hpos,le_rfl,hl,fun h=>False.elim (ht h)⟩
  choose D hDm hDl hDu hStrict using hchoice
  have hDs : StrictMono D := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have he : i.castSucc.succ=i.succ.castSucc := Fin.ext rfl
    have hmid : A i.castSucc.succ=A i.succ.castSucc := congrArg A he
    by_cases ht : A i.castSucc.castSucc<A i.castSucc.succ
    · exact ((hStrict i.castSucc ht).2.trans_le (hmid ▸ hDl i.succ))
    by_cases ht' : A i.succ.castSucc<A i.succ.succ
    · exact ((hDu i.castSucc).trans_lt (hmid ▸ (hStrict i.succ ht').1))
    have h1 : A i.castSucc.castSucc=A i.castSucc.succ :=
      le_antisymm (hA (by change i.val ≤ i.val+1; omega)) (le_of_not_gt ht)
    have h2 : A i.succ.castSucc=A i.succ.succ :=
      le_antisymm (hA (by change i.val+1 ≤ i.val+1+1; omega)) (le_of_not_gt ht')
    exact False.elim (hno3 i.castSucc.castSucc i.castSucc.succ i.succ.succ
      (by change i.val < i.val+1; omega) (by change i.val+1 < i.val+1+1; omega) h1 (hmid.trans h2))
  have hsub : Finset.univ.image D⊆P.derivative.roots.toFinset := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr (hDm i)
  have hEq : Finset.univ.image D=P.derivative.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injective _ hDs.injective,Finset.card_univ,Fintype.card_fin,
      Multiset.toFinset_card_of_nodup hD,hdercard]
  have hDe : Finset.univ.val.map D=P.derivative.roots := by
    calc
      _ = (Finset.univ.image D).val := (Finset.image_val_of_injOn hDs.injective.injOn).symm
      _ = _ := by rw [hEq,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr hD]
  exact ⟨A,D,hA,hDs,hAe,hDe,fun i=>⟨hDl i,hDu i⟩⟩

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.orderedRealRoots_enum
#print axioms Conjectures.Erdos.P931.integerBipolar_interleaving
