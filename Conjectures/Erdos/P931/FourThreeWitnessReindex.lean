module
public import Conjectures.Erdos.P931.FourThreeProjective

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Finset ProjectiveTransport
variable {K : Type*} [Field K] [DecidableEq K]
variable {n : ℕ} {ι κ : Type*}

/-- Mapping the real index set through an embedding preserves the
single top column and every low column, including its option tag. -/
theorem withTop_map_embedding (s : Finset ι) (e : ι↪κ) :
    withTop (s.map e)=(withTop s).map e.optionMap := by
  apply Finset.val_injective
  simp only [withTop,Finset.map,Multiset.map_cons,Multiset.map_map]
  rfl

omit [DecidableEq K] in
theorem support_map_embedding (s : Finset ι) (e : ι↪κ) (c : ι→Col n) (c' : κ→Col n)
    (hc : ∀ a,c' (e a)=c a) : support (s.map e) c'=support s c := by
  ext p
  unfold support
  constructor
  · intro hp
    obtain ⟨a,ha,hh⟩:=Finset.mem_biUnion.mp hp
    obtain ⟨b,hb,rfl⟩:=Finset.mem_map.mp ha
    rw [hc] at hh
    exact Finset.mem_biUnion.mpr ⟨b,hb,hh⟩
  · intro hp
    obtain ⟨a,ha,hh⟩:=Finset.mem_biUnion.mp hp
    refine Finset.mem_biUnion.mpr ⟨e a,Finset.mem_map.mpr ⟨a,ha,rfl⟩,?_⟩
    rwa [hc]

omit [DecidableEq K] in
theorem taylor_map_embedding (s : Finset ι) (e : ι↪κ) (w : ι→K) (w' : κ→K)
    (c : ι→Col n) (c' : κ→Col n) (hw : ∀ a,w' (e a)=w a) (hc : ∀ a,c' (e a)=c a)
    (i j z h : K) (l : Index) : taylor (s.map e) w' c' i j z h l=taylor s w c i j z h l := by
  unfold taylor
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a _
  rw [hw,hc]

theorem jets_map_embedding (A B : ℕ) (s : Finset ι) (e : ι↪κ) (w : ι→K) (w' : κ→K)
    (c : ι→Col n) (c' : κ→Col n) (hw : ∀ a,w' (e a)=w a) (hc : ∀ a,c' (e a)=c a)
    (h : jets A B s w c) : jets A B (s.map e) w' c' := by
  intro i hi j hj x y hx hy hxy l hl hlw
  rw [support_map_embedding s e c c' hc] at hl
  rw [taylor_map_embedding s e w w' c c' hw hc]
  exact h i hi j hj x y hx hy hxy l hl hlw

/-- The actual finite-matrix certificates indexed by Fin N give the
existing natural-index ActualWitness family without a new schema. -/
theorem actualWitness_of_fin (M D : ℤ) (n A B N : ℕ) (s : Finset (Fin N))
    (w : Fin N→K) (l : Fin N→Col n) (c : Col n) (hn : 0<n) (ht : c.t=0)
    (hj : jets A B (withTop s) (plus 1 w) (plus c l)) (ha : admissible M D A B s l c) :
    ActualWitness (K:=K) M D n A B := by
  let e : Fin N↪ℕ := Fin.valEmbedding
  let W (i : ℕ) : K := if h:i<N then w ⟨i,h⟩ else 0
  let L (i : ℕ) : Col n := if h:i<N then l ⟨i,h⟩ else c
  have hw (a : Fin N) : W (e a)=w a := by
    change (if h:a.val<N then w ⟨a.val,h⟩ else 0)=w a
    rw [dite_eq_left a.isLt]
  have hl (a : Fin N) : L (e a)=l a := by
    change (if h:a.val<N then l ⟨a.val,h⟩ else c)=l a
    rw [dite_eq_left a.isLt]
  have hwT (a : Option (Fin N)) : plus (1:K) W (e.optionMap a)=plus 1 w a := by
    cases a with
    | none => rfl
    | some a => exact hw a
  have hlT (a : Option (Fin N)) : plus c L (e.optionMap a)=plus c l a := by
    cases a with
    | none => rfl
    | some a => exact hl a
  refine ⟨s.map e,W,L,c,hn,ht,?_,?_⟩
  · rw [withTop_map_embedding]
    exact jets_map_embedding A B (withTop s) e.optionMap (plus 1 w) (plus 1 W) (plus c l) (plus c L) hwT hlT hj
  · refine ⟨ha.1,?_⟩
    intro a hm
    obtain ⟨b,hb,rfl⟩:=Finset.mem_map.mp hm
    rw [hl]
    exact ha.2 b hb

end Conjectures.Erdos.P931.FourThree
#print axioms Conjectures.Erdos.P931.FourThree.withTop_map_embedding
#print axioms Conjectures.Erdos.P931.FourThree.support_map_embedding
#print axioms Conjectures.Erdos.P931.FourThree.taylor_map_embedding
#print axioms Conjectures.Erdos.P931.FourThree.jets_map_embedding
#print axioms Conjectures.Erdos.P931.FourThree.actualWitness_of_fin
