module
public import Erdos931.FourThree.Case3.Source.FourThreeCase3SourceDefs

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3DropStep {α : Type*} (xs u v : List α) (a n : ℕ)
    (h : xs.drop a = u ++ v) (hu : u.length = n) : xs.drop (a+n) = v := by
  rw [← List.drop_drop, h]
  exact List.drop_left' hu

theorem case3CoverStep {α : Type*} (f : ℕ → List α) (xs u v : List α) (i : ℕ)
    (h : (List.range i).flatMap f ++ (u ++ v) = xs) (hf : f i = u) :
    (List.range (i+1)).flatMap f ++ v = xs := by
  simpa only [List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, hf, List.append_assoc] using h

theorem case3PortDisjoint {α : Type*} [DecidableEq α] (xs ys : List α)
    (h : xs.all (fun x => decide (x ∉ ys)) = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := by
  intro a ha b hb hab
  subst b
  exact (of_decide_eq_true (List.all_eq_true.mp h _ ha)) hb

lemma case3PortLookupMem {l : List (Case3RowKey × List (ℕ × ℤ))}
    (hn : (l.map Prod.fst).Nodup) {k : Case3RowKey} {v : List (ℕ × ℤ)}
    (h : (k, v) ∈ l) : case3LookupB l k = v := by
  induction l generalizing k v with
  | nil => simp at h
  | cons e es ih =>
    rcases e with ⟨k0, v0⟩
    simp only [List.map_cons, List.nodup_cons] at hn
    simp only [List.mem_cons] at h
    rcases h with heq | hmem
    · cases heq
      simp [case3LookupB]
    · have hne : k0 ≠ k := by
        intro hk
        apply hn.1
        exact List.mem_map.mpr ⟨(k, v), hmem, by simp [hk]⟩
      simp [case3LookupB, hne]
      exact ih hn.2 hmem

end Conjectures.Erdos.P931.FourThree
