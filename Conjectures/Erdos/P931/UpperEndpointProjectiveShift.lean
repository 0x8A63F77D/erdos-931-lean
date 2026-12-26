module
public import Conjectures.Erdos.P931.UpperEndpointRealSupport

/-! Exact coordinate transport for poles and both full marked sets
at arbitrary finite real label sets. The shift is composed of two
already-verified reciprocal charts; its point equivalence moves
zero to the selected real special point and fixes infinity. -/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial ProjectiveTransport
noncomputable section

theorem mem_map_equiv_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α≃β) (S : Finset α) (T : Finset β) (h : S.map e.toEmbedding=T)
    (p : α) : p∈S↔e p∈T := by
  rw [← h]
  constructor
  · intro hp
    exact Finset.mem_map.mpr ⟨p,hp,rfl⟩
  · intro hp
    obtain ⟨q,hq,hqp⟩ := Finset.mem_map.mp hp
    have he : q=p := e.injective hqp
    exact he ▸ hq

theorem upperSpecial_change
    (base : Point ℂ) (f g : RatFunc ℂ)
    (hf : ∀ c : ℂ,f≠RatFunc.C c) (hg : ∀ c : ℂ,g≠RatFunc.C c)
    (S T : Finset ℂ) :
    (upperSpecial (parameterChange base f) (parameterChange base g) S T).map
      (pointChange base).toEmbedding=upperSpecial f g S T := by
  have hf0 : f≠0 := by simpa only [map_zero] using hf 0
  apply map_equiv_finset
  intro P
  have hp := mem_map_equiv_iff _ _ _ (pPoles_change base hf0) P
  have hm := mem_map_equiv_iff _ _ _ (pMarks_change base hf S) P
  have hn := mem_map_equiv_iff _ _ _ (pMarks_change base hg T) P
  unfold upperSpecial upperExclusive
  simp only [Finset.mem_union,Finset.mem_sdiff,hp,hm,hn]

def upperShift (t : ℂ) : RatFunc ℂ →ₐ[ℂ] RatFunc ℂ :=
  (parameterChange (some (0:ℂ))).comp (parameterChange (some t))

def upperShiftPoint (t : ℂ) : Point ℂ≃Point ℂ :=
  (pointChange (some (0:ℂ))).trans (pointChange (some t))

theorem upperShiftPoint_infty (t : ℂ) : upperShiftPoint t none=none := by
  change chartPoint t (chartPoint 0 none)=none
  simp [chartPoint]

theorem upperShiftPoint_zero (t : ℂ) : upperShiftPoint t (some 0)=some t := by
  change chartPoint t (chartPoint 0 (some 0))=some t
  simp [chartPoint]

theorem upperShift_order (t : ℂ) (P : Point ℂ) (f : RatFunc ℂ) (hf : f≠0) :
    pOrder P (upperShift t f)=pOrder (upperShiftPoint t P) f := by
  change pOrder P (parameterChange (some (0:ℂ)) (parameterChange (some t) f))=
    pOrder (pointChange (some t) (pointChange (some (0:ℂ)) P)) f
  rw [parameterChange_order _ _ ((_root_.map_ne_zero (parameterChange (some t))).mpr hf),
    parameterChange_order _ _ hf]

theorem upperShift_polePart (t : ℂ) (P : Point ℂ) (f : RatFunc ℂ) (hf : f≠0) :
    polePart P (upperShift t f)=polePart (upperShiftPoint t P) f := by
  rw [polePart,polePart,upperShift_order t P f hf]

theorem upperShift_nonconstant (t : ℂ) (f : RatFunc ℂ)
    (hf : ∀ c : ℂ,f≠RatFunc.C c) : ∀ c : ℂ,upperShift t f≠RatFunc.C c :=
  parameterChange_nonConstant (some 0) _
    (parameterChange_nonConstant (some t) f hf)

theorem upperShift_fixed (t : ℂ) (ht : t.im=0) (f : RatFunc ℂ) (hf : conjRat f=f) :
    conjRat (upperShift t f)=upperShift t f :=
  parameterChange_fixed (some (0:ℂ)) (by simp [realPoint]) _
    (parameterChange_fixed (some t) ht f hf)

theorem upperShift_poles (t : ℂ) (f : RatFunc ℂ) (hf : f≠0) :
    (pPoles (upperShift t f)).map (upperShiftPoint t).toEmbedding=pPoles f := by
  apply map_equiv_finset
  intro P
  rw [mem_pPoles _ ((_root_.map_ne_zero (upperShift t)).mpr hf),
    mem_pPoles _ hf,upperShift_order t P f hf]

theorem upperShift_marks (t : ℂ) (f : RatFunc ℂ)
    (hf : ∀ c : ℂ,f≠RatFunc.C c) (S : Finset ℂ) :
    (pMarks (upperShift t f) S).map (upperShiftPoint t).toEmbedding=pMarks f S := by
  apply map_equiv_finset
  intro P
  rw [mem_pMarks _ (upperShift_nonconstant t f hf),mem_pMarks _ hf]
  have h (c : ℂ) : pOrder P (upperShift t f-RatFunc.C c)=
      pOrder (upperShiftPoint t P) (f-RatFunc.C c) := by
    calc
      _=pOrder P (upperShift t (f-RatFunc.C c)) := by
        have hc : upperShift t (RatFunc.C c)=RatFunc.C c := (upperShift t).commutes c
        rw [map_sub,hc]
      _=_ := upperShift_order t P _ (sub_ne_zero.mpr (hf c))
  simp only [h]

theorem upperShift_special (t : ℂ) (f g : RatFunc ℂ)
    (hf : ∀ c : ℂ,f≠RatFunc.C c) (hg : ∀ c : ℂ,g≠RatFunc.C c)
    (S T : Finset ℂ) :
    (upperSpecial (upperShift t f) (upperShift t g) S T).map (upperShiftPoint t).toEmbedding=
      upperSpecial f g S T := by
  have hf0 : f≠0 := by simpa only [map_zero] using hf 0
  apply map_equiv_finset
  intro P
  have hp := mem_map_equiv_iff _ _ _ (upperShift_poles t f hf0) P
  have hm := mem_map_equiv_iff _ _ _ (upperShift_marks t f hf S) P
  have hn := mem_map_equiv_iff _ _ _ (upperShift_marks t g hg T) P
  unfold upperSpecial upperExclusive
  simp only [Finset.mem_union,Finset.mem_sdiff,hp,hm,hn]

/-- The special set in normalized coordinates really is contained
in infinity and zero, not just bounded in cardinality. -/
theorem upperShift_special_zero (t : ℂ) (f g : RatFunc ℂ)
    (hf : ∀ c : ℂ,f≠RatFunc.C c) (hg : ∀ c : ℂ,g≠RatFunc.C c)
    (S T : Finset ℂ) (h : upperSpecial f g S T⊆{none,some t}) :
    upperSpecial (upperShift t f) (upperShift t g) S T⊆{none,some 0} := by
  intro P hP
  have hp := (mem_map_equiv_iff _ _ _ (upperShift_special t f g hf hg S T) P).mp hP
  have hh := h hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh ⊢
  rcases hh with hnone|hsome
  · exact Or.inl ((upperShiftPoint t).injective (hnone.trans (upperShiftPoint_infty t).symm))
  · exact Or.inr ((upperShiftPoint t).injective (hsome.trans (upperShiftPoint_zero t).symm))

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.upperSpecial_change
#print axioms Conjectures.Erdos.P931.UpperEndpoint.upperShift_special_zero
