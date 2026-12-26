module
public import Erdos931.Integer.P931DirectIntegerDispatch
public import Erdos931.Triple.IntegerCenteredTriples

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerCenteredDispatch
open GeneralFirstOrder
noncomputable section

/-- Exact frozen `no_centered` signature specialized to the project's
actual normalized complex maps. -/
def CenteredCase (k l d : ℕ) : Prop :=
  ∀ (F G : InfinityPoleMap ℂ), F.poles=∅ → G.poles=∅ →
    (exceptional (centeredLabels k) (centeredLabels l) F G).card≤1 →
    G.M=d*F.M → False

/-- Explicit proof input for the 100 imported keys, rather than asserting
their cross-toolchain replay. -/
def KnownHundred : Prop :=
  ∀ k l d : ℕ,(k,l,d)∈verifiedTriples → CenteredCase k l d

structure PendingTen : Prop where
  k5l3d2 : CenteredCase 5 3 2
  k6l3d2 : CenteredCase 6 3 2
  k8l3d3 : CenteredCase 8 3 3
  k16l3d6 : CenteredCase 16 3 6
  k19l4d6 : CenteredCase 19 4 6
  k21l3d8 : CenteredCase 21 3 8
  k22l3d9 : CenteredCase 22 3 9
  k22l4d7 : CenteredCase 22 4 7
  k23l3d9 : CenteredCase 23 3 9
  k24l3d10 : CenteredCase 24 3 10

theorem dispatch_pending_10 (h : PendingTen) (k l d : ℕ)
    (hm : (k,l,d)∈pendingTriples) : CenteredCase k l d := by
  simp only [pendingTriples,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with he | he | he | he | he | he | he | he | he | he
  · rcases he with ⟨rfl,rfl,rfl⟩
    exact h.k5l3d2
  · rcases he with ⟨rfl,rfl,rfl⟩
    exact h.k6l3d2
  · rcases he with ⟨rfl,rfl,rfl⟩
    exact h.k8l3d3
  · rcases he with ⟨rfl,rfl,rfl⟩
    exact h.k16l3d6
  · rcases he with ⟨rfl,rfl,rfl⟩
    exact h.k19l4d6
  · rcases he with ⟨rfl,rfl,rfl⟩
    exact h.k21l3d8
  · rcases he with ⟨rfl,rfl,rfl⟩
    exact h.k22l3d9
  · rcases he with ⟨rfl,rfl,rfl⟩
    exact h.k22l4d7
  · rcases he with ⟨rfl,rfl,rfl⟩
    exact h.k23l3d9
  · rcases he with ⟨rfl,rfl,rfl⟩
    exact h.k24l3d10

theorem dispatch_all_110 (hK : KnownHundred) (hP : PendingTen)
    (k l d : ℕ) (ht : IntegerTriple k l d) : CenteredCase k l d := by
  rcases (integerTriple_partition k l d).mp ht with h | h
  · exact hK k l d h
  · exact dispatch_pending_10 hP k l d h

/-- Actual interface to the end-to-end direct integer dispatch, including
the proof that d≤11 follows from the numerical length window. -/
theorem directIntegerTheoremFamily (hK : KnownHundred) (hP : PendingTen) :
    P931.UpstreamCurve.OrdinaryIntegerTheoremFamily := by
  intro k l d hl hlk hk hd hlo hhi
  have hmul : 2*d ≤ (l-1)*d := Nat.mul_le_mul_right d (by omega)
  have hd11 : d≤11 := by omega
  have hkld : k≤l*d := by omega
  exact dispatch_all_110 hK hP k l d ⟨hl.trans hlk,hk,hl,hlk,hd,hd11,hhi,hkld⟩

end
end Conjectures.Erdos.P931.IntegerCenteredDispatch

#print axioms Conjectures.Erdos.P931.IntegerCenteredDispatch.dispatch_pending_10
#print axioms Conjectures.Erdos.P931.IntegerCenteredDispatch.dispatch_all_110
#print axioms Conjectures.Erdos.P931.IntegerCenteredDispatch.directIntegerTheoremFamily
