module
public import Erdos931.Geometry.Disks.StrictDiskProjectiveDirectionCore
public import Erdos931.Geometry.Disks.StrictDiskInseparable
public import Erdos931.FourThree.FourThreeFibers
public import Erdos931.Geometry.Projective.ProjectiveTransportSets

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial ProjectiveTransport FourThree
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K]

/-- A chart potentially followed by an inseparable contraction. The
resulting actual eligible sets are in the original projective line;
there is no loss of an exterior direction or double charge of a pole. -/
theorem strictDisk_projective_direction_lift (g : RatFunc K) (hg : ∀ c:K,g≠RatFunc.C c)
    (base : Point K) (hb : base∈pPoles g) (H : InfinityPoleMap K) (hw : H.W≠0)
    (e : K≃K) (m : ℕ) (hm : 0<m)
    (hmap : ∀ c a,rootMultiplicity a ((strictDiskInfinityChart g
          (by simpa only [map_zero] using hg 0) base hb).fiberPoly c)=
          m*rootMultiplicity (e a) (H.fiberPoly c))
    (S : Finset K) (E : Finset (Point K)) (b : ℕ) (hbE : E.card≤b)
    (hE : pPoles g⊆E) (hs : 2≤S.card) :
    ∃ A B : Finset (Point K), B⊆A ∧
      (∀ P∈A,P∉E ∧ ∃ c∈S,0<pOrder P (g-RatFunc.C c)) ∧
      (∀ P∈B,∃ c∈S,pOrder P (g-RatFunc.C c)=(m:ℤ)) ∧
      (S.card-1)*H.M+2≤A.card+b ∧ (S.card-2)*H.M+4≤B.card+2*b := by
  have hg0 : g≠0 := by simpa only [map_zero] using hg 0
  let F:=strictDiskInfinityChart g hg0 base hb
  let j : K ↪ Point K := ⟨fun a=>pointChange base (some (e.symm a)),by
    intro a a' he
    exact e.symm.injective (Option.some.inj ((pointChange base).injective he))⟩
  have hj (a:K) : j a≠base := by
    intro h
    have h' : pointChange base (some (e.symm a))=pointChange base none := by
      rwa [pointChange_infinity]
    cases (pointChange base).injective h'
  have hp (a:K) (ha:a∈H.poles) : j a∈E := by
    apply hE
    rw [←strictDiskChart_poles g hg0 base hb]
    refine Finset.mem_map.mpr ⟨some (e.symm a),?_,rfl⟩
    simp only [Finset.mem_insert,Option.some_ne_none,false_or,some_mem_lift]
    change e.symm a∈F.poles
    by_contra hz
    let c := (localRatAlg (e.symm a) F.map).coeff 0
    have hFmark : e.symm a∈F.marks {c}:=(markValue F {c} _ hz).mpr (by simp [c])
    have hroot : 0<rootMultiplicity (e.symm a) (F.fiberPoly c) := by
      obtain ⟨i,hi,h⟩:=Finset.mem_biUnion.mp hFmark
      rw [Finset.mem_singleton.mp hi] at h
      exact (rootMultiplicity_pos (F.fiberPoly_ne_zero c)).mpr
        ((mem_roots (F.fiberPoly_ne_zero c)).mp (Multiset.mem_toFinset.mp h))
    change 0<rootMultiplicity (e.symm a) ((strictDiskInfinityChart g hg0 base hb).fiberPoly c) at hroot
    rw [hmap,Equiv.apply_symm_apply] at hroot
    have hpos : 0<rootMultiplicity a (H.fiberPoly c) := Nat.pos_of_mul_pos_left hroot
    have hHm : a∈H.marks {c} := Finset.mem_biUnion.mpr ⟨c,by simp,
      Multiset.mem_toFinset.mpr ((mem_roots (H.fiberPoly_ne_zero c)).mpr
        ((rootMultiplicity_pos (H.fiberPoly_ne_zero c)).mp hpos))⟩
    exact (Finset.disjoint_left.mp (H.marks_disjoint_poles {c})) hHm ha
  obtain ⟨A,B,hBA,hA,hB,hAc,hBc⟩:=strictDisk_direction_transfer H hw S E b hbE j base (hE hb) hj hp hs
  refine ⟨A.map j,B.map j,?_,?_,?_,by simpa only [Finset.card_map] using hAc,
    by simpa only [Finset.card_map] using hBc⟩
  · intro P hP
    obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hP
    exact Finset.mem_map.mpr ⟨a,hBA ha,rfl⟩
  · intro P hP
    obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hP
    obtain ⟨hn,hmA⟩:=hA a ha
    refine ⟨hn,?_⟩
    obtain ⟨c,hc,hac⟩:=Finset.mem_biUnion.mp hmA
    have hpos := (rootMultiplicity_pos (H.fiberPoly_ne_zero c)).mpr
      ((mem_roots (H.fiberPoly_ne_zero c)).mp (Multiset.mem_toFinset.mp hac))
    have he := strictDiskChart_fiberPart g hg base hb (e.symm a) c
    dsimp only at he
    rw [hmap,Equiv.apply_symm_apply] at he
    refine ⟨c,hc,?_⟩
    change 0<pOrder (pointChange base (some (e.symm a))) (g-RatFunc.C c)
    have hmul := Nat.mul_pos hm hpos
    omega
  · intro P hP
    obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hP
    obtain ⟨c,hc,heq⟩:=hB a ha
    have he := strictDiskChart_fiberPart g hg base hb (e.symm a) c
    dsimp only at he
    rw [hmap,Equiv.apply_symm_apply,heq,mul_one] at he
    refine ⟨c,hc,?_⟩
    change pOrder (pointChange base (some (e.symm a))) (g-RatFunc.C c)=(m:ℤ)
    omega

/-- Actual separable projective directions: all fibers have positive
order, and the simple subset has order one. -/
theorem strictDisk_projective_directions_separable (p : ℕ) [Fact p.Prime] [CharP K p]
    (g : RatFunc K) (hg : ∀ c:K,g≠RatFunc.C c) (hw : wronskian g.num g.denom≠0)
    (n : ℕ) (hn : (n:ℤ)=pDegree g) (S : Finset K) (E : Finset (Point K))
    (b : ℕ) (hb : E.card≤b) (hE : pPoles g⊆E) (hs : 2≤S.card) :
    ∃ A B : Finset (Point K),B⊆A ∧
      (∀ P∈A,P∉E ∧ ∃ c∈S,0<pOrder P (g-RatFunc.C c)) ∧
      (∀ P∈B,∃ c∈S,pOrder P (g-RatFunc.C c)=1) ∧
      (S.card-1)*n+2≤A.card+b ∧ (S.card-2)*n+4≤B.card+2*b := by
  have hg0 : g≠0 := by simpa only [map_zero] using hg 0
  obtain ⟨base,hbase⟩:=pPoles_nonempty g hg
  let F:=strictDiskInfinityChart g hg0 base hbase
  have hW := (strictDiskChart_separable p g hg0 base hbase).mpr hw
  have hd:=strictDiskChart_degree g hg0 base hbase
  change (F.M:ℤ)=pDegree g at hd
  have hd' : F.M=n:= by omega
  have h := strictDisk_projective_direction_lift g hg base hbase F hW (Equiv.refl K) 1 (by decide)
    (by simp [F]) S E b hb hE hs
  simpa only [hd',Nat.cast_one] using h

/-- Below p², one inseparable contraction is sufficient. The contracted
simple directions have order exactly p in the original reduced map. -/
theorem strictDisk_projective_directions_inseparable (p : ℕ) [Fact p.Prime] [CharP K p]
    (g : RatFunc K) (hg : ∀ c:K,g≠RatFunc.C c) (hw : wronskian g.num g.denom=0)
    (n : ℕ) (hn : (n:ℤ)=pDegree g) (hsmall : n<p*p) (S : Finset K) (E : Finset (Point K))
    (b : ℕ) (hb : E.card≤b) (hE : pPoles g⊆E) (hs : 2≤S.card) :
    ∃ A B : Finset (Point K),B⊆A ∧
      (∀ P∈A,P∉E ∧ ∃ c∈S,0<pOrder P (g-RatFunc.C c)) ∧
      (∀ P∈B,∃ c∈S,pOrder P (g-RatFunc.C c)=(p:ℤ)) ∧
      (S.card-1)*(n/p)+2≤A.card+b ∧ (S.card-2)*(n/p)+4≤B.card+2*b := by
  have hg0 : g≠0 := by simpa only [map_zero] using hg 0
  obtain ⟨base,hbase⟩:=pPoles_nonempty g hg
  let F:=strictDiskInfinityChart g hg0 base hbase
  have hW : F.W=0 := (strictDisk_wronskian_change p base g hg0).mpr hw
  have hd:=strictDiskChart_degree g hg0 base hbase
  change (F.M:ℤ)=pDegree g at hd
  have hd' : F.M=n:= by omega
  obtain ⟨H,hH,hM,_,hmap⟩:=F.strictDisk_contract_separable p hW (hd' ▸ hsmall)
  have hp : 0<p := (Fact.out : p.Prime).pos
  let e : K≃K := (frobeniusEquiv K p).toEquiv
  have h := strictDisk_projective_direction_lift g hg base hbase H hH e p hp
    (fun c a=>hmap c a) S E b hb hE hs
  have heq : n/p=H.M := by rw [←hd',hM,Nat.mul_div_cancel_left _ hp]
  simpa only [heq] using h

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_projective_direction_lift
#print axioms Conjectures.Erdos.P931.strictDisk_projective_directions_separable
#print axioms Conjectures.Erdos.P931.strictDisk_projective_directions_inseparable
