module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3Witness
public import Erdos931.FourThree.FourThreeBridgeCore
public import Mathlib.Data.List.GetD

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

def case3SupportWeight (a : Col 20) (m d : ℤ) : ℤ :=
  ((a.u:ℤ)+3*a.s+6*a.t)*m+((a.v:ℤ)-2*a.s-2*a.t)*d

/-- Actual low support for the open interval (6/5,4/3), including the
parities and the bounded Y degree used in the Bernstein basis. -/
def Case3ColumnOK (a : Col 20) : Prop :=
  a.v ≤ 11 ∧ a.v % 2 = 0 ∧ (a.u + a.s) % 2 = 0 ∧
  case3SupportWeight a 5 6 ≤ case3SupportWeight case3Top 5 6 ∧
  case3SupportWeight a 3 4 ≤ case3SupportWeight case3Top 3 4 ∧
  (case3SupportWeight a 5 6 < case3SupportWeight case3Top 5 6 ∨ case3SupportWeight a 3 4 < case3SupportWeight case3Top 3 4)

instance (a : Col 20) : Decidable (Case3ColumnOK a) := by
  unfold Case3ColumnOK
  infer_instance

theorem case3PortGroup0Support : case3PortGroup0.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup1Support : case3PortGroup1.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup2Support : case3PortGroup2.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup3Support : case3PortGroup3.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup4Support : case3PortGroup4.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup5Support : case3PortGroup5.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup6Support : case3PortGroup6.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup7Support : case3PortGroup7.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup8Support : case3PortGroup8.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup9Support : case3PortGroup9.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup10Support : case3PortGroup10.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup11Support : case3PortGroup11.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup12Support : case3PortGroup12.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup13Support : case3PortGroup13.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup14Support : case3PortGroup14.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup15Support : case3PortGroup15.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup16Support : case3PortGroup16.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup17Support : case3PortGroup17.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup18Support : case3PortGroup18.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup19Support : case3PortGroup19.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup20Support : case3PortGroup20.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup21Support : case3PortGroup21.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup22Support : case3PortGroup22.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup23Support : case3PortGroup23.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup24Support : case3PortGroup24.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup25Support : case3PortGroup25.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup26Support : case3PortGroup26.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup27Support : case3PortGroup27.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup28Support : case3PortGroup28.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup29Support : case3PortGroup29.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup30Support : case3PortGroup30.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup31Support : case3PortGroup31.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup32Support : case3PortGroup32.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup33Support : case3PortGroup33.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup34Support : case3PortGroup34.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup35Support : case3PortGroup35.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup36Support : case3PortGroup36.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup37Support : case3PortGroup37.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup38Support : case3PortGroup38.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup39Support : case3PortGroup39.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup40Support : case3PortGroup40.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup41Support : case3PortGroup41.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup42Support : case3PortGroup42.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup43Support : case3PortGroup43.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup44Support : case3PortGroup44.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup45Support : case3PortGroup45.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup46Support : case3PortGroup46.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup47Support : case3PortGroup47.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup48Support : case3PortGroup48.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup49Support : case3PortGroup49.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup50Support : case3PortGroup50.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup51Support : case3PortGroup51.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup52Support : case3PortGroup52.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup53Support : case3PortGroup53.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup54Support : case3PortGroup54.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup55Support : case3PortGroup55.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup56Support : case3PortGroup56.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup57Support : case3PortGroup57.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup58Support : case3PortGroup58.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup59Support : case3PortGroup59.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup60Support : case3PortGroup60.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup61Support : case3PortGroup61.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup62Support : case3PortGroup62.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup63Support : case3PortGroup63.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup64Support : case3PortGroup64.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup65Support : case3PortGroup65.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup66Support : case3PortGroup66.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup67Support : case3PortGroup67.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup68Support : case3PortGroup68.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup69Support : case3PortGroup69.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup70Support : case3PortGroup70.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup71Support : case3PortGroup71.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup72Support : case3PortGroup72.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup73Support : case3PortGroup73.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup74Support : case3PortGroup74.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup75Support : case3PortGroup75.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup76Support : case3PortGroup76.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup77Support : case3PortGroup77.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup78Support : case3PortGroup78.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup79Support : case3PortGroup79.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup80Support : case3PortGroup80.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup81Support : case3PortGroup81.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup82Support : case3PortGroup82.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3PortGroup83Support : case3PortGroup83.entries.all (fun a => decide (Case3ColumnOK a.1)) = true := by decide +kernel

theorem case3GroupsPart0Support : (case3GroupsPart0.flatMap (fun g => g.entries)).all (fun a => decide (Case3ColumnOK a.1)) = true := by
  simp only [case3GroupsPart0, List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil, Bool.true_and, case3PortGroup0Support, case3PortGroup1Support, case3PortGroup2Support, case3PortGroup3Support, case3PortGroup4Support, case3PortGroup5Support, case3PortGroup6Support, case3PortGroup7Support]

theorem case3GroupsPart1Support : (case3GroupsPart1.flatMap (fun g => g.entries)).all (fun a => decide (Case3ColumnOK a.1)) = true := by
  simp only [case3GroupsPart1, List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil, Bool.true_and, case3PortGroup8Support, case3PortGroup9Support, case3PortGroup10Support, case3PortGroup11Support, case3PortGroup12Support, case3PortGroup13Support, case3PortGroup14Support, case3PortGroup15Support]

theorem case3GroupsPart2Support : (case3GroupsPart2.flatMap (fun g => g.entries)).all (fun a => decide (Case3ColumnOK a.1)) = true := by
  simp only [case3GroupsPart2, List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil, Bool.true_and, case3PortGroup16Support, case3PortGroup17Support, case3PortGroup18Support, case3PortGroup19Support, case3PortGroup20Support, case3PortGroup21Support, case3PortGroup22Support, case3PortGroup23Support]

theorem case3GroupsPart3Support : (case3GroupsPart3.flatMap (fun g => g.entries)).all (fun a => decide (Case3ColumnOK a.1)) = true := by
  simp only [case3GroupsPart3, List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil, Bool.true_and, case3PortGroup24Support, case3PortGroup25Support, case3PortGroup26Support, case3PortGroup27Support, case3PortGroup28Support, case3PortGroup29Support, case3PortGroup30Support, case3PortGroup31Support]

theorem case3GroupsPart4Support : (case3GroupsPart4.flatMap (fun g => g.entries)).all (fun a => decide (Case3ColumnOK a.1)) = true := by
  simp only [case3GroupsPart4, List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil, Bool.true_and, case3PortGroup32Support, case3PortGroup33Support, case3PortGroup34Support, case3PortGroup35Support, case3PortGroup36Support, case3PortGroup37Support, case3PortGroup38Support, case3PortGroup39Support]

theorem case3GroupsPart5Support : (case3GroupsPart5.flatMap (fun g => g.entries)).all (fun a => decide (Case3ColumnOK a.1)) = true := by
  simp only [case3GroupsPart5, List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil, Bool.true_and, case3PortGroup40Support, case3PortGroup41Support, case3PortGroup42Support, case3PortGroup43Support, case3PortGroup44Support, case3PortGroup45Support, case3PortGroup46Support, case3PortGroup47Support]

theorem case3GroupsPart6Support : (case3GroupsPart6.flatMap (fun g => g.entries)).all (fun a => decide (Case3ColumnOK a.1)) = true := by
  simp only [case3GroupsPart6, List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil, Bool.true_and, case3PortGroup48Support, case3PortGroup49Support, case3PortGroup50Support, case3PortGroup51Support, case3PortGroup52Support, case3PortGroup53Support, case3PortGroup54Support, case3PortGroup55Support]

theorem case3GroupsPart7Support : (case3GroupsPart7.flatMap (fun g => g.entries)).all (fun a => decide (Case3ColumnOK a.1)) = true := by
  simp only [case3GroupsPart7, List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil, Bool.true_and, case3PortGroup56Support, case3PortGroup57Support, case3PortGroup58Support, case3PortGroup59Support, case3PortGroup60Support, case3PortGroup61Support, case3PortGroup62Support, case3PortGroup63Support]

theorem case3GroupsPart8Support : (case3GroupsPart8.flatMap (fun g => g.entries)).all (fun a => decide (Case3ColumnOK a.1)) = true := by
  simp only [case3GroupsPart8, List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil, Bool.true_and, case3PortGroup64Support, case3PortGroup65Support, case3PortGroup66Support, case3PortGroup67Support, case3PortGroup68Support, case3PortGroup69Support, case3PortGroup70Support, case3PortGroup71Support]

theorem case3GroupsPart9Support : (case3GroupsPart9.flatMap (fun g => g.entries)).all (fun a => decide (Case3ColumnOK a.1)) = true := by
  simp only [case3GroupsPart9, List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil, Bool.true_and, case3PortGroup72Support, case3PortGroup73Support, case3PortGroup74Support, case3PortGroup75Support, case3PortGroup76Support, case3PortGroup77Support, case3PortGroup78Support, case3PortGroup79Support]

theorem case3GroupsPart10Support : (case3GroupsPart10.flatMap (fun g => g.entries)).all (fun a => decide (Case3ColumnOK a.1)) = true := by
  simp only [case3GroupsPart10, List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil, Bool.true_and, case3PortGroup80Support, case3PortGroup81Support, case3PortGroup82Support, case3PortGroup83Support]

theorem case3ColumnSupport : case3LowList.all (fun a => decide (Case3ColumnOK a.1)) = true := by
  simp only [case3LowList, case3Groups, List.flatMap_append, List.all_append, Bool.true_and, case3GroupsPart0Support, case3GroupsPart1Support, case3GroupsPart2Support, case3GroupsPart3Support, case3GroupsPart4Support, case3GroupsPart5Support, case3GroupsPart6Support, case3GroupsPart7Support, case3GroupsPart8Support, case3GroupsPart9Support, case3GroupsPart10Support]

theorem case3ColumnOK (i : Fin case3LowList.length) : Case3ColumnOK (case3LowCol i) := by
  exact of_decide_eq_true (List.all_eq_true.mp case3ColumnSupport (case3LowList.get i)
    (List.mem_iff_get.mpr ⟨i, rfl⟩))

theorem case3TopParity : case3Top.v ≤ 11 ∧ case3Top.v % 2 = 0 ∧
    (case3Top.u+case3Top.s)%2 = 0 ∧ case3Top.t = 0 := by decide

#print axioms case3ColumnSupport
#print axioms case3ColumnOK
#print axioms case3TopParity

end Conjectures.Erdos.P931.FourThree
