module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2Witness
public import Erdos931.FourThree.FourThreeBridgeCore
public import Mathlib.Data.List.GetD

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

def case2SupportWeight (a : Col 16) (m d : ℤ) : ℤ :=
  ((a.u:ℤ)+3*a.s+6*a.t)*m+((a.v:ℤ)-2*a.s-2*a.t)*d

/-- Actual low support for the singleton slope 6/5, including the
parities and the bounded Y degree used in the Bernstein basis. -/
def Case2ColumnOK (a : Col 16) : Prop :=
  a.v ≤ 13 ∧ a.v % 2 = 0 ∧ (a.u + a.s) % 2 = 1 ∧
  case2SupportWeight a 5 6 < case2SupportWeight case2Top 5 6

instance (a : Col 16) : Decidable (Case2ColumnOK a) := by
  unfold Case2ColumnOK
  infer_instance

theorem case2PortGroup0Support : case2PortGroup0.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup1Support : case2PortGroup1.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup2Support : case2PortGroup2.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup3Support : case2PortGroup3.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup4Support : case2PortGroup4.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup5Support : case2PortGroup5.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup6Support : case2PortGroup6.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup7Support : case2PortGroup7.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup8Support : case2PortGroup8.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup9Support : case2PortGroup9.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup10Support : case2PortGroup10.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup11Support : case2PortGroup11.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup12Support : case2PortGroup12.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup13Support : case2PortGroup13.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup14Support : case2PortGroup14.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup15Support : case2PortGroup15.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup16Support : case2PortGroup16.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup17Support : case2PortGroup17.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup18Support : case2PortGroup18.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup19Support : case2PortGroup19.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup20Support : case2PortGroup20.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup21Support : case2PortGroup21.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup22Support : case2PortGroup22.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup23Support : case2PortGroup23.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup24Support : case2PortGroup24.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup25Support : case2PortGroup25.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup26Support : case2PortGroup26.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup27Support : case2PortGroup27.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup28Support : case2PortGroup28.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup29Support : case2PortGroup29.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup30Support : case2PortGroup30.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup31Support : case2PortGroup31.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup32Support : case2PortGroup32.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup33Support : case2PortGroup33.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup34Support : case2PortGroup34.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup35Support : case2PortGroup35.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup36Support : case2PortGroup36.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup37Support : case2PortGroup37.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup38Support : case2PortGroup38.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup39Support : case2PortGroup39.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup40Support : case2PortGroup40.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup41Support : case2PortGroup41.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup42Support : case2PortGroup42.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup43Support : case2PortGroup43.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup44Support : case2PortGroup44.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup45Support : case2PortGroup45.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup46Support : case2PortGroup46.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup47Support : case2PortGroup47.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup48Support : case2PortGroup48.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup49Support : case2PortGroup49.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup50Support : case2PortGroup50.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup51Support : case2PortGroup51.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup52Support : case2PortGroup52.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup53Support : case2PortGroup53.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup54Support : case2PortGroup54.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup55Support : case2PortGroup55.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2PortGroup56Support : case2PortGroup56.entries.all (fun a => decide (Case2ColumnOK a.1)) = true := by decide +kernel

theorem case2GroupsPart0Support : (case2GroupsPart0.flatMap (fun g => g.entries)).all (fun a => decide (Case2ColumnOK a.1)) = true := by
  simp only [case2GroupsPart0, List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil, Bool.true_and, case2PortGroup0Support, case2PortGroup1Support, case2PortGroup2Support, case2PortGroup3Support, case2PortGroup4Support, case2PortGroup5Support, case2PortGroup6Support, case2PortGroup7Support, case2PortGroup8Support, case2PortGroup9Support, case2PortGroup10Support, case2PortGroup11Support, case2PortGroup12Support, case2PortGroup13Support, case2PortGroup14Support, case2PortGroup15Support]

theorem case2GroupsPart1Support : (case2GroupsPart1.flatMap (fun g => g.entries)).all (fun a => decide (Case2ColumnOK a.1)) = true := by
  simp only [case2GroupsPart1, List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil, Bool.true_and, case2PortGroup16Support, case2PortGroup17Support, case2PortGroup18Support, case2PortGroup19Support, case2PortGroup20Support, case2PortGroup21Support, case2PortGroup22Support, case2PortGroup23Support, case2PortGroup24Support, case2PortGroup25Support, case2PortGroup26Support, case2PortGroup27Support, case2PortGroup28Support, case2PortGroup29Support, case2PortGroup30Support, case2PortGroup31Support]

theorem case2GroupsPart2Support : (case2GroupsPart2.flatMap (fun g => g.entries)).all (fun a => decide (Case2ColumnOK a.1)) = true := by
  simp only [case2GroupsPart2, List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil, Bool.true_and, case2PortGroup32Support, case2PortGroup33Support, case2PortGroup34Support, case2PortGroup35Support, case2PortGroup36Support, case2PortGroup37Support, case2PortGroup38Support, case2PortGroup39Support, case2PortGroup40Support, case2PortGroup41Support, case2PortGroup42Support, case2PortGroup43Support, case2PortGroup44Support, case2PortGroup45Support, case2PortGroup46Support, case2PortGroup47Support]

theorem case2GroupsPart3Support : (case2GroupsPart3.flatMap (fun g => g.entries)).all (fun a => decide (Case2ColumnOK a.1)) = true := by
  simp only [case2GroupsPart3, List.flatMap_cons, List.flatMap_nil, List.all_append, List.all_nil, Bool.true_and, case2PortGroup48Support, case2PortGroup49Support, case2PortGroup50Support, case2PortGroup51Support, case2PortGroup52Support, case2PortGroup53Support, case2PortGroup54Support, case2PortGroup55Support, case2PortGroup56Support]

theorem case2ColumnSupport : case2LowList.all (fun a => decide (Case2ColumnOK a.1)) = true := by
  simp only [case2LowList, case2Groups, List.flatMap_append, List.all_append, Bool.true_and, case2GroupsPart0Support, case2GroupsPart1Support, case2GroupsPart2Support, case2GroupsPart3Support]

theorem case2ColumnOK (i : Fin case2LowList.length) : Case2ColumnOK (case2LowCol i) := by
  exact of_decide_eq_true (List.all_eq_true.mp case2ColumnSupport (case2LowList.get i)
    (List.mem_iff_get.mpr ⟨i, rfl⟩))

theorem case2TopParity : case2Top.v ≤ 13 ∧ case2Top.v % 2 = 0 ∧
    (case2Top.u+case2Top.s)%2 = 1 ∧ case2Top.t = 0 := by decide

#print axioms case2ColumnSupport
#print axioms case2ColumnOK
#print axioms case2TopParity

end Conjectures.Erdos.P931.FourThree
