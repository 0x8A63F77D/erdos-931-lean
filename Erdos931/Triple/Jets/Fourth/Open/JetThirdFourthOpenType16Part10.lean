module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT16B34S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 4 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B34 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 4 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 4 7 (by decide +kernel) fourthOpenT16B34S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B34
theorem fourthOpenT16B35S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 5 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B35 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 5 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 5 4 (by decide +kernel) fourthOpenT16B35S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B35
theorem fourthOpenT16B36S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 6 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B36 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 6 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 6 2 (by decide +kernel) fourthOpenT16B36S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B36
theorem fourthOpenT16B37S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 7 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B37 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 7 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 7 1 (by decide +kernel) fourthOpenT16B37S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B37
theorem fourthOpenT16B38S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B38S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 12 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B38J23 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 0 23 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 0 12 11 fourthOpenT16B38S0 fourthOpenT16B38S12
theorem fourthOpenT16B38 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 23 (by decide +kernel) fourthOpenT16B38J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B38
theorem fourthOpenT16B39S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B39S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 12 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B39J16 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 0 16 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 0 12 4 fourthOpenT16B39S0 fourthOpenT16B39S12
theorem fourthOpenT16B39 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 16 (by decide +kernel) fourthOpenT16B39J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B39
theorem fourthOpenT16B40S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 2 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B40 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 2 11 (by decide +kernel) fourthOpenT16B40S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B40
theorem fourthOpenT16B41S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 3 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B41 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 3 7 (by decide +kernel) fourthOpenT16B41S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B41
theorem fourthOpenT16B42S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 4 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B42 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 4 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 4 4 (by decide +kernel) fourthOpenT16B42S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B42
theorem fourthOpenT16B43S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 5 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B43 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 5 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 5 2 (by decide +kernel) fourthOpenT16B43S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B43
theorem fourthOpenT16B44S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 6 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B44 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 6 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 6 1 (by decide +kernel) fourthOpenT16B44S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B44

end Conjectures.Erdos.P931.JetThirdCore
