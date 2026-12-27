module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT4B26S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 4 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B26 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 4 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 4 7 (by decide +kernel) fourthOpenT4B26S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B26
theorem fourthOpenT4B27S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 5 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B27 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 5 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 5 4 (by decide +kernel) fourthOpenT4B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B27
theorem fourthOpenT4B28S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 6 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B28 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 6 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 6 2 (by decide +kernel) fourthOpenT4B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B28
theorem fourthOpenT4B29S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 7 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B29 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 7 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 7 1 (by decide +kernel) fourthOpenT4B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B29
theorem fourthOpenT4B30S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B30S12 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 12 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B30J16 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 0 16 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 0 12 4 fourthOpenT4B30S0 fourthOpenT4B30S12
theorem fourthOpenT4B30 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 16 (by decide +kernel) fourthOpenT4B30J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B30
theorem fourthOpenT4B31S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 1 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B31 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 1 11 (by decide +kernel) fourthOpenT4B31S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B31
theorem fourthOpenT4B32S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 2 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B32 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 2 7 (by decide +kernel) fourthOpenT4B32S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B32
theorem fourthOpenT4B33S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 3 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B33 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 3 4 (by decide +kernel) fourthOpenT4B33S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B33
theorem fourthOpenT4B34S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 4 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B34 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 4 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 4 2 (by decide +kernel) fourthOpenT4B34S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B34
theorem fourthOpenT4B35S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 5 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B35 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 5 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 5 1 (by decide +kernel) fourthOpenT4B35S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B35
theorem fourthOpenT4B36S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 0 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B36 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 0 7 (by decide +kernel) fourthOpenT4B36S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B36
theorem fourthOpenT4B37S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 1 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B37 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 1 4 (by decide +kernel) fourthOpenT4B37S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B37
theorem fourthOpenT4B38S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 2 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B38 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 2 2 (by decide +kernel) fourthOpenT4B38S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B38
theorem fourthOpenT4B39S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 3 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B39 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 3 1 (by decide +kernel) fourthOpenT4B39S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B39
theorem fourthOpenT4B40S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 0 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B40 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 0 2 (by decide +kernel) fourthOpenT4B40S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B40
theorem fourthOpenT4B41S0 : blockSlice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 1 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT4B41 : blockCheck fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 1 1 (by decide +kernel) fourthOpenT4B41S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT4B41

end Conjectures.Erdos.P931.JetThirdCore
