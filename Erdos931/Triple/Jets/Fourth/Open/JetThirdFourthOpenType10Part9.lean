module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT10B27S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 1 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B27 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 1 11 (by decide +kernel) fourthOpenT10B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B27
theorem fourthOpenT10B28S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 2 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B28 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 2 4 (by decide +kernel) fourthOpenT10B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B28
theorem fourthOpenT10B29S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 3 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B29 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 3 1 (by decide +kernel) fourthOpenT10B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B29
theorem fourthOpenT10B30S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B30S12 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 12 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B30J16 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 0 16 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 0 12 4 fourthOpenT10B30S0 fourthOpenT10B30S12
theorem fourthOpenT10B30 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 16 (by decide +kernel) fourthOpenT10B30J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B30
theorem fourthOpenT10B31S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 1 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B31 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 1 7 (by decide +kernel) fourthOpenT10B31S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B31
theorem fourthOpenT10B32S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 2 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B32 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 2 2 (by decide +kernel) fourthOpenT10B32S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B32
theorem fourthOpenT10B33S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 0 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B33 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 0 11 (by decide +kernel) fourthOpenT10B33S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B33
theorem fourthOpenT10B34S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 1 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B34 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 1 4 (by decide +kernel) fourthOpenT10B34S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B34
theorem fourthOpenT10B35S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 2 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B35 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 2 1 (by decide +kernel) fourthOpenT10B35S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B35
theorem fourthOpenT10B36S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 0 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B36 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 0 7 (by decide +kernel) fourthOpenT10B36S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B36
theorem fourthOpenT10B37S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 1 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B37 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 1 2 (by decide +kernel) fourthOpenT10B37S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B37
theorem fourthOpenT10B38S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 0 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B38 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 0 4 (by decide +kernel) fourthOpenT10B38S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B38
theorem fourthOpenT10B39S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 1 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B39 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 1 1 (by decide +kernel) fourthOpenT10B39S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B39
theorem fourthOpenT10B40S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 10 0 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B40 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 10 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 10 0 2 (by decide +kernel) fourthOpenT10B40S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B40
theorem fourthOpenT10B41S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 11 0 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B41 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 11 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 11 0 1 (by decide +kernel) fourthOpenT10B41S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B41

end Conjectures.Erdos.P931.JetThirdCore
