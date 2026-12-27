module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT10B7S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B7S12 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B7S24 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 24 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B7S36 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 36 5 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B7J24 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 12 12 fourthOpenT10B7S0 fourthOpenT10B7S12
theorem fourthOpenT10B7J36 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 36 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 24 12 fourthOpenT10B7J24 fourthOpenT10B7S24
theorem fourthOpenT10B7J41 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 41 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 0 36 5 fourthOpenT10B7J36 fourthOpenT10B7S36
theorem fourthOpenT10B7 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 1 41 (by decide +kernel) fourthOpenT10B7J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B7
theorem fourthOpenT10B8S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B8S12 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 12 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B8J23 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 0 23 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 0 12 11 fourthOpenT10B8S0 fourthOpenT10B8S12
theorem fourthOpenT10B8 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 2 23 (by decide +kernel) fourthOpenT10B8J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B8
theorem fourthOpenT10B9S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 3 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B9 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 3 11 (by decide +kernel) fourthOpenT10B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B9
theorem fourthOpenT10B10S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 4 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B10 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 4 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 4 4 (by decide +kernel) fourthOpenT10B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B10
theorem fourthOpenT10B11S0 : blockSlice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 5 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT10B11 : blockCheck fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 5 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 0, 1, 1⟩ 1 5 1 (by decide +kernel) fourthOpenT10B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT10B11

end Conjectures.Erdos.P931.JetThirdCore
