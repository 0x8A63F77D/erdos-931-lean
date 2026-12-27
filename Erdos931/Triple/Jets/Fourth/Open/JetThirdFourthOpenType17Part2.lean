module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT17B5S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B5S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 12 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B5S24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 24 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B5S36 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 36 5 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B5J24 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 24 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 12 12 fourthOpenT17B5S0 fourthOpenT17B5S12
theorem fourthOpenT17B5J36 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 36 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 24 12 fourthOpenT17B5J24 fourthOpenT17B5S24
theorem fourthOpenT17B5J41 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 41 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 0 36 5 fourthOpenT17B5J36 fourthOpenT17B5S36
theorem fourthOpenT17B5 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 0 41 (by decide +kernel) fourthOpenT17B5J41
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B5
theorem fourthOpenT17B6S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B6S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 12 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B6J23 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 0 23 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 0 12 11 fourthOpenT17B6S0 fourthOpenT17B6S12
theorem fourthOpenT17B6 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 1 23 (by decide +kernel) fourthOpenT17B6J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B6
theorem fourthOpenT17B7S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 2 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B7 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 2 11 (by decide +kernel) fourthOpenT17B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B7
theorem fourthOpenT17B8S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 3 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B8 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 3 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 3 4 (by decide +kernel) fourthOpenT17B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B8
theorem fourthOpenT17B9S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 4 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT17B9 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 4 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 2⟩ 1 4 1 (by decide +kernel) fourthOpenT17B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT17B9

end Conjectures.Erdos.P931.JetThirdCore
