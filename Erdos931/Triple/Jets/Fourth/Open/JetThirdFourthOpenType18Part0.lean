module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT18B0S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT18B0S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 12 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT18B0J23 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 0 23 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 0 12 11 fourthOpenT18B0S0 fourthOpenT18B0S12
theorem fourthOpenT18B0 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 23 (by decide +kernel) fourthOpenT18B0J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT18B0
theorem fourthOpenT18B1S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 1 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT18B1 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 1 7 (by decide +kernel) fourthOpenT18B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT18B1
theorem fourthOpenT18B2S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 2 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT18B2 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 2 1 (by decide +kernel) fourthOpenT18B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT18B2
theorem fourthOpenT18B3S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 0 12 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT18B3S12 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 12 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT18B3J16 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 0 16 = true :=
  blockSlice_join fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 0 12 4 fourthOpenT18B3S0 fourthOpenT18B3S12
theorem fourthOpenT18B3 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 16 (by decide +kernel) fourthOpenT18B3J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT18B3
theorem fourthOpenT18B4S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 1 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT18B4 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 1 4 (by decide +kernel) fourthOpenT18B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT18B4
theorem fourthOpenT18B5S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 0 0 11 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT18B5 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 0 11 (by decide +kernel) fourthOpenT18B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT18B5
theorem fourthOpenT18B6S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 1 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT18B6 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 1 2 (by decide +kernel) fourthOpenT18B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT18B6
theorem fourthOpenT18B7S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 0 0 7 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT18B7 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 0 7 (by decide +kernel) fourthOpenT18B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT18B7
theorem fourthOpenT18B8S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 1 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT18B8 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 1 1 (by decide +kernel) fourthOpenT18B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT18B8
theorem fourthOpenT18B9S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 4 0 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT18B9 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 4 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 4 0 4 (by decide +kernel) fourthOpenT18B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT18B9
theorem fourthOpenT18B10S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 5 0 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT18B10 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 5 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 5 0 2 (by decide +kernel) fourthOpenT18B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT18B10
theorem fourthOpenT18B11S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 6 0 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT18B11 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 6 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 3⟩ 6 0 1 (by decide +kernel) fourthOpenT18B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT18B11

end Conjectures.Erdos.P931.JetThirdCore
