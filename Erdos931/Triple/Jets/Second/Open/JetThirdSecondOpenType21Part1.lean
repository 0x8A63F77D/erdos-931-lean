module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT21B4S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 4 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B4 : blockCheck secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 4 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 4 7 (by decide +kernel) secondOpenT21B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT21B4
theorem secondOpenT21B5S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 5 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B5 : blockCheck secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 5 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 5 4 (by decide +kernel) secondOpenT21B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT21B5
theorem secondOpenT21B6S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 6 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B6 : blockCheck secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 6 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 6 2 (by decide +kernel) secondOpenT21B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT21B6
theorem secondOpenT21B7S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 7 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B7 : blockCheck secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 7 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 0 7 1 (by decide +kernel) secondOpenT21B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT21B7
theorem secondOpenT21B8S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B8S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B8J16 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 0 12 4 secondOpenT21B8S0 secondOpenT21B8S12
theorem secondOpenT21B8 : blockCheck secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 0 16 (by decide +kernel) secondOpenT21B8J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT21B8
theorem secondOpenT21B9S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 1 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B9 : blockCheck secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 1 11 (by decide +kernel) secondOpenT21B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT21B9
theorem secondOpenT21B10S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 2 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B10 : blockCheck secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 2 7 (by decide +kernel) secondOpenT21B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT21B10
theorem secondOpenT21B11S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 3 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B11 : blockCheck secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 3 4 (by decide +kernel) secondOpenT21B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT21B11
theorem secondOpenT21B12S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 4 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B12 : blockCheck secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 4 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 4 2 (by decide +kernel) secondOpenT21B12S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT21B12
theorem secondOpenT21B13S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 5 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B13 : blockCheck secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 5 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 1 5 1 (by decide +kernel) secondOpenT21B13S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT21B13
theorem secondOpenT21B14S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 0 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B14 : blockCheck secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 0 7 (by decide +kernel) secondOpenT21B14S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT21B14
theorem secondOpenT21B15S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 1 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B15 : blockCheck secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 1 4 (by decide +kernel) secondOpenT21B15S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT21B15
theorem secondOpenT21B16S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 2 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B16 : blockCheck secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 2 2 (by decide +kernel) secondOpenT21B16S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT21B16
theorem secondOpenT21B17S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 3 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B17 : blockCheck secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 2 3 1 (by decide +kernel) secondOpenT21B17S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT21B17
theorem secondOpenT21B18S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 0 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B18 : blockCheck secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 0 2 (by decide +kernel) secondOpenT21B18S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT21B18
theorem secondOpenT21B19S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 1 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT21B19 : blockCheck secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 2, 1⟩ 3 1 1 (by decide +kernel) secondOpenT21B19S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT21B19

end Conjectures.Erdos.P931.JetThirdCore
