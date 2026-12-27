module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT18B0S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT18B0S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 12 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT18B0J23 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 0 23 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 0 12 11 secondOpenT18B0S0 secondOpenT18B0S12
theorem secondOpenT18B0 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 0 23 (by decide +kernel) secondOpenT18B0J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT18B0
theorem secondOpenT18B1S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 1 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT18B1 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 1 7 (by decide +kernel) secondOpenT18B1S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT18B1
theorem secondOpenT18B2S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 2 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT18B2 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 0 2 1 (by decide +kernel) secondOpenT18B2S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT18B2
theorem secondOpenT18B3S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT18B3S12 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT18B3J16 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 0 12 4 secondOpenT18B3S0 secondOpenT18B3S12
theorem secondOpenT18B3 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 0 16 (by decide +kernel) secondOpenT18B3J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT18B3
theorem secondOpenT18B4S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 1 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT18B4 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 1 1 4 (by decide +kernel) secondOpenT18B4S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT18B4
theorem secondOpenT18B5S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 0 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT18B5 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 0 11 (by decide +kernel) secondOpenT18B5S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT18B5
theorem secondOpenT18B6S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 1 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT18B6 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 2 1 2 (by decide +kernel) secondOpenT18B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT18B6
theorem secondOpenT18B7S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 0 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT18B7 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 0 7 (by decide +kernel) secondOpenT18B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT18B7
theorem secondOpenT18B8S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 1 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT18B8 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 3 1 1 (by decide +kernel) secondOpenT18B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT18B8
theorem secondOpenT18B9S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 4 0 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT18B9 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 4 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 4 0 4 (by decide +kernel) secondOpenT18B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT18B9
theorem secondOpenT18B10S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 5 0 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT18B10 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 5 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 5 0 2 (by decide +kernel) secondOpenT18B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT18B10
theorem secondOpenT18B11S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 6 0 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT18B11 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 6 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 3⟩ 6 0 1 (by decide +kernel) secondOpenT18B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT18B11

end Conjectures.Erdos.P931.JetThirdCore
