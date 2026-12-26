module
public import Conjectures.Erdos.P931.IntegerCenteredDispatch
public import Conjectures.Erdos.P931.IntegerBernsteinK5L3D2
public import Conjectures.Erdos.P931.IntegerMultiK6L3D2
public import Conjectures.Erdos.P931.IntegerMultiK8L3D3
public import Conjectures.Erdos.P931.IntegerMultiK16L3D6
public import Conjectures.Erdos.P931.IntegerMultiK19L4D6
public import Conjectures.Erdos.P931.IntegerMultiK21L3D8
public import Conjectures.Erdos.P931.IntegerMultiK22L3D9
public import Conjectures.Erdos.P931.IntegerMultiK22L4D7
public import Conjectures.Erdos.P931.IntegerMultiK23L3D9
public import Conjectures.Erdos.P931.IntegerMultiK24L3D10

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerCenteredDispatch

theorem pendingTenCovered : PendingTen where
  k5l3d2 := by
    intro F G hF hG hj hD
    exact IntegerBernsteinK5L3D2.no_centered F G hF hG hj hD
  k6l3d2 := by
    intro F G hF hG hj hD
    exact IntegerMultiK6L3D2.no_centered F G hF hG hj hD
  k8l3d3 := by
    intro F G hF hG hj hD
    exact IntegerMultiK8L3D3.no_centered F G hF hG hj hD
  k16l3d6 := by
    intro F G hF hG hj hD
    exact IntegerMultiK16L3D6.no_centered F G hF hG hj hD
  k19l4d6 := by
    intro F G hF hG hj hD
    exact IntegerMultiK19L4D6.no_centered F G hF hG hj hD
  k21l3d8 := by
    intro F G hF hG hj hD
    exact IntegerMultiK21L3D8.no_centered F G hF hG hj hD
  k22l3d9 := by
    intro F G hF hG hj hD
    exact IntegerMultiK22L3D9.no_centered F G hF hG hj hD
  k22l4d7 := by
    intro F G hF hG hj hD
    exact IntegerMultiK22L4D7.no_centered F G hF hG hj hD
  k23l3d9 := by
    intro F G hF hG hj hD
    exact IntegerMultiK23L3D9.no_centered F G hF hG hj hD
  k24l3d10 := by
    intro F G hF hG hj hD
    exact IntegerMultiK24L3D10.no_centered F G hF hG hj hD

end Conjectures.Erdos.P931.IntegerCenteredDispatch
#print axioms Conjectures.Erdos.P931.IntegerCenteredDispatch.pendingTenCovered
