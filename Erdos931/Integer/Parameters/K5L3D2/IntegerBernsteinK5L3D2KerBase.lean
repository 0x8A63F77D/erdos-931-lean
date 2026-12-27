module
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2Base

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerBernsteinK5L3D2
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks IntegerBernsteinChecks
open scoped BigOperators
noncomputable section

local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def colsTree : BTree (Col 13) :=
  BTree.node
  (BTree.node
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨0,0,0,by decide⟩) (BTree.leaf ⟨2,0,0,by decide⟩)) (BTree.node (BTree.leaf ⟨4,0,0,by decide⟩) (BTree.leaf ⟨6,0,0,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨8,0,0,by decide⟩) (BTree.leaf ⟨10,0,0,by decide⟩)) (BTree.node (BTree.leaf ⟨12,0,0,by decide⟩) (BTree.leaf ⟨14,0,0,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨16,0,0,by decide⟩) (BTree.leaf ⟨18,0,0,by decide⟩)) (BTree.node (BTree.leaf ⟨20,0,0,by decide⟩) (BTree.leaf ⟨0,2,0,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨2,2,0,by decide⟩) (BTree.leaf ⟨4,2,0,by decide⟩)) (BTree.node (BTree.leaf ⟨6,2,0,by decide⟩) (BTree.leaf ⟨8,2,0,by decide⟩)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨10,2,0,by decide⟩) (BTree.leaf ⟨12,2,0,by decide⟩)) (BTree.node (BTree.leaf ⟨14,2,0,by decide⟩) (BTree.leaf ⟨16,2,0,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨0,4,0,by decide⟩) (BTree.leaf ⟨2,4,0,by decide⟩)) (BTree.node (BTree.leaf ⟨4,4,0,by decide⟩) (BTree.leaf ⟨6,4,0,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨8,4,0,by decide⟩) (BTree.leaf ⟨10,4,0,by decide⟩)) (BTree.node (BTree.leaf ⟨12,4,0,by decide⟩) (BTree.leaf ⟨0,6,0,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨2,6,0,by decide⟩) (BTree.leaf ⟨4,6,0,by decide⟩)) (BTree.node (BTree.leaf ⟨6,6,0,by decide⟩) (BTree.leaf ⟨8,6,0,by decide⟩))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨0,8,0,by decide⟩) (BTree.leaf ⟨2,8,0,by decide⟩)) (BTree.node (BTree.leaf ⟨4,8,0,by decide⟩) (BTree.leaf ⟨0,0,1,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨2,0,1,by decide⟩) (BTree.leaf ⟨4,0,1,by decide⟩)) (BTree.node (BTree.leaf ⟨6,0,1,by decide⟩) (BTree.leaf ⟨8,0,1,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨10,0,1,by decide⟩) (BTree.leaf ⟨12,0,1,by decide⟩)) (BTree.node (BTree.leaf ⟨14,0,1,by decide⟩) (BTree.leaf ⟨16,0,1,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨18,0,1,by decide⟩) (BTree.leaf ⟨20,0,1,by decide⟩)) (BTree.node (BTree.leaf ⟨0,2,1,by decide⟩) (BTree.leaf ⟨2,2,1,by decide⟩)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨4,2,1,by decide⟩) (BTree.leaf ⟨6,2,1,by decide⟩)) (BTree.node (BTree.leaf ⟨8,2,1,by decide⟩) (BTree.leaf ⟨10,2,1,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨12,2,1,by decide⟩) (BTree.leaf ⟨14,2,1,by decide⟩)) (BTree.node (BTree.leaf ⟨16,2,1,by decide⟩) (BTree.leaf ⟨0,4,1,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨2,4,1,by decide⟩) (BTree.leaf ⟨4,4,1,by decide⟩)) (BTree.node (BTree.leaf ⟨6,4,1,by decide⟩) (BTree.leaf ⟨8,4,1,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨10,4,1,by decide⟩) (BTree.leaf ⟨12,4,1,by decide⟩)) (BTree.node (BTree.leaf ⟨0,6,1,by decide⟩) (BTree.leaf ⟨2,6,1,by decide⟩)))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨4,6,1,by decide⟩) (BTree.leaf ⟨6,6,1,by decide⟩)) (BTree.node (BTree.leaf ⟨8,6,1,by decide⟩) (BTree.leaf ⟨0,8,1,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨2,8,1,by decide⟩) (BTree.leaf ⟨4,8,1,by decide⟩)) (BTree.node (BTree.leaf ⟨0,0,2,by decide⟩) (BTree.leaf ⟨2,0,2,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨4,0,2,by decide⟩) (BTree.leaf ⟨6,0,2,by decide⟩)) (BTree.node (BTree.leaf ⟨8,0,2,by decide⟩) (BTree.leaf ⟨10,0,2,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨12,0,2,by decide⟩) (BTree.leaf ⟨14,0,2,by decide⟩)) (BTree.node (BTree.leaf ⟨16,0,2,by decide⟩) (BTree.leaf ⟨18,0,2,by decide⟩)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨20,0,2,by decide⟩) (BTree.leaf ⟨0,2,2,by decide⟩)) (BTree.node (BTree.leaf ⟨2,2,2,by decide⟩) (BTree.leaf ⟨4,2,2,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨6,2,2,by decide⟩) (BTree.leaf ⟨8,2,2,by decide⟩)) (BTree.node (BTree.leaf ⟨10,2,2,by decide⟩) (BTree.leaf ⟨12,2,2,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨14,2,2,by decide⟩) (BTree.leaf ⟨16,2,2,by decide⟩)) (BTree.node (BTree.leaf ⟨0,4,2,by decide⟩) (BTree.leaf ⟨2,4,2,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨4,4,2,by decide⟩) (BTree.leaf ⟨6,4,2,by decide⟩)) (BTree.node (BTree.leaf ⟨8,4,2,by decide⟩) (BTree.leaf ⟨10,4,2,by decide⟩))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨12,4,2,by decide⟩) (BTree.leaf ⟨0,6,2,by decide⟩)) (BTree.node (BTree.leaf ⟨2,6,2,by decide⟩) (BTree.leaf ⟨4,6,2,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨6,6,2,by decide⟩) (BTree.leaf ⟨8,6,2,by decide⟩)) (BTree.node (BTree.leaf ⟨0,8,2,by decide⟩) (BTree.leaf ⟨2,8,2,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨4,8,2,by decide⟩) (BTree.leaf ⟨0,0,3,by decide⟩)) (BTree.node (BTree.leaf ⟨2,0,3,by decide⟩) (BTree.leaf ⟨4,0,3,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨6,0,3,by decide⟩) (BTree.leaf ⟨8,0,3,by decide⟩)) (BTree.node (BTree.leaf ⟨10,0,3,by decide⟩) (BTree.leaf ⟨12,0,3,by decide⟩)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨14,0,3,by decide⟩) (BTree.leaf ⟨16,0,3,by decide⟩)) (BTree.node (BTree.leaf ⟨18,0,3,by decide⟩) (BTree.leaf ⟨20,0,3,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨0,2,3,by decide⟩) (BTree.leaf ⟨2,2,3,by decide⟩)) (BTree.node (BTree.leaf ⟨4,2,3,by decide⟩) (BTree.leaf ⟨6,2,3,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨8,2,3,by decide⟩) (BTree.leaf ⟨10,2,3,by decide⟩)) (BTree.node (BTree.leaf ⟨12,2,3,by decide⟩) (BTree.leaf ⟨14,2,3,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨16,2,3,by decide⟩) (BTree.leaf ⟨0,4,3,by decide⟩)) (BTree.node (BTree.leaf ⟨2,4,3,by decide⟩) (BTree.leaf ⟨4,4,3,by decide⟩))))))))
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨6,4,3,by decide⟩) (BTree.leaf ⟨8,4,3,by decide⟩)) (BTree.node (BTree.leaf ⟨10,4,3,by decide⟩) (BTree.leaf ⟨12,4,3,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨0,6,3,by decide⟩) (BTree.leaf ⟨2,6,3,by decide⟩)) (BTree.node (BTree.leaf ⟨4,6,3,by decide⟩) (BTree.leaf ⟨6,6,3,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨8,6,3,by decide⟩) (BTree.leaf ⟨0,8,3,by decide⟩)) (BTree.node (BTree.leaf ⟨2,8,3,by decide⟩) (BTree.leaf ⟨4,8,3,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨0,0,4,by decide⟩) (BTree.leaf ⟨2,0,4,by decide⟩)) (BTree.node (BTree.leaf ⟨4,0,4,by decide⟩) (BTree.leaf ⟨6,0,4,by decide⟩)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨8,0,4,by decide⟩) (BTree.leaf ⟨10,0,4,by decide⟩)) (BTree.node (BTree.leaf ⟨12,0,4,by decide⟩) (BTree.leaf ⟨14,0,4,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨16,0,4,by decide⟩) (BTree.leaf ⟨18,0,4,by decide⟩)) (BTree.node (BTree.leaf ⟨20,0,4,by decide⟩) (BTree.leaf ⟨0,2,4,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨2,2,4,by decide⟩) (BTree.leaf ⟨4,2,4,by decide⟩)) (BTree.node (BTree.leaf ⟨6,2,4,by decide⟩) (BTree.leaf ⟨8,2,4,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨10,2,4,by decide⟩) (BTree.leaf ⟨12,2,4,by decide⟩)) (BTree.node (BTree.leaf ⟨14,2,4,by decide⟩) (BTree.leaf ⟨16,2,4,by decide⟩))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨0,4,4,by decide⟩) (BTree.leaf ⟨2,4,4,by decide⟩)) (BTree.node (BTree.leaf ⟨4,4,4,by decide⟩) (BTree.leaf ⟨6,4,4,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨8,4,4,by decide⟩) (BTree.leaf ⟨10,4,4,by decide⟩)) (BTree.node (BTree.leaf ⟨12,4,4,by decide⟩) (BTree.leaf ⟨0,6,4,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨2,6,4,by decide⟩) (BTree.leaf ⟨4,6,4,by decide⟩)) (BTree.node (BTree.leaf ⟨6,6,4,by decide⟩) (BTree.leaf ⟨8,6,4,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨0,8,4,by decide⟩) (BTree.leaf ⟨2,8,4,by decide⟩)) (BTree.node (BTree.leaf ⟨4,8,4,by decide⟩) (BTree.leaf ⟨0,0,5,by decide⟩)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨2,0,5,by decide⟩) (BTree.leaf ⟨4,0,5,by decide⟩)) (BTree.node (BTree.leaf ⟨6,0,5,by decide⟩) (BTree.leaf ⟨8,0,5,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨10,0,5,by decide⟩) (BTree.leaf ⟨12,0,5,by decide⟩)) (BTree.node (BTree.leaf ⟨14,0,5,by decide⟩) (BTree.leaf ⟨16,0,5,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨18,0,5,by decide⟩) (BTree.leaf ⟨20,0,5,by decide⟩)) (BTree.node (BTree.leaf ⟨0,2,5,by decide⟩) (BTree.leaf ⟨2,2,5,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨4,2,5,by decide⟩) (BTree.leaf ⟨6,2,5,by decide⟩)) (BTree.node (BTree.leaf ⟨8,2,5,by decide⟩) (BTree.leaf ⟨10,2,5,by decide⟩)))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨12,2,5,by decide⟩) (BTree.leaf ⟨14,2,5,by decide⟩)) (BTree.node (BTree.leaf ⟨16,2,5,by decide⟩) (BTree.leaf ⟨0,4,5,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨2,4,5,by decide⟩) (BTree.leaf ⟨4,4,5,by decide⟩)) (BTree.node (BTree.leaf ⟨6,4,5,by decide⟩) (BTree.leaf ⟨8,4,5,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨10,4,5,by decide⟩) (BTree.leaf ⟨12,4,5,by decide⟩)) (BTree.node (BTree.leaf ⟨0,6,5,by decide⟩) (BTree.leaf ⟨2,6,5,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨4,6,5,by decide⟩) (BTree.leaf ⟨6,6,5,by decide⟩)) (BTree.node (BTree.leaf ⟨8,6,5,by decide⟩) (BTree.leaf ⟨0,8,5,by decide⟩)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨2,8,5,by decide⟩) (BTree.leaf ⟨4,8,5,by decide⟩)) (BTree.node (BTree.leaf ⟨0,0,6,by decide⟩) (BTree.leaf ⟨2,0,6,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨4,0,6,by decide⟩) (BTree.leaf ⟨6,0,6,by decide⟩)) (BTree.node (BTree.leaf ⟨8,0,6,by decide⟩) (BTree.leaf ⟨10,0,6,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨12,0,6,by decide⟩) (BTree.leaf ⟨14,0,6,by decide⟩)) (BTree.node (BTree.leaf ⟨16,0,6,by decide⟩) (BTree.leaf ⟨18,0,6,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨20,0,6,by decide⟩) (BTree.leaf ⟨0,2,6,by decide⟩)) (BTree.node (BTree.leaf ⟨2,2,6,by decide⟩) (BTree.leaf ⟨4,2,6,by decide⟩))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨6,2,6,by decide⟩) (BTree.leaf ⟨8,2,6,by decide⟩)) (BTree.node (BTree.leaf ⟨10,2,6,by decide⟩) (BTree.leaf ⟨12,2,6,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨14,2,6,by decide⟩) (BTree.leaf ⟨16,2,6,by decide⟩)) (BTree.node (BTree.leaf ⟨0,4,6,by decide⟩) (BTree.leaf ⟨2,4,6,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨4,4,6,by decide⟩) (BTree.leaf ⟨6,4,6,by decide⟩)) (BTree.node (BTree.leaf ⟨8,4,6,by decide⟩) (BTree.leaf ⟨10,4,6,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨12,4,6,by decide⟩) (BTree.leaf ⟨0,6,6,by decide⟩)) (BTree.node (BTree.leaf ⟨2,6,6,by decide⟩) (BTree.leaf ⟨4,6,6,by decide⟩)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨6,6,6,by decide⟩) (BTree.leaf ⟨8,6,6,by decide⟩)) (BTree.node (BTree.leaf ⟨0,8,6,by decide⟩) (BTree.leaf ⟨2,8,6,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨4,8,6,by decide⟩) (BTree.leaf ⟨0,0,7,by decide⟩)) (BTree.node (BTree.leaf ⟨2,0,7,by decide⟩) (BTree.leaf ⟨4,0,7,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨6,0,7,by decide⟩) (BTree.leaf ⟨8,0,7,by decide⟩)) (BTree.node (BTree.leaf ⟨10,0,7,by decide⟩) (BTree.leaf ⟨12,0,7,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨14,0,7,by decide⟩) (BTree.leaf ⟨16,0,7,by decide⟩)) (BTree.node (BTree.leaf ⟨18,0,7,by decide⟩) (BTree.leaf ⟨20,0,7,by decide⟩)))))))))
  (BTree.node
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨0,2,7,by decide⟩) (BTree.leaf ⟨2,2,7,by decide⟩)) (BTree.node (BTree.leaf ⟨4,2,7,by decide⟩) (BTree.leaf ⟨6,2,7,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨8,2,7,by decide⟩) (BTree.leaf ⟨10,2,7,by decide⟩)) (BTree.node (BTree.leaf ⟨12,2,7,by decide⟩) (BTree.leaf ⟨14,2,7,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨16,2,7,by decide⟩) (BTree.leaf ⟨0,4,7,by decide⟩)) (BTree.node (BTree.leaf ⟨2,4,7,by decide⟩) (BTree.leaf ⟨4,4,7,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨6,4,7,by decide⟩) (BTree.leaf ⟨8,4,7,by decide⟩)) (BTree.node (BTree.leaf ⟨10,4,7,by decide⟩) (BTree.leaf ⟨12,4,7,by decide⟩)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨0,6,7,by decide⟩) (BTree.leaf ⟨2,6,7,by decide⟩)) (BTree.node (BTree.leaf ⟨4,6,7,by decide⟩) (BTree.leaf ⟨6,6,7,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨8,6,7,by decide⟩) (BTree.leaf ⟨0,8,7,by decide⟩)) (BTree.node (BTree.leaf ⟨2,8,7,by decide⟩) (BTree.leaf ⟨4,8,7,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨0,0,8,by decide⟩) (BTree.leaf ⟨2,0,8,by decide⟩)) (BTree.node (BTree.leaf ⟨4,0,8,by decide⟩) (BTree.leaf ⟨6,0,8,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨8,0,8,by decide⟩) (BTree.leaf ⟨10,0,8,by decide⟩)) (BTree.node (BTree.leaf ⟨12,0,8,by decide⟩) (BTree.leaf ⟨14,0,8,by decide⟩))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨16,0,8,by decide⟩) (BTree.leaf ⟨18,0,8,by decide⟩)) (BTree.node (BTree.leaf ⟨20,0,8,by decide⟩) (BTree.leaf ⟨0,2,8,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨2,2,8,by decide⟩) (BTree.leaf ⟨4,2,8,by decide⟩)) (BTree.node (BTree.leaf ⟨6,2,8,by decide⟩) (BTree.leaf ⟨8,2,8,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨10,2,8,by decide⟩) (BTree.leaf ⟨12,2,8,by decide⟩)) (BTree.node (BTree.leaf ⟨14,2,8,by decide⟩) (BTree.leaf ⟨16,2,8,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨0,4,8,by decide⟩) (BTree.leaf ⟨2,4,8,by decide⟩)) (BTree.node (BTree.leaf ⟨4,4,8,by decide⟩) (BTree.leaf ⟨6,4,8,by decide⟩)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨8,4,8,by decide⟩) (BTree.leaf ⟨10,4,8,by decide⟩)) (BTree.node (BTree.leaf ⟨12,4,8,by decide⟩) (BTree.leaf ⟨0,6,8,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨2,6,8,by decide⟩) (BTree.leaf ⟨4,6,8,by decide⟩)) (BTree.node (BTree.leaf ⟨6,6,8,by decide⟩) (BTree.leaf ⟨8,6,8,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨0,8,8,by decide⟩) (BTree.leaf ⟨2,8,8,by decide⟩)) (BTree.node (BTree.leaf ⟨4,8,8,by decide⟩) (BTree.leaf ⟨0,0,9,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨2,0,9,by decide⟩) (BTree.leaf ⟨4,0,9,by decide⟩)) (BTree.node (BTree.leaf ⟨6,0,9,by decide⟩) (BTree.leaf ⟨8,0,9,by decide⟩)))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨10,0,9,by decide⟩) (BTree.leaf ⟨12,0,9,by decide⟩)) (BTree.node (BTree.leaf ⟨14,0,9,by decide⟩) (BTree.leaf ⟨16,0,9,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨18,0,9,by decide⟩) (BTree.leaf ⟨20,0,9,by decide⟩)) (BTree.node (BTree.leaf ⟨0,2,9,by decide⟩) (BTree.leaf ⟨2,2,9,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨4,2,9,by decide⟩) (BTree.leaf ⟨6,2,9,by decide⟩)) (BTree.node (BTree.leaf ⟨8,2,9,by decide⟩) (BTree.leaf ⟨10,2,9,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨12,2,9,by decide⟩) (BTree.leaf ⟨14,2,9,by decide⟩)) (BTree.node (BTree.leaf ⟨16,2,9,by decide⟩) (BTree.leaf ⟨0,4,9,by decide⟩)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨2,4,9,by decide⟩) (BTree.leaf ⟨4,4,9,by decide⟩)) (BTree.node (BTree.leaf ⟨6,4,9,by decide⟩) (BTree.leaf ⟨8,4,9,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨10,4,9,by decide⟩) (BTree.leaf ⟨12,4,9,by decide⟩)) (BTree.node (BTree.leaf ⟨0,6,9,by decide⟩) (BTree.leaf ⟨2,6,9,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨4,6,9,by decide⟩) (BTree.leaf ⟨6,6,9,by decide⟩)) (BTree.node (BTree.leaf ⟨8,6,9,by decide⟩) (BTree.leaf ⟨0,8,9,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨2,8,9,by decide⟩) (BTree.leaf ⟨4,8,9,by decide⟩)) (BTree.node (BTree.leaf ⟨0,0,10,by decide⟩) (BTree.leaf ⟨2,0,10,by decide⟩))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨4,0,10,by decide⟩) (BTree.leaf ⟨6,0,10,by decide⟩)) (BTree.node (BTree.leaf ⟨8,0,10,by decide⟩) (BTree.leaf ⟨10,0,10,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨12,0,10,by decide⟩) (BTree.leaf ⟨14,0,10,by decide⟩)) (BTree.node (BTree.leaf ⟨16,0,10,by decide⟩) (BTree.leaf ⟨18,0,10,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨20,0,10,by decide⟩) (BTree.leaf ⟨0,2,10,by decide⟩)) (BTree.node (BTree.leaf ⟨2,2,10,by decide⟩) (BTree.leaf ⟨4,2,10,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨6,2,10,by decide⟩) (BTree.leaf ⟨8,2,10,by decide⟩)) (BTree.node (BTree.leaf ⟨10,2,10,by decide⟩) (BTree.leaf ⟨12,2,10,by decide⟩)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨14,2,10,by decide⟩) (BTree.leaf ⟨16,2,10,by decide⟩)) (BTree.node (BTree.leaf ⟨0,4,10,by decide⟩) (BTree.leaf ⟨2,4,10,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨4,4,10,by decide⟩) (BTree.leaf ⟨6,4,10,by decide⟩)) (BTree.node (BTree.leaf ⟨8,4,10,by decide⟩) (BTree.leaf ⟨10,4,10,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨12,4,10,by decide⟩) (BTree.leaf ⟨0,6,10,by decide⟩)) (BTree.node (BTree.leaf ⟨2,6,10,by decide⟩) (BTree.leaf ⟨4,6,10,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨6,6,10,by decide⟩) (BTree.leaf ⟨8,6,10,by decide⟩)) (BTree.node (BTree.leaf ⟨0,8,10,by decide⟩) (BTree.leaf ⟨2,8,10,by decide⟩))))))))
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨4,8,10,by decide⟩) (BTree.leaf ⟨0,0,11,by decide⟩)) (BTree.node (BTree.leaf ⟨2,0,11,by decide⟩) (BTree.leaf ⟨4,0,11,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨6,0,11,by decide⟩) (BTree.leaf ⟨8,0,11,by decide⟩)) (BTree.node (BTree.leaf ⟨10,0,11,by decide⟩) (BTree.leaf ⟨12,0,11,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨14,0,11,by decide⟩) (BTree.leaf ⟨16,0,11,by decide⟩)) (BTree.node (BTree.leaf ⟨18,0,11,by decide⟩) (BTree.leaf ⟨20,0,11,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨0,2,11,by decide⟩) (BTree.leaf ⟨2,2,11,by decide⟩)) (BTree.node (BTree.leaf ⟨4,2,11,by decide⟩) (BTree.leaf ⟨6,2,11,by decide⟩)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨8,2,11,by decide⟩) (BTree.leaf ⟨10,2,11,by decide⟩)) (BTree.node (BTree.leaf ⟨12,2,11,by decide⟩) (BTree.leaf ⟨14,2,11,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨16,2,11,by decide⟩) (BTree.leaf ⟨0,4,11,by decide⟩)) (BTree.node (BTree.leaf ⟨2,4,11,by decide⟩) (BTree.leaf ⟨4,4,11,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨6,4,11,by decide⟩) (BTree.leaf ⟨8,4,11,by decide⟩)) (BTree.node (BTree.leaf ⟨10,4,11,by decide⟩) (BTree.leaf ⟨12,4,11,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨0,6,11,by decide⟩) (BTree.leaf ⟨2,6,11,by decide⟩)) (BTree.node (BTree.leaf ⟨4,6,11,by decide⟩) (BTree.leaf ⟨6,6,11,by decide⟩))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨8,6,11,by decide⟩) (BTree.leaf ⟨0,8,11,by decide⟩)) (BTree.node (BTree.leaf ⟨2,8,11,by decide⟩) (BTree.leaf ⟨4,8,11,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨0,0,12,by decide⟩) (BTree.leaf ⟨2,0,12,by decide⟩)) (BTree.node (BTree.leaf ⟨4,0,12,by decide⟩) (BTree.leaf ⟨6,0,12,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨8,0,12,by decide⟩) (BTree.leaf ⟨10,0,12,by decide⟩)) (BTree.node (BTree.leaf ⟨12,0,12,by decide⟩) (BTree.leaf ⟨14,0,12,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨16,0,12,by decide⟩) (BTree.leaf ⟨18,0,12,by decide⟩)) (BTree.node (BTree.leaf ⟨20,0,12,by decide⟩) (BTree.leaf ⟨0,2,12,by decide⟩)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨2,2,12,by decide⟩) (BTree.leaf ⟨4,2,12,by decide⟩)) (BTree.node (BTree.leaf ⟨6,2,12,by decide⟩) (BTree.leaf ⟨8,2,12,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨10,2,12,by decide⟩) (BTree.leaf ⟨12,2,12,by decide⟩)) (BTree.node (BTree.leaf ⟨14,2,12,by decide⟩) (BTree.leaf ⟨16,2,12,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨0,4,12,by decide⟩) (BTree.leaf ⟨2,4,12,by decide⟩)) (BTree.node (BTree.leaf ⟨4,4,12,by decide⟩) (BTree.leaf ⟨6,4,12,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨8,4,12,by decide⟩) (BTree.leaf ⟨10,4,12,by decide⟩)) (BTree.node (BTree.leaf ⟨12,4,12,by decide⟩) (BTree.leaf ⟨0,6,12,by decide⟩)))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨2,6,12,by decide⟩) (BTree.leaf ⟨4,6,12,by decide⟩)) (BTree.node (BTree.leaf ⟨6,6,12,by decide⟩) (BTree.leaf ⟨8,6,12,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨0,8,12,by decide⟩) (BTree.leaf ⟨2,8,12,by decide⟩)) (BTree.node (BTree.leaf ⟨4,8,12,by decide⟩) (BTree.leaf ⟨0,0,13,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨2,0,13,by decide⟩) (BTree.leaf ⟨4,0,13,by decide⟩)) (BTree.node (BTree.leaf ⟨6,0,13,by decide⟩) (BTree.leaf ⟨8,0,13,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨10,0,13,by decide⟩) (BTree.leaf ⟨12,0,13,by decide⟩)) (BTree.node (BTree.leaf ⟨14,0,13,by decide⟩) (BTree.leaf ⟨16,0,13,by decide⟩)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨18,0,13,by decide⟩) (BTree.leaf ⟨20,0,13,by decide⟩)) (BTree.node (BTree.leaf ⟨0,2,13,by decide⟩) (BTree.leaf ⟨2,2,13,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨4,2,13,by decide⟩) (BTree.leaf ⟨6,2,13,by decide⟩)) (BTree.node (BTree.leaf ⟨8,2,13,by decide⟩) (BTree.leaf ⟨10,2,13,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨12,2,13,by decide⟩) (BTree.leaf ⟨14,2,13,by decide⟩)) (BTree.node (BTree.leaf ⟨16,2,13,by decide⟩) (BTree.leaf ⟨0,4,13,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨2,4,13,by decide⟩) (BTree.leaf ⟨4,4,13,by decide⟩)) (BTree.node (BTree.leaf ⟨6,4,13,by decide⟩) (BTree.leaf ⟨8,4,13,by decide⟩))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨10,4,13,by decide⟩) (BTree.leaf ⟨12,4,13,by decide⟩)) (BTree.node (BTree.leaf ⟨0,6,13,by decide⟩) (BTree.leaf ⟨2,6,13,by decide⟩))) (BTree.node (BTree.node (BTree.leaf ⟨4,6,13,by decide⟩) (BTree.leaf ⟨6,6,13,by decide⟩)) (BTree.node (BTree.leaf ⟨8,6,13,by decide⟩) (BTree.leaf ⟨0,8,13,by decide⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨2,8,13,by decide⟩) (BTree.leaf ⟨4,8,13,by decide⟩)) (BTree.node (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩) (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩))) (BTree.node (BTree.node (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩) (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩)) (BTree.node (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩) (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩) (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩)) (BTree.node (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩) (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩))) (BTree.node (BTree.node (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩) (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩)) (BTree.node (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩) (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩) (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩)) (BTree.node (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩) (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩))) (BTree.node (BTree.node (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩) (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩)) (BTree.node (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩) (BTree.leaf ⟨0,0,0,Nat.zero_le 13⟩)))))))))
private theorem colsTree_depth : colsTree.isDepth 9 = true := by rfl
def colAtTree : BTree ℕ :=
  BTree.node
  (BTree.node
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 1)) (BTree.node (BTree.leaf 2) (BTree.leaf 3))) (BTree.node (BTree.node (BTree.leaf 4) (BTree.leaf 5)) (BTree.node (BTree.leaf 6) (BTree.leaf 7))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 8) (BTree.leaf 9)) (BTree.node (BTree.leaf 10) (BTree.leaf 35))) (BTree.node (BTree.node (BTree.leaf 36) (BTree.leaf 37)) (BTree.node (BTree.leaf 38) (BTree.leaf 39)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 40) (BTree.leaf 41)) (BTree.node (BTree.leaf 42) (BTree.leaf 43))) (BTree.node (BTree.node (BTree.leaf 44) (BTree.leaf 45)) (BTree.node (BTree.leaf 70) (BTree.leaf 71))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 72) (BTree.leaf 73)) (BTree.node (BTree.leaf 74) (BTree.leaf 75))) (BTree.node (BTree.node (BTree.leaf 76) (BTree.leaf 77)) (BTree.node (BTree.leaf 78) (BTree.leaf 79))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 80) (BTree.leaf 105)) (BTree.node (BTree.leaf 106) (BTree.leaf 107))) (BTree.node (BTree.node (BTree.leaf 108) (BTree.leaf 109)) (BTree.node (BTree.leaf 110) (BTree.leaf 111))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 112) (BTree.leaf 113)) (BTree.node (BTree.leaf 114) (BTree.leaf 115))) (BTree.node (BTree.node (BTree.leaf 140) (BTree.leaf 141)) (BTree.node (BTree.leaf 142) (BTree.leaf 143)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 144) (BTree.leaf 145)) (BTree.node (BTree.leaf 146) (BTree.leaf 147))) (BTree.node (BTree.node (BTree.leaf 148) (BTree.leaf 149)) (BTree.node (BTree.leaf 150) (BTree.leaf 175))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 176) (BTree.leaf 177)) (BTree.node (BTree.leaf 178) (BTree.leaf 179))) (BTree.node (BTree.node (BTree.leaf 180) (BTree.leaf 181)) (BTree.node (BTree.leaf 182) (BTree.leaf 183)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 184) (BTree.leaf 185)) (BTree.node (BTree.leaf 210) (BTree.leaf 211))) (BTree.node (BTree.node (BTree.leaf 212) (BTree.leaf 213)) (BTree.node (BTree.leaf 214) (BTree.leaf 215))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 216) (BTree.leaf 217)) (BTree.node (BTree.leaf 218) (BTree.leaf 219))) (BTree.node (BTree.node (BTree.leaf 220) (BTree.leaf 245)) (BTree.node (BTree.leaf 246) (BTree.leaf 247)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 248) (BTree.leaf 249)) (BTree.node (BTree.leaf 250) (BTree.leaf 251))) (BTree.node (BTree.node (BTree.leaf 252) (BTree.leaf 253)) (BTree.node (BTree.leaf 254) (BTree.leaf 255))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 280) (BTree.leaf 281)) (BTree.node (BTree.leaf 282) (BTree.leaf 283))) (BTree.node (BTree.node (BTree.leaf 284) (BTree.leaf 285)) (BTree.node (BTree.leaf 286) (BTree.leaf 287))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 288) (BTree.leaf 289)) (BTree.node (BTree.leaf 290) (BTree.leaf 315))) (BTree.node (BTree.node (BTree.leaf 316) (BTree.leaf 317)) (BTree.node (BTree.leaf 318) (BTree.leaf 319))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 320) (BTree.leaf 321)) (BTree.node (BTree.leaf 322) (BTree.leaf 323))) (BTree.node (BTree.node (BTree.leaf 324) (BTree.leaf 325)) (BTree.node (BTree.leaf 350) (BTree.leaf 351)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 352) (BTree.leaf 353)) (BTree.node (BTree.leaf 354) (BTree.leaf 355))) (BTree.node (BTree.node (BTree.leaf 356) (BTree.leaf 357)) (BTree.node (BTree.leaf 358) (BTree.leaf 359))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 360) (BTree.leaf 385)) (BTree.node (BTree.leaf 386) (BTree.leaf 387))) (BTree.node (BTree.node (BTree.leaf 388) (BTree.leaf 389)) (BTree.node (BTree.leaf 390) (BTree.leaf 391))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 392) (BTree.leaf 393)) (BTree.node (BTree.leaf 394) (BTree.leaf 395))) (BTree.node (BTree.node (BTree.leaf 420) (BTree.leaf 421)) (BTree.node (BTree.leaf 422) (BTree.leaf 423))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 424) (BTree.leaf 425)) (BTree.node (BTree.leaf 426) (BTree.leaf 427))) (BTree.node (BTree.node (BTree.leaf 428) (BTree.leaf 429)) (BTree.node (BTree.leaf 430) (BTree.leaf 455)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 456) (BTree.leaf 457)) (BTree.node (BTree.leaf 458) (BTree.leaf 459))) (BTree.node (BTree.node (BTree.leaf 460) (BTree.leaf 461)) (BTree.node (BTree.leaf 462) (BTree.leaf 463))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 464) (BTree.leaf 465)) (BTree.node (BTree.leaf 11) (BTree.leaf 12))) (BTree.node (BTree.node (BTree.leaf 13) (BTree.leaf 14)) (BTree.node (BTree.leaf 15) (BTree.leaf 16))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 17) (BTree.leaf 18)) (BTree.node (BTree.leaf 19) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 46)) (BTree.node (BTree.leaf 47) (BTree.leaf 48))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 49) (BTree.leaf 50)) (BTree.node (BTree.leaf 51) (BTree.leaf 52))) (BTree.node (BTree.node (BTree.leaf 53) (BTree.leaf 54)) (BTree.node (BTree.leaf 490) (BTree.leaf 490)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 81) (BTree.leaf 82)) (BTree.node (BTree.leaf 83) (BTree.leaf 84))) (BTree.node (BTree.node (BTree.leaf 85) (BTree.leaf 86)) (BTree.node (BTree.leaf 87) (BTree.leaf 88))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 89) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 116))) (BTree.node (BTree.node (BTree.leaf 117) (BTree.leaf 118)) (BTree.node (BTree.leaf 119) (BTree.leaf 120)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 121) (BTree.leaf 122)) (BTree.node (BTree.leaf 123) (BTree.leaf 124))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 151) (BTree.leaf 152))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 153) (BTree.leaf 154)) (BTree.node (BTree.leaf 155) (BTree.leaf 156))) (BTree.node (BTree.node (BTree.leaf 157) (BTree.leaf 158)) (BTree.node (BTree.leaf 159) (BTree.leaf 490)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 186)) (BTree.node (BTree.leaf 187) (BTree.leaf 188))) (BTree.node (BTree.node (BTree.leaf 189) (BTree.leaf 190)) (BTree.node (BTree.leaf 191) (BTree.leaf 192))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 193) (BTree.leaf 194)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 221) (BTree.leaf 222)) (BTree.node (BTree.leaf 223) (BTree.leaf 224))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 225) (BTree.leaf 226)) (BTree.node (BTree.leaf 227) (BTree.leaf 228))) (BTree.node (BTree.node (BTree.leaf 229) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 256))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 257) (BTree.leaf 258)) (BTree.node (BTree.leaf 259) (BTree.leaf 260))) (BTree.node (BTree.node (BTree.leaf 261) (BTree.leaf 262)) (BTree.node (BTree.leaf 263) (BTree.leaf 264)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 291) (BTree.leaf 292))) (BTree.node (BTree.node (BTree.leaf 293) (BTree.leaf 294)) (BTree.node (BTree.leaf 295) (BTree.leaf 296))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 297) (BTree.leaf 298)) (BTree.node (BTree.leaf 299) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 326)) (BTree.node (BTree.leaf 327) (BTree.leaf 328)))))))))
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 329) (BTree.leaf 330)) (BTree.node (BTree.leaf 331) (BTree.leaf 332))) (BTree.node (BTree.node (BTree.leaf 333) (BTree.leaf 334)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 361) (BTree.leaf 362)) (BTree.node (BTree.leaf 363) (BTree.leaf 364))) (BTree.node (BTree.node (BTree.leaf 365) (BTree.leaf 366)) (BTree.node (BTree.leaf 367) (BTree.leaf 368)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 369) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 396))) (BTree.node (BTree.node (BTree.leaf 397) (BTree.leaf 398)) (BTree.node (BTree.leaf 399) (BTree.leaf 400))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 401) (BTree.leaf 402)) (BTree.node (BTree.leaf 403) (BTree.leaf 404))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 431) (BTree.leaf 432))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 433) (BTree.leaf 434)) (BTree.node (BTree.leaf 435) (BTree.leaf 436))) (BTree.node (BTree.node (BTree.leaf 437) (BTree.leaf 438)) (BTree.node (BTree.leaf 439) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 466)) (BTree.node (BTree.leaf 467) (BTree.leaf 468))) (BTree.node (BTree.node (BTree.leaf 469) (BTree.leaf 470)) (BTree.node (BTree.leaf 471) (BTree.leaf 472)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 473) (BTree.leaf 474)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 20) (BTree.leaf 21)) (BTree.node (BTree.leaf 22) (BTree.leaf 23))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 24) (BTree.leaf 25)) (BTree.node (BTree.leaf 26) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 55)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 56) (BTree.leaf 57)) (BTree.node (BTree.leaf 58) (BTree.leaf 59))) (BTree.node (BTree.node (BTree.leaf 60) (BTree.leaf 61)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 90) (BTree.leaf 91))) (BTree.node (BTree.node (BTree.leaf 92) (BTree.leaf 93)) (BTree.node (BTree.leaf 94) (BTree.leaf 95)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 96) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 125)) (BTree.node (BTree.leaf 126) (BTree.leaf 127))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 128) (BTree.leaf 129)) (BTree.node (BTree.leaf 130) (BTree.leaf 131))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 160) (BTree.leaf 161)) (BTree.node (BTree.leaf 162) (BTree.leaf 163))) (BTree.node (BTree.node (BTree.leaf 164) (BTree.leaf 165)) (BTree.node (BTree.leaf 166) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 195))) (BTree.node (BTree.node (BTree.leaf 196) (BTree.leaf 197)) (BTree.node (BTree.leaf 198) (BTree.leaf 199)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 200) (BTree.leaf 201)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 230) (BTree.leaf 231))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 232) (BTree.leaf 233)) (BTree.node (BTree.leaf 234) (BTree.leaf 235))) (BTree.node (BTree.node (BTree.leaf 236) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 265)) (BTree.node (BTree.leaf 266) (BTree.leaf 267))) (BTree.node (BTree.node (BTree.leaf 268) (BTree.leaf 269)) (BTree.node (BTree.leaf 270) (BTree.leaf 271))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 300) (BTree.leaf 301)) (BTree.node (BTree.leaf 302) (BTree.leaf 303)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 304) (BTree.leaf 305)) (BTree.node (BTree.leaf 306) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 335))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 336) (BTree.leaf 337)) (BTree.node (BTree.leaf 338) (BTree.leaf 339))) (BTree.node (BTree.node (BTree.leaf 340) (BTree.leaf 341)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 370) (BTree.leaf 371))) (BTree.node (BTree.node (BTree.leaf 372) (BTree.leaf 373)) (BTree.node (BTree.leaf 374) (BTree.leaf 375))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 376) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 405)) (BTree.node (BTree.leaf 406) (BTree.leaf 407)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 408) (BTree.leaf 409)) (BTree.node (BTree.leaf 410) (BTree.leaf 411))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 440) (BTree.leaf 441)) (BTree.node (BTree.leaf 442) (BTree.leaf 443))) (BTree.node (BTree.node (BTree.leaf 444) (BTree.leaf 445)) (BTree.node (BTree.leaf 446) (BTree.leaf 490)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 475))) (BTree.node (BTree.node (BTree.leaf 476) (BTree.leaf 477)) (BTree.node (BTree.leaf 478) (BTree.leaf 479))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 480) (BTree.leaf 481)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 27) (BTree.leaf 28)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 29) (BTree.leaf 30)) (BTree.node (BTree.leaf 31) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 62)) (BTree.node (BTree.leaf 63) (BTree.leaf 64))) (BTree.node (BTree.node (BTree.leaf 65) (BTree.leaf 66)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 97) (BTree.leaf 98)) (BTree.node (BTree.leaf 99) (BTree.leaf 100))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 101) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 132)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 133) (BTree.leaf 134)) (BTree.node (BTree.leaf 135) (BTree.leaf 136))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 167) (BTree.leaf 168))) (BTree.node (BTree.node (BTree.leaf 169) (BTree.leaf 170)) (BTree.node (BTree.leaf 171) (BTree.leaf 490))))))))))
  (BTree.node
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 202)) (BTree.node (BTree.leaf 203) (BTree.leaf 204))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 205) (BTree.leaf 206)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 237) (BTree.leaf 238)) (BTree.node (BTree.leaf 239) (BTree.leaf 240))) (BTree.node (BTree.node (BTree.leaf 241) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 272))) (BTree.node (BTree.node (BTree.leaf 273) (BTree.leaf 274)) (BTree.node (BTree.leaf 275) (BTree.leaf 276))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 307) (BTree.leaf 308))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 309) (BTree.leaf 310)) (BTree.node (BTree.leaf 311) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 342)) (BTree.node (BTree.leaf 343) (BTree.leaf 344))) (BTree.node (BTree.node (BTree.leaf 345) (BTree.leaf 346)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 377) (BTree.leaf 378)) (BTree.node (BTree.leaf 379) (BTree.leaf 380)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 381) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 412))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 413) (BTree.leaf 414)) (BTree.node (BTree.leaf 415) (BTree.leaf 416))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 447) (BTree.leaf 448))) (BTree.node (BTree.node (BTree.leaf 449) (BTree.leaf 450)) (BTree.node (BTree.leaf 451) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 482)) (BTree.node (BTree.leaf 483) (BTree.leaf 484))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 485) (BTree.leaf 486)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 32) (BTree.leaf 33)) (BTree.node (BTree.leaf 34) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 67))) (BTree.node (BTree.node (BTree.leaf 68) (BTree.leaf 69)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 102) (BTree.leaf 103))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 104) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 137)) (BTree.node (BTree.leaf 138) (BTree.leaf 139))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 172) (BTree.leaf 173)) (BTree.node (BTree.leaf 174) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 207))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 208) (BTree.leaf 209)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 242) (BTree.leaf 243))) (BTree.node (BTree.node (BTree.leaf 244) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 277)) (BTree.node (BTree.leaf 278) (BTree.leaf 279))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 312) (BTree.leaf 313)) (BTree.node (BTree.leaf 314) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 347))) (BTree.node (BTree.node (BTree.leaf 348) (BTree.leaf 349)) (BTree.node (BTree.leaf 490) (BTree.leaf 490)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 382) (BTree.leaf 383))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 384) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 417)) (BTree.node (BTree.leaf 418) (BTree.leaf 419))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 452) (BTree.leaf 453)) (BTree.node (BTree.leaf 454) (BTree.leaf 490)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 487))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 488) (BTree.leaf 489)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490)))))))))
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 490)) (BTree.node (BTree.leaf 490) (BTree.leaf 490))))))))))
private theorem colAtTree_depth : colAtTree.isDepth 10 = true := by rfl
private theorem colsTree_eq_cols_chk : (List.range 490).all (fun j =>
  let c1 := BTree.get 9 colsTree j ⟨0,0,0,Nat.zero_le 13⟩
  let c2 := colsList.getD j ⟨0,0,0,Nat.zero_le 13⟩
  Nat.beq c1.u c2.u && Nat.beq c1.v c2.v && Nat.beq c1.s c2.s) = true := by decide +kernel
private theorem colAt_chk : (List.range 5).all (fun q =>
  (List.range 14).all (fun s =>
  (List.range 11).all (fun ui =>
    let j := BTree.get 10 colAtTree (liftIdx q s ui) 490
    if j < 490 then
      let c := BTree.get 9 colsTree j ⟨0,0,0,Nat.zero_le 13⟩
      Nat.beq c.s s && Nat.beq c.v (2 * q) && Nat.beq c.u (2 * ui)
    else decide (20 < 2 * ui + 4 * q)))) = true := by decide +kernel

def checkZGridFast (zTree zGrid : BTree ℕ) : Bool :=
  (List.range 5).all fun q =>
  (List.range 14).all fun s =>
  (List.range 11).all fun ui =>
    let idx := liftIdx q s ui
    let j := BTree.get 10 colAtTree idx 490
    let expected := if j < 490 then BTree.get 9 zTree j 0 % 1009 else 0
    Nat.beq (BTree.get 10 zGrid idx 0 % 1009) expected

def checkBernLiftFromZGrid (zGrid cTree : BTree ℕ) : Bool :=
  (List.range 5).all fun t =>
  (List.range 14).all fun s =>
  (List.range 11).all fun ui =>
    let lhs := BTree.get 10 cTree (liftIdx t s ui) 0 % 1009
    let rhs := ((List.range 5).map fun q => b5Mod t q * BTree.get 10 zGrid (liftIdx q s ui) 0).sum % 1009
    Nat.beq lhs rhs

theorem bernLift_eq_of_zGrid (zTree zGrid cTree : BTree ℕ)
    (hzD : zTree.isDepth 9 = true) (hcD : cTree.isDepth 10 = true)
    (hzg : checkZGridFast zTree zGrid = true)
    (hbl : checkBernLiftFromZGrid zGrid cTree = true) :
    ∀ idx : Fin 770, bernLift cols (fun j => ((zTree.toList.take 490).getD j.val 0 : ZMod 1009)) idx = ((cTree.toList.take 770).getD idx.val 0 : ZMod 1009) := by
  intro idx
  let x : Fin 490 → ZMod 1009 := fun j => ((zTree.toList.take 490).getD j.val 0 : ZMod 1009)
  let t := idx.val / 154
  let s := (idx.val % 154) / 11
  let ui := (idx.val % 154) % 11
  have ht : t < 5 := by omega
  have hs : s < 14 := by omega
  have hui : ui < 11 := by omega
  have hidx_eq : idx.val = liftIdx t s ui := by dsimp only [liftIdx]; omega
  rw [← BTree.get_eq_take_getD 10 cTree hcD 770 idx.val idx.isLt (by omega) 0, hidx_eq]
  have hbl_row := Nat.beq_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hbl t (List.mem_range.mpr ht)) s (List.mem_range.mpr hs)) ui (List.mem_range.mpr hui))
  have hcast_eq : ((BTree.get 10 cTree (liftIdx t s ui) 0 : ℕ) : ZMod 1009) =
      ∑ q : Fin 5, (b5Mod t q.val : ZMod 1009) * ((BTree.get 10 zGrid (liftIdx q.val s ui) 0 : ℕ) : ZMod 1009) := by
    have h1 : ((BTree.get 10 cTree (liftIdx t s ui) 0 % 1009 : ℕ) : ZMod 1009) =
        ((((List.range 5).map fun q => b5Mod t q * BTree.get 10 zGrid (liftIdx q s ui) 0).sum % 1009 : ℕ) : ZMod 1009) := congrArg _ hbl_row
    simp only [ZMod.natCast_mod] at h1
    rw [h1, show List.range 5 = (List.finRange 5).map Fin.val by simp, List.map_map, Nat.cast_list_sum, List.map_map, ← Fin.sum_univ_def]
    apply Finset.sum_congr rfl; intro q _; simp [Function.comp]
  rw [hcast_eq]
  have hz_eq : ∀ q : Fin 5, ((BTree.get 10 zGrid (liftIdx q.val s ui) 0 : ℕ) : ZMod 1009) =
      ∑ j : Fin 490, if (cols j).s = s ∧ (cols j).v = 2 * q.val ∧ (cols j).u = 2 * ui then x j else 0 := by
    intro q; have hq := q.isLt
    have hzrow := Nat.beq_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hzg q.val (List.mem_range.mpr hq)) s (List.mem_range.mpr hs)) ui (List.mem_range.mpr hui))
    have hcat := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp colAt_chk q.val (List.mem_range.mpr hq)) s (List.mem_range.mpr hs)) ui (List.mem_range.mpr hui)
    have hzcast : ((BTree.get 10 zGrid (liftIdx q.val s ui) 0 : ℕ) : ZMod 1009) = ((if BTree.get 10 colAtTree (liftIdx q.val s ui) 490 < 490 then BTree.get 9 zTree (BTree.get 10 colAtTree (liftIdx q.val s ui) 490) 0 % 1009 else 0 : ℕ) : ZMod 1009) := by
      rw [← ZMod.natCast_mod, hzrow]
    rw [hzcast]
    set jn := BTree.get 10 colAtTree (liftIdx q.val s ui) 490
    by_cases hjn : jn < 490
    · simp only [hjn, ite_true] at hcat ⊢
      simp only [Bool.and_eq_true, Nat.beq_eq] at hcat
      have hceq := List.all_eq_true.mp colsTree_eq_cols_chk jn (List.mem_range.mpr hjn)
      simp only [Bool.and_eq_true, Nat.beq_eq] at hceq
      let j0 : Fin 490 := ⟨jn, hjn⟩
      have hj0s : (cols j0).s = s := by change (colsList.getD jn _).s = s; rw [← hceq.2]; exact hcat.1.1
      have hj0v : (cols j0).v = 2 * q.val := by change (colsList.getD jn _).v = _; rw [← hceq.1.2]; exact hcat.1.2
      have hj0u : (cols j0).u = 2 * ui := by change (colsList.getD jn _).u = _; rw [← hceq.1.1]; exact hcat.2
      have hsum_eq : (∑ j : Fin 490, if (cols j).s = s ∧ (cols j).v = 2 * q.val ∧ (cols j).u = 2 * ui then x j else 0) = x j0 := by
        have ht : ∀ j : Fin 490, (if (cols j).s = s ∧ (cols j).v = 2 * q.val ∧ (cols j).u = 2 * ui then x j else 0) = if j = j0 then x j0 else 0 := by
          intro j; by_cases hj : j = j0
          · subst hj; simp [hj0s, hj0v, hj0u]
          · rw [ite_eq_right hj, ite_eq_right]; intro ⟨h1, h2, h3⟩
            exact hj (cols_eq_of_uvs j j0 (by rw [h3, hj0u]) (by rw [h2, hj0v]) (by rw [h1, hj0s]))
        simp_rw [ht]; rw [Finset.sum_ite_eq' Finset.univ j0, ite_eq_left (Finset.mem_univ _)]
      rw [hsum_eq, ZMod.natCast_mod]
      exact congrArg Nat.cast (BTree.get_eq_take_getD 9 zTree hzD 490 jn hjn (by omega) 0)
    · simp only [hjn, ite_false] at hcat ⊢
      have hgt : 20 < 2 * ui + 4 * q.val := of_decide_eq_true hcat
      rw [Nat.cast_zero]; symm; apply Finset.sum_eq_zero; intro j _
      rw [ite_eq_right]; intro ⟨_, hv, hu⟩; have := cols_uv_le j; omega
  simp_rw [hz_eq, Finset.mul_sum]; rw [Finset.sum_comm]
  unfold bernLift; dsimp only
  apply Finset.sum_congr rfl; intro j _
  have hpar := cols_par j
  let qj : Fin 5 := ⟨(cols j).v / 2, by omega⟩
  have hqv : 2 * qj.val = (cols j).v := by dsimp [qj]; omega
  have hterm : ∀ q : Fin 5, (b5Mod t q.val : ZMod 1009) * (if (cols j).s = s ∧ (cols j).v = 2 * q.val ∧ (cols j).u = 2 * ui then x j else 0) = if q = qj then (if (cols j).s = s ∧ (cols j).u = 2 * ui then (b5Mod t qj.val : ZMod 1009) * x j else 0) else 0 := by
    intro q; by_cases hqq : q = qj
    · subst hqq; simp [hqv]
    · have hne : ¬((cols j).s = s ∧ (cols j).v = 2 * q.val ∧ (cols j).u = 2 * ui) := by intro ⟨_, hv, _⟩; apply hqq; apply Fin.ext; omega
      simp [hqq, hne]
  simp_rw [hterm]; rw [Finset.sum_ite_eq' Finset.univ qj, ite_eq_left (Finset.mem_univ _)]

end
end Conjectures.Erdos.P931.IntegerBernsteinK5L3D2
