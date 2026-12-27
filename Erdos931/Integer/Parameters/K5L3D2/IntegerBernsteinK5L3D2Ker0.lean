module
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2KerBase

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerBernsteinK5L3D2
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks IntegerBernsteinChecks
open scoped BigOperators
noncomputable section

local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def zTree0 : BTree ℕ :=
  BTree.node
  (BTree.node
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 816)) (BTree.node (BTree.leaf 763) (BTree.leaf 446))) (BTree.node (BTree.node (BTree.leaf 513) (BTree.leaf 929)) (BTree.node (BTree.leaf 887) (BTree.leaf 361))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 537) (BTree.leaf 913)) (BTree.node (BTree.leaf 871) (BTree.leaf 433))) (BTree.node (BTree.node (BTree.leaf 709) (BTree.leaf 543)) (BTree.node (BTree.leaf 892) (BTree.leaf 614)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 339) (BTree.leaf 818)) (BTree.node (BTree.leaf 96) (BTree.leaf 180))) (BTree.node (BTree.node (BTree.leaf 585) (BTree.leaf 333)) (BTree.node (BTree.leaf 100) (BTree.leaf 82))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 295) (BTree.leaf 474)) (BTree.node (BTree.leaf 418) (BTree.leaf 320))) (BTree.node (BTree.node (BTree.leaf 781) (BTree.leaf 868)) (BTree.node (BTree.leaf 950) (BTree.leaf 464))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 460) (BTree.leaf 489)) (BTree.node (BTree.leaf 99) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 694) (BTree.leaf 195)) (BTree.node (BTree.leaf 984) (BTree.leaf 401))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 410) (BTree.leaf 503)) (BTree.node (BTree.leaf 996) (BTree.leaf 529))) (BTree.node (BTree.node (BTree.leaf 156) (BTree.leaf 682)) (BTree.node (BTree.leaf 30) (BTree.leaf 1002)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 323) (BTree.leaf 678)) (BTree.node (BTree.leaf 400) (BTree.leaf 408))) (BTree.node (BTree.node (BTree.leaf 355) (BTree.leaf 849)) (BTree.node (BTree.leaf 788) (BTree.leaf 75))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 244) (BTree.leaf 779)) (BTree.node (BTree.leaf 679) (BTree.leaf 934))) (BTree.node (BTree.node (BTree.leaf 599) (BTree.leaf 570)) (BTree.node (BTree.leaf 83) (BTree.leaf 91)))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 190) (BTree.leaf 812)) (BTree.node (BTree.leaf 662) (BTree.leaf 384))) (BTree.node (BTree.node (BTree.leaf 170) (BTree.leaf 160)) (BTree.node (BTree.leaf 0) (BTree.leaf 673))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 980) (BTree.leaf 998)) (BTree.node (BTree.leaf 628) (BTree.leaf 970))) (BTree.node (BTree.node (BTree.leaf 523) (BTree.leaf 841)) (BTree.node (BTree.leaf 721) (BTree.leaf 340)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 994) (BTree.leaf 280)) (BTree.node (BTree.leaf 91) (BTree.leaf 300))) (BTree.node (BTree.node (BTree.leaf 958) (BTree.leaf 225)) (BTree.node (BTree.leaf 319) (BTree.leaf 278))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 471) (BTree.leaf 335)) (BTree.node (BTree.leaf 828) (BTree.leaf 422))) (BTree.node (BTree.node (BTree.leaf 443) (BTree.leaf 87)) (BTree.node (BTree.leaf 237) (BTree.leaf 777))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 613) (BTree.leaf 38)) (BTree.node (BTree.leaf 629) (BTree.leaf 141))) (BTree.node (BTree.node (BTree.leaf 231) (BTree.leaf 489)) (BTree.node (BTree.leaf 565) (BTree.leaf 455))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 1007) (BTree.leaf 0)) (BTree.node (BTree.leaf 632) (BTree.leaf 605))) (BTree.node (BTree.node (BTree.leaf 759) (BTree.leaf 91)) (BTree.node (BTree.leaf 674) (BTree.leaf 507)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 430) (BTree.leaf 657)) (BTree.node (BTree.leaf 44) (BTree.leaf 299))) (BTree.node (BTree.node (BTree.leaf 969) (BTree.leaf 34)) (BTree.node (BTree.leaf 865) (BTree.leaf 865))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 253) (BTree.leaf 764)) (BTree.node (BTree.leaf 308) (BTree.leaf 618))) (BTree.node (BTree.node (BTree.leaf 715) (BTree.leaf 875)) (BTree.node (BTree.leaf 734) (BTree.leaf 433))))))))
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 278) (BTree.leaf 636)) (BTree.node (BTree.leaf 365) (BTree.leaf 177))) (BTree.node (BTree.node (BTree.leaf 579) (BTree.leaf 831)) (BTree.node (BTree.leaf 189) (BTree.leaf 842))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 899) (BTree.leaf 621)) (BTree.node (BTree.leaf 375) (BTree.leaf 973))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 226)) (BTree.node (BTree.leaf 582) (BTree.leaf 727)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 379) (BTree.leaf 301)) (BTree.node (BTree.leaf 482) (BTree.leaf 896))) (BTree.node (BTree.node (BTree.leaf 295) (BTree.leaf 805)) (BTree.node (BTree.leaf 489) (BTree.leaf 973))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 617) (BTree.leaf 803)) (BTree.node (BTree.leaf 393) (BTree.leaf 499))) (BTree.node (BTree.node (BTree.leaf 121) (BTree.leaf 196)) (BTree.node (BTree.leaf 210) (BTree.leaf 188))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 382) (BTree.leaf 141)) (BTree.node (BTree.leaf 618) (BTree.leaf 899))) (BTree.node (BTree.node (BTree.leaf 511) (BTree.leaf 771)) (BTree.node (BTree.leaf 470) (BTree.leaf 68))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 442) (BTree.leaf 182)) (BTree.node (BTree.leaf 811) (BTree.leaf 290))) (BTree.node (BTree.node (BTree.leaf 275) (BTree.leaf 863)) (BTree.node (BTree.leaf 456) (BTree.leaf 0)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 36) (BTree.leaf 101)) (BTree.node (BTree.leaf 695) (BTree.leaf 737))) (BTree.node (BTree.node (BTree.leaf 470) (BTree.leaf 315)) (BTree.node (BTree.leaf 585) (BTree.leaf 24))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 698) (BTree.leaf 812)) (BTree.node (BTree.leaf 132) (BTree.leaf 738))) (BTree.node (BTree.node (BTree.leaf 106) (BTree.leaf 382)) (BTree.node (BTree.leaf 571) (BTree.leaf 80)))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 23) (BTree.leaf 238)) (BTree.node (BTree.leaf 732) (BTree.leaf 492))) (BTree.node (BTree.node (BTree.leaf 352) (BTree.leaf 141)) (BTree.node (BTree.leaf 666) (BTree.leaf 269))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 764) (BTree.leaf 217)) (BTree.node (BTree.leaf 486) (BTree.leaf 431))) (BTree.node (BTree.node (BTree.leaf 887) (BTree.leaf 144)) (BTree.node (BTree.leaf 713) (BTree.leaf 161)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 968) (BTree.leaf 377)) (BTree.node (BTree.leaf 0) (BTree.leaf 904))) (BTree.node (BTree.node (BTree.leaf 1006) (BTree.leaf 355)) (BTree.node (BTree.leaf 973) (BTree.leaf 123))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 656) (BTree.leaf 25)) (BTree.node (BTree.leaf 137) (BTree.leaf 69))) (BTree.node (BTree.node (BTree.leaf 746) (BTree.leaf 627)) (BTree.node (BTree.leaf 896) (BTree.leaf 531))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 978) (BTree.leaf 796)) (BTree.node (BTree.leaf 252) (BTree.leaf 68))) (BTree.node (BTree.node (BTree.leaf 631) (BTree.leaf 316)) (BTree.node (BTree.leaf 881) (BTree.leaf 350))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 596) (BTree.leaf 171)) (BTree.node (BTree.leaf 359) (BTree.leaf 866))) (BTree.node (BTree.node (BTree.leaf 373) (BTree.leaf 514)) (BTree.node (BTree.leaf 533) (BTree.leaf 378)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 582) (BTree.leaf 497)) (BTree.node (BTree.leaf 926) (BTree.leaf 678))) (BTree.node (BTree.node (BTree.leaf 489) (BTree.leaf 0)) (BTree.node (BTree.leaf 351) (BTree.leaf 824))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 39) (BTree.leaf 862)) (BTree.node (BTree.leaf 996) (BTree.leaf 828))) (BTree.node (BTree.node (BTree.leaf 805) (BTree.leaf 328)) (BTree.node (BTree.leaf 392) (BTree.leaf 40)))))))))
  (BTree.node
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 793) (BTree.leaf 924)) (BTree.node (BTree.leaf 375) (BTree.leaf 876))) (BTree.node (BTree.node (BTree.leaf 967) (BTree.leaf 233)) (BTree.node (BTree.leaf 516) (BTree.leaf 720))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 214) (BTree.leaf 7)) (BTree.node (BTree.leaf 926) (BTree.leaf 556))) (BTree.node (BTree.node (BTree.leaf 14) (BTree.leaf 147)) (BTree.node (BTree.leaf 446) (BTree.leaf 738)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 37) (BTree.leaf 27)) (BTree.node (BTree.leaf 706) (BTree.leaf 297))) (BTree.node (BTree.node (BTree.leaf 381) (BTree.leaf 309)) (BTree.node (BTree.leaf 641) (BTree.leaf 752))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 474)) (BTree.node (BTree.leaf 107) (BTree.leaf 303))) (BTree.node (BTree.node (BTree.leaf 201) (BTree.leaf 709)) (BTree.node (BTree.leaf 238) (BTree.leaf 685))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 904) (BTree.leaf 259)) (BTree.node (BTree.leaf 165) (BTree.leaf 722))) (BTree.node (BTree.node (BTree.leaf 714) (BTree.leaf 336)) (BTree.node (BTree.leaf 285) (BTree.leaf 606))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 13) (BTree.leaf 584)) (BTree.node (BTree.leaf 128) (BTree.leaf 331))) (BTree.node (BTree.node (BTree.leaf 583) (BTree.leaf 238)) (BTree.node (BTree.leaf 594) (BTree.leaf 1002)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 620) (BTree.leaf 452)) (BTree.node (BTree.leaf 834) (BTree.leaf 456))) (BTree.node (BTree.node (BTree.leaf 57) (BTree.leaf 449)) (BTree.node (BTree.leaf 920) (BTree.leaf 751))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 59) (BTree.leaf 920)) (BTree.node (BTree.leaf 961) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 932) (BTree.leaf 809)) (BTree.node (BTree.leaf 148) (BTree.leaf 692)))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 360) (BTree.leaf 867)) (BTree.node (BTree.leaf 305) (BTree.leaf 227))) (BTree.node (BTree.node (BTree.leaf 626) (BTree.leaf 604)) (BTree.node (BTree.leaf 901) (BTree.leaf 480))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 1005) (BTree.leaf 567)) (BTree.node (BTree.leaf 634) (BTree.leaf 516))) (BTree.node (BTree.node (BTree.leaf 421) (BTree.leaf 255)) (BTree.node (BTree.leaf 103) (BTree.leaf 1007)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 977) (BTree.leaf 274)) (BTree.node (BTree.leaf 524) (BTree.leaf 406))) (BTree.node (BTree.node (BTree.leaf 25) (BTree.leaf 845)) (BTree.node (BTree.leaf 778) (BTree.leaf 139))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 833) (BTree.leaf 603)) (BTree.node (BTree.leaf 423) (BTree.leaf 501))) (BTree.node (BTree.node (BTree.leaf 495) (BTree.leaf 456)) (BTree.node (BTree.leaf 0) (BTree.leaf 580))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 75) (BTree.leaf 100)) (BTree.node (BTree.leaf 602) (BTree.leaf 953))) (BTree.node (BTree.node (BTree.leaf 377) (BTree.leaf 437)) (BTree.node (BTree.leaf 955) (BTree.leaf 379))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 735) (BTree.leaf 474)) (BTree.node (BTree.leaf 75) (BTree.leaf 842))) (BTree.node (BTree.node (BTree.leaf 527) (BTree.leaf 486)) (BTree.node (BTree.leaf 37) (BTree.leaf 897)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 213) (BTree.leaf 584)) (BTree.node (BTree.leaf 890) (BTree.leaf 224))) (BTree.node (BTree.node (BTree.leaf 944) (BTree.leaf 827)) (BTree.node (BTree.leaf 306) (BTree.leaf 342))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 754) (BTree.leaf 349)) (BTree.node (BTree.leaf 926) (BTree.leaf 396))) (BTree.node (BTree.node (BTree.leaf 897) (BTree.leaf 820)) (BTree.node (BTree.leaf 638) (BTree.leaf 819))))))))
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 393) (BTree.leaf 0)) (BTree.node (BTree.leaf 459) (BTree.leaf 334))) (BTree.node (BTree.node (BTree.leaf 585) (BTree.leaf 335)) (BTree.node (BTree.leaf 897) (BTree.leaf 629))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 773) (BTree.leaf 150)) (BTree.node (BTree.leaf 735) (BTree.leaf 454))) (BTree.node (BTree.node (BTree.leaf 464) (BTree.leaf 570)) (BTree.node (BTree.leaf 905) (BTree.leaf 253)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 697) (BTree.leaf 708)) (BTree.node (BTree.leaf 335) (BTree.leaf 198))) (BTree.node (BTree.node (BTree.leaf 738) (BTree.leaf 426)) (BTree.node (BTree.leaf 116) (BTree.leaf 980))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 718) (BTree.leaf 621)) (BTree.node (BTree.leaf 698) (BTree.leaf 537))) (BTree.node (BTree.node (BTree.leaf 709) (BTree.leaf 686)) (BTree.node (BTree.leaf 638) (BTree.leaf 744))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 415) (BTree.leaf 924)) (BTree.node (BTree.leaf 285) (BTree.leaf 520))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 938)) (BTree.node (BTree.leaf 214) (BTree.leaf 63))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 974) (BTree.leaf 377)) (BTree.node (BTree.leaf 178) (BTree.leaf 503))) (BTree.node (BTree.node (BTree.leaf 730) (BTree.leaf 714)) (BTree.node (BTree.leaf 256) (BTree.leaf 617)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 583) (BTree.leaf 132)) (BTree.node (BTree.leaf 564) (BTree.leaf 412))) (BTree.node (BTree.node (BTree.leaf 563) (BTree.leaf 489)) (BTree.node (BTree.leaf 679) (BTree.leaf 961))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 698) (BTree.leaf 267)) (BTree.node (BTree.leaf 646) (BTree.leaf 651))) (BTree.node (BTree.node (BTree.leaf 883) (BTree.leaf 418)) (BTree.node (BTree.leaf 606) (BTree.leaf 229)))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 342) (BTree.leaf 642)) (BTree.node (BTree.leaf 451) (BTree.leaf 668))) (BTree.node (BTree.node (BTree.leaf 662) (BTree.leaf 135)) (BTree.node (BTree.leaf 689) (BTree.leaf 0))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 832) (BTree.leaf 711)) (BTree.node (BTree.leaf 190) (BTree.leaf 748))) (BTree.node (BTree.node (BTree.leaf 940) (BTree.leaf 839)) (BTree.node (BTree.leaf 805) (BTree.leaf 614)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 78) (BTree.leaf 1)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))))))
private theorem zTree0_depth : zTree0.isDepth 9 = true := by rfl
def kernel0List : List Nat := zTree0.toList.take 490
theorem kernel0List_len : kernel0List.length = 490 := by simp [kernel0List, BTree.toList_length 9 zTree0 zTree0_depth]
def kernel0 : Fin 490 → ZMod 1009 := fun i => (kernel0List.getD i.val 0 : ZMod 1009)
def zGrid0 : BTree ℕ :=
  BTree.node
  (BTree.node
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 816)) (BTree.node (BTree.leaf 763) (BTree.leaf 446))) (BTree.node (BTree.node (BTree.leaf 513) (BTree.leaf 929)) (BTree.node (BTree.leaf 887) (BTree.leaf 361))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 537) (BTree.leaf 913)) (BTree.node (BTree.leaf 871) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 694) (BTree.leaf 195)) (BTree.node (BTree.leaf 984) (BTree.leaf 401)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 410) (BTree.leaf 503)) (BTree.node (BTree.leaf 996) (BTree.leaf 529))) (BTree.node (BTree.node (BTree.leaf 156) (BTree.leaf 682)) (BTree.node (BTree.leaf 0) (BTree.leaf 673))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 980) (BTree.leaf 998)) (BTree.node (BTree.leaf 628) (BTree.leaf 970))) (BTree.node (BTree.node (BTree.leaf 523) (BTree.leaf 841)) (BTree.node (BTree.leaf 721) (BTree.leaf 340))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 994) (BTree.leaf 0)) (BTree.node (BTree.leaf 632) (BTree.leaf 605))) (BTree.node (BTree.node (BTree.leaf 759) (BTree.leaf 91)) (BTree.node (BTree.leaf 674) (BTree.leaf 507))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 430) (BTree.leaf 657)) (BTree.node (BTree.leaf 44) (BTree.leaf 299))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 226)) (BTree.node (BTree.leaf 582) (BTree.leaf 727)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 379) (BTree.leaf 301)) (BTree.node (BTree.leaf 482) (BTree.leaf 896))) (BTree.node (BTree.node (BTree.leaf 295) (BTree.leaf 805)) (BTree.node (BTree.leaf 489) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 36) (BTree.leaf 101)) (BTree.node (BTree.leaf 695) (BTree.leaf 737))) (BTree.node (BTree.node (BTree.leaf 470) (BTree.leaf 315)) (BTree.node (BTree.leaf 585) (BTree.leaf 24)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 698) (BTree.leaf 812)) (BTree.node (BTree.leaf 0) (BTree.leaf 904))) (BTree.node (BTree.node (BTree.leaf 1006) (BTree.leaf 355)) (BTree.node (BTree.leaf 973) (BTree.leaf 123))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 656) (BTree.leaf 25)) (BTree.node (BTree.leaf 137) (BTree.leaf 69))) (BTree.node (BTree.node (BTree.leaf 746) (BTree.leaf 0)) (BTree.node (BTree.leaf 351) (BTree.leaf 824)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 39) (BTree.leaf 862)) (BTree.node (BTree.leaf 996) (BTree.leaf 828))) (BTree.node (BTree.node (BTree.leaf 805) (BTree.leaf 328)) (BTree.node (BTree.leaf 392) (BTree.leaf 40))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 474)) (BTree.node (BTree.leaf 107) (BTree.leaf 303))) (BTree.node (BTree.node (BTree.leaf 201) (BTree.leaf 709)) (BTree.node (BTree.leaf 238) (BTree.leaf 685))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 904) (BTree.leaf 259)) (BTree.node (BTree.leaf 165) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 932) (BTree.leaf 809)) (BTree.node (BTree.leaf 148) (BTree.leaf 692))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 360) (BTree.leaf 867)) (BTree.node (BTree.leaf 305) (BTree.leaf 227))) (BTree.node (BTree.node (BTree.leaf 626) (BTree.leaf 604)) (BTree.node (BTree.leaf 0) (BTree.leaf 580)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 75) (BTree.leaf 100)) (BTree.node (BTree.leaf 602) (BTree.leaf 953))) (BTree.node (BTree.node (BTree.leaf 377) (BTree.leaf 437)) (BTree.node (BTree.leaf 955) (BTree.leaf 379))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 735) (BTree.leaf 0)) (BTree.node (BTree.leaf 459) (BTree.leaf 334))) (BTree.node (BTree.node (BTree.leaf 585) (BTree.leaf 335)) (BTree.node (BTree.leaf 897) (BTree.leaf 629))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 773) (BTree.leaf 150)) (BTree.node (BTree.leaf 735) (BTree.leaf 454))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 938)) (BTree.node (BTree.leaf 214) (BTree.leaf 63))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 974) (BTree.leaf 377)) (BTree.node (BTree.leaf 178) (BTree.leaf 503))) (BTree.node (BTree.node (BTree.leaf 730) (BTree.leaf 714)) (BTree.node (BTree.leaf 256) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 832) (BTree.leaf 711)) (BTree.node (BTree.leaf 190) (BTree.leaf 748))) (BTree.node (BTree.node (BTree.leaf 940) (BTree.leaf 839)) (BTree.node (BTree.leaf 805) (BTree.leaf 614))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 78) (BTree.leaf 1)) (BTree.node (BTree.leaf 433) (BTree.leaf 709))) (BTree.node (BTree.node (BTree.leaf 543) (BTree.leaf 892)) (BTree.node (BTree.leaf 614) (BTree.leaf 339))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 818) (BTree.leaf 96)) (BTree.node (BTree.leaf 180) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 30)) (BTree.node (BTree.leaf 1002) (BTree.leaf 323))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 678) (BTree.leaf 400)) (BTree.node (BTree.leaf 408) (BTree.leaf 355))) (BTree.node (BTree.node (BTree.leaf 849) (BTree.leaf 788)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 280) (BTree.leaf 91)) (BTree.node (BTree.leaf 300) (BTree.leaf 958))) (BTree.node (BTree.node (BTree.leaf 225) (BTree.leaf 319)) (BTree.node (BTree.leaf 278) (BTree.leaf 471))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 335) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 969))) (BTree.node (BTree.node (BTree.leaf 34) (BTree.leaf 865)) (BTree.node (BTree.leaf 865) (BTree.leaf 253)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 764) (BTree.leaf 308)) (BTree.node (BTree.leaf 618) (BTree.leaf 715))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 973) (BTree.leaf 617))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 803) (BTree.leaf 393)) (BTree.node (BTree.leaf 499) (BTree.leaf 121))) (BTree.node (BTree.node (BTree.leaf 196) (BTree.leaf 210)) (BTree.node (BTree.leaf 188) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 132)) (BTree.node (BTree.leaf 738) (BTree.leaf 106))) (BTree.node (BTree.node (BTree.leaf 382) (BTree.leaf 571)) (BTree.node (BTree.leaf 80) (BTree.leaf 23))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 238) (BTree.leaf 732)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 627) (BTree.leaf 896)) (BTree.node (BTree.leaf 531) (BTree.leaf 978))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 796) (BTree.leaf 252)) (BTree.node (BTree.leaf 68) (BTree.leaf 631))) (BTree.node (BTree.node (BTree.leaf 316) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 793))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 924) (BTree.leaf 375)) (BTree.node (BTree.leaf 876) (BTree.leaf 967))) (BTree.node (BTree.node (BTree.leaf 233) (BTree.leaf 516)) (BTree.node (BTree.leaf 720) (BTree.leaf 214)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 722) (BTree.leaf 714))) (BTree.node (BTree.node (BTree.leaf 336) (BTree.leaf 285)) (BTree.node (BTree.leaf 606) (BTree.leaf 13))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 584) (BTree.leaf 128)) (BTree.node (BTree.leaf 331) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 901)) (BTree.node (BTree.leaf 480) (BTree.leaf 1005)))))))))
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 567) (BTree.leaf 634)) (BTree.node (BTree.leaf 516) (BTree.leaf 421))) (BTree.node (BTree.node (BTree.leaf 255) (BTree.leaf 103)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 474) (BTree.leaf 75)) (BTree.node (BTree.leaf 842) (BTree.leaf 527))) (BTree.node (BTree.node (BTree.leaf 486) (BTree.leaf 37)) (BTree.node (BTree.leaf 897) (BTree.leaf 213)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 584) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 464))) (BTree.node (BTree.node (BTree.leaf 570) (BTree.leaf 905)) (BTree.node (BTree.leaf 253) (BTree.leaf 697))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 708) (BTree.leaf 335)) (BTree.node (BTree.leaf 198) (BTree.leaf 738))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 617) (BTree.leaf 583))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 132) (BTree.leaf 564)) (BTree.node (BTree.leaf 412) (BTree.leaf 563))) (BTree.node (BTree.node (BTree.leaf 489) (BTree.leaf 679)) (BTree.node (BTree.leaf 961) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 585) (BTree.leaf 333)) (BTree.node (BTree.leaf 100) (BTree.leaf 82))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 295) (BTree.leaf 474)) (BTree.node (BTree.leaf 418) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 75)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 244) (BTree.leaf 779)) (BTree.node (BTree.leaf 679) (BTree.leaf 934))) (BTree.node (BTree.node (BTree.leaf 599) (BTree.leaf 570)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 828) (BTree.leaf 422))) (BTree.node (BTree.node (BTree.leaf 443) (BTree.leaf 87)) (BTree.node (BTree.leaf 237) (BTree.leaf 777)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 613) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 875)) (BTree.node (BTree.leaf 734) (BTree.leaf 433))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 278) (BTree.leaf 636)) (BTree.node (BTree.leaf 365) (BTree.leaf 177))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 382) (BTree.leaf 141)) (BTree.node (BTree.leaf 618) (BTree.leaf 899))) (BTree.node (BTree.node (BTree.leaf 511) (BTree.leaf 771)) (BTree.node (BTree.leaf 470) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 492))) (BTree.node (BTree.node (BTree.leaf 352) (BTree.leaf 141)) (BTree.node (BTree.leaf 666) (BTree.leaf 269)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 764) (BTree.leaf 217)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 881) (BTree.leaf 350))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 596) (BTree.leaf 171)) (BTree.node (BTree.leaf 359) (BTree.leaf 866))) (BTree.node (BTree.node (BTree.leaf 373) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 7)) (BTree.node (BTree.leaf 926) (BTree.leaf 556))) (BTree.node (BTree.node (BTree.leaf 14) (BTree.leaf 147)) (BTree.node (BTree.leaf 446) (BTree.leaf 738))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 583) (BTree.leaf 238)) (BTree.node (BTree.leaf 594) (BTree.leaf 1002)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 620) (BTree.leaf 452)) (BTree.node (BTree.leaf 834) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 1007))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 977) (BTree.leaf 274)) (BTree.node (BTree.leaf 524) (BTree.leaf 406))) (BTree.node (BTree.node (BTree.leaf 25) (BTree.leaf 845)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 890) (BTree.leaf 224))) (BTree.node (BTree.node (BTree.leaf 944) (BTree.leaf 827)) (BTree.node (BTree.leaf 306) (BTree.leaf 342))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 754) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 426)) (BTree.node (BTree.leaf 116) (BTree.leaf 980)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 718) (BTree.leaf 621)) (BTree.node (BTree.leaf 698) (BTree.leaf 537))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 698) (BTree.leaf 267)) (BTree.node (BTree.leaf 646) (BTree.leaf 651))) (BTree.node (BTree.node (BTree.leaf 883) (BTree.leaf 418)) (BTree.node (BTree.leaf 606) (BTree.leaf 0)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 320) (BTree.leaf 781)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 868) (BTree.leaf 950)) (BTree.node (BTree.leaf 464) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 83)) (BTree.node (BTree.leaf 91) (BTree.leaf 190))) (BTree.node (BTree.node (BTree.leaf 812) (BTree.leaf 662)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 38) (BTree.leaf 629)) (BTree.node (BTree.leaf 141) (BTree.leaf 231))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 489) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 579)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 831) (BTree.leaf 189)) (BTree.node (BTree.leaf 842) (BTree.leaf 899))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 68) (BTree.leaf 442))) (BTree.node (BTree.node (BTree.leaf 182) (BTree.leaf 811)) (BTree.node (BTree.leaf 290) (BTree.leaf 0))))))))))
  (BTree.node
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 486)) (BTree.node (BTree.leaf 431) (BTree.leaf 887))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 144) (BTree.leaf 713)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 514) (BTree.leaf 533)) (BTree.node (BTree.leaf 378) (BTree.leaf 582))) (BTree.node (BTree.node (BTree.leaf 497) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 37))) (BTree.node (BTree.node (BTree.leaf 27) (BTree.leaf 706)) (BTree.node (BTree.leaf 297) (BTree.leaf 381))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 456) (BTree.leaf 57))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 449) (BTree.leaf 920)) (BTree.node (BTree.leaf 751) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 778)) (BTree.node (BTree.leaf 139) (BTree.leaf 833))) (BTree.node (BTree.node (BTree.leaf 603) (BTree.leaf 423)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 349) (BTree.leaf 926)) (BTree.node (BTree.leaf 396) (BTree.leaf 897)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 820) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 709))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 686) (BTree.leaf 638)) (BTree.node (BTree.leaf 744) (BTree.leaf 415))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 229) (BTree.leaf 342))) (BTree.node (BTree.node (BTree.leaf 642) (BTree.leaf 451)) (BTree.node (BTree.leaf 668) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 460) (BTree.leaf 489)) (BTree.node (BTree.leaf 99) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 384))) (BTree.node (BTree.node (BTree.leaf 170) (BTree.leaf 160)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 565) (BTree.leaf 455))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 1007) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 621)) (BTree.node (BTree.leaf 375) (BTree.leaf 973))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 275) (BTree.leaf 863)) (BTree.node (BTree.leaf 456) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 161))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 968) (BTree.leaf 377)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 926) (BTree.leaf 678))) (BTree.node (BTree.node (BTree.leaf 489) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 309)) (BTree.node (BTree.leaf 641) (BTree.leaf 752))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 59) (BTree.leaf 920)) (BTree.node (BTree.leaf 961) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 501))) (BTree.node (BTree.node (BTree.leaf 495) (BTree.leaf 456)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 638) (BTree.leaf 819))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 393) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 924)) (BTree.node (BTree.leaf 285) (BTree.leaf 520))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 662) (BTree.leaf 135)) (BTree.node (BTree.leaf 689) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))))))
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))))))
def cTree0 : BTree ℕ :=
  BTree.node
  (BTree.node
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 816)) (BTree.node (BTree.leaf 763) (BTree.leaf 446))) (BTree.node (BTree.node (BTree.leaf 513) (BTree.leaf 929)) (BTree.node (BTree.leaf 887) (BTree.leaf 361))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 537) (BTree.leaf 913)) (BTree.node (BTree.leaf 871) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 694) (BTree.leaf 195)) (BTree.node (BTree.leaf 984) (BTree.leaf 401)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 410) (BTree.leaf 503)) (BTree.node (BTree.leaf 996) (BTree.leaf 529))) (BTree.node (BTree.node (BTree.leaf 156) (BTree.leaf 682)) (BTree.node (BTree.leaf 0) (BTree.leaf 673))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 980) (BTree.leaf 998)) (BTree.node (BTree.leaf 628) (BTree.leaf 970))) (BTree.node (BTree.node (BTree.leaf 523) (BTree.leaf 841)) (BTree.node (BTree.leaf 721) (BTree.leaf 340))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 994) (BTree.leaf 0)) (BTree.node (BTree.leaf 632) (BTree.leaf 605))) (BTree.node (BTree.node (BTree.leaf 759) (BTree.leaf 91)) (BTree.node (BTree.leaf 674) (BTree.leaf 507))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 430) (BTree.leaf 657)) (BTree.node (BTree.leaf 44) (BTree.leaf 299))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 226)) (BTree.node (BTree.leaf 582) (BTree.leaf 727)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 379) (BTree.leaf 301)) (BTree.node (BTree.leaf 482) (BTree.leaf 896))) (BTree.node (BTree.node (BTree.leaf 295) (BTree.leaf 805)) (BTree.node (BTree.leaf 489) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 36) (BTree.leaf 101)) (BTree.node (BTree.leaf 695) (BTree.leaf 737))) (BTree.node (BTree.node (BTree.leaf 470) (BTree.leaf 315)) (BTree.node (BTree.leaf 585) (BTree.leaf 24)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 698) (BTree.leaf 812)) (BTree.node (BTree.leaf 0) (BTree.leaf 904))) (BTree.node (BTree.node (BTree.leaf 1006) (BTree.leaf 355)) (BTree.node (BTree.leaf 973) (BTree.leaf 123))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 656) (BTree.leaf 25)) (BTree.node (BTree.leaf 137) (BTree.leaf 69))) (BTree.node (BTree.node (BTree.leaf 746) (BTree.leaf 0)) (BTree.node (BTree.leaf 351) (BTree.leaf 824)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 39) (BTree.leaf 862)) (BTree.node (BTree.leaf 996) (BTree.leaf 828))) (BTree.node (BTree.node (BTree.leaf 805) (BTree.leaf 328)) (BTree.node (BTree.leaf 392) (BTree.leaf 40))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 474)) (BTree.node (BTree.leaf 107) (BTree.leaf 303))) (BTree.node (BTree.node (BTree.leaf 201) (BTree.leaf 709)) (BTree.node (BTree.leaf 238) (BTree.leaf 685))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 904) (BTree.leaf 259)) (BTree.node (BTree.leaf 165) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 932) (BTree.leaf 809)) (BTree.node (BTree.leaf 148) (BTree.leaf 692))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 360) (BTree.leaf 867)) (BTree.node (BTree.leaf 305) (BTree.leaf 227))) (BTree.node (BTree.node (BTree.leaf 626) (BTree.leaf 604)) (BTree.node (BTree.leaf 0) (BTree.leaf 580)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 75) (BTree.leaf 100)) (BTree.node (BTree.leaf 602) (BTree.leaf 953))) (BTree.node (BTree.node (BTree.leaf 377) (BTree.leaf 437)) (BTree.node (BTree.leaf 955) (BTree.leaf 379))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 735) (BTree.leaf 0)) (BTree.node (BTree.leaf 459) (BTree.leaf 334))) (BTree.node (BTree.node (BTree.leaf 585) (BTree.leaf 335)) (BTree.node (BTree.leaf 897) (BTree.leaf 629))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 773) (BTree.leaf 150)) (BTree.node (BTree.leaf 735) (BTree.leaf 454))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 938)) (BTree.node (BTree.leaf 214) (BTree.leaf 63))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 974) (BTree.leaf 377)) (BTree.node (BTree.leaf 178) (BTree.leaf 503))) (BTree.node (BTree.node (BTree.leaf 730) (BTree.leaf 714)) (BTree.node (BTree.leaf 256) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 832) (BTree.leaf 711)) (BTree.node (BTree.leaf 190) (BTree.leaf 748))) (BTree.node (BTree.node (BTree.leaf 940) (BTree.leaf 839)) (BTree.node (BTree.leaf 805) (BTree.leaf 614))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 78) (BTree.leaf 1)) (BTree.node (BTree.leaf 723) (BTree.leaf 46))) (BTree.node (BTree.node (BTree.leaf 179) (BTree.leaf 307)) (BTree.node (BTree.leaf 472) (BTree.leaf 27))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 766) (BTree.leaf 819)) (BTree.node (BTree.leaf 850) (BTree.leaf 625))) (BTree.node (BTree.node (BTree.leaf 457) (BTree.leaf 120)) (BTree.node (BTree.leaf 730) (BTree.leaf 54))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 594) (BTree.leaf 177)) (BTree.node (BTree.leaf 245) (BTree.leaf 405))) (BTree.node (BTree.node (BTree.leaf 317) (BTree.leaf 223)) (BTree.node (BTree.leaf 624) (BTree.leaf 710)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 111) (BTree.leaf 29)) (BTree.node (BTree.leaf 75) (BTree.leaf 761))) (BTree.node (BTree.node (BTree.leaf 385) (BTree.leaf 111)) (BTree.node (BTree.leaf 177) (BTree.leaf 203))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 188) (BTree.leaf 351)) (BTree.node (BTree.leaf 949) (BTree.leaf 849))) (BTree.node (BTree.node (BTree.leaf 646) (BTree.leaf 835)) (BTree.node (BTree.leaf 442) (BTree.leaf 367)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 707) (BTree.leaf 233)) (BTree.node (BTree.leaf 156) (BTree.leaf 443))) (BTree.node (BTree.node (BTree.leaf 176) (BTree.leaf 187)) (BTree.node (BTree.leaf 865) (BTree.leaf 345))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 495) (BTree.leaf 444)) (BTree.node (BTree.leaf 485) (BTree.leaf 679))) (BTree.node (BTree.node (BTree.leaf 694) (BTree.leaf 388)) (BTree.node (BTree.leaf 923) (BTree.leaf 193)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 947) (BTree.leaf 528)) (BTree.node (BTree.leaf 69) (BTree.leaf 828))) (BTree.node (BTree.node (BTree.leaf 272) (BTree.leaf 187)) (BTree.node (BTree.leaf 182) (BTree.leaf 343))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 265) (BTree.leaf 1006)) (BTree.node (BTree.leaf 774) (BTree.leaf 221))) (BTree.node (BTree.node (BTree.leaf 490) (BTree.leaf 137)) (BTree.node (BTree.leaf 94) (BTree.leaf 287))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 13) (BTree.leaf 491)) (BTree.node (BTree.leaf 878) (BTree.leaf 606))) (BTree.node (BTree.node (BTree.leaf 803) (BTree.leaf 276)) (BTree.node (BTree.leaf 966) (BTree.leaf 145))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 55) (BTree.leaf 760)) (BTree.node (BTree.leaf 633) (BTree.leaf 253))) (BTree.node (BTree.node (BTree.leaf 880) (BTree.leaf 331)) (BTree.node (BTree.leaf 46) (BTree.leaf 150)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 559) (BTree.leaf 160)) (BTree.node (BTree.leaf 870) (BTree.leaf 716))) (BTree.node (BTree.node (BTree.leaf 763) (BTree.leaf 334)) (BTree.node (BTree.leaf 201) (BTree.leaf 870))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 261) (BTree.leaf 225)) (BTree.node (BTree.leaf 904) (BTree.leaf 27))) (BTree.node (BTree.node (BTree.leaf 660) (BTree.leaf 577)) (BTree.node (BTree.leaf 603) (BTree.leaf 193)))))))))
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 842) (BTree.leaf 259)) (BTree.node (BTree.leaf 477) (BTree.leaf 107))) (BTree.node (BTree.node (BTree.leaf 222) (BTree.leaf 311)) (BTree.node (BTree.leaf 486) (BTree.leaf 398))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 887) (BTree.leaf 602)) (BTree.node (BTree.leaf 641) (BTree.leaf 490))) (BTree.node (BTree.node (BTree.leaf 316) (BTree.leaf 933)) (BTree.node (BTree.leaf 51) (BTree.leaf 582)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 102) (BTree.leaf 507)) (BTree.node (BTree.leaf 922) (BTree.leaf 847))) (BTree.node (BTree.node (BTree.leaf 80) (BTree.leaf 920)) (BTree.node (BTree.leaf 325) (BTree.leaf 92))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 366) (BTree.leaf 829)) (BTree.node (BTree.leaf 857) (BTree.leaf 525))) (BTree.node (BTree.node (BTree.leaf 922) (BTree.leaf 807)) (BTree.node (BTree.leaf 450) (BTree.leaf 30))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 375) (BTree.leaf 490)) (BTree.node (BTree.leaf 499) (BTree.leaf 733))) (BTree.node (BTree.node (BTree.leaf 650) (BTree.leaf 692)) (BTree.node (BTree.leaf 710) (BTree.leaf 838))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 15) (BTree.leaf 0)) (BTree.node (BTree.leaf 301) (BTree.leaf 826))) (BTree.node (BTree.node (BTree.leaf 760) (BTree.leaf 974)) (BTree.node (BTree.leaf 733) (BTree.leaf 329)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 193) (BTree.leaf 438)) (BTree.node (BTree.leaf 312) (BTree.leaf 4))) (BTree.node (BTree.node (BTree.leaf 430) (BTree.leaf 570)) (BTree.node (BTree.leaf 586) (BTree.leaf 566))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 31) (BTree.leaf 73)) (BTree.node (BTree.leaf 637) (BTree.leaf 291))) (BTree.node (BTree.node (BTree.leaf 337) (BTree.leaf 433)) (BTree.node (BTree.leaf 181) (BTree.leaf 551)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 921) (BTree.leaf 357)) (BTree.node (BTree.leaf 688) (BTree.leaf 961))) (BTree.node (BTree.node (BTree.leaf 796) (BTree.leaf 254)) (BTree.node (BTree.leaf 20) (BTree.leaf 522))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 936) (BTree.leaf 56)) (BTree.node (BTree.leaf 464) (BTree.leaf 783))) (BTree.node (BTree.node (BTree.leaf 424) (BTree.leaf 714)) (BTree.node (BTree.leaf 170) (BTree.leaf 891)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 138) (BTree.leaf 608)) (BTree.node (BTree.leaf 274) (BTree.leaf 22))) (BTree.node (BTree.node (BTree.leaf 919) (BTree.leaf 403)) (BTree.node (BTree.leaf 809) (BTree.leaf 758))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 211) (BTree.leaf 641)) (BTree.node (BTree.leaf 890) (BTree.leaf 489))) (BTree.node (BTree.node (BTree.leaf 915) (BTree.leaf 414)) (BTree.node (BTree.leaf 264) (BTree.leaf 785))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 635) (BTree.leaf 926)) (BTree.node (BTree.leaf 818) (BTree.leaf 255))) (BTree.node (BTree.node (BTree.leaf 294) (BTree.leaf 459)) (BTree.node (BTree.leaf 656) (BTree.leaf 833))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 999) (BTree.leaf 794)) (BTree.node (BTree.leaf 916) (BTree.leaf 375))) (BTree.node (BTree.node (BTree.leaf 578) (BTree.leaf 98)) (BTree.node (BTree.leaf 239) (BTree.leaf 443)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 869) (BTree.leaf 593)) (BTree.node (BTree.leaf 312) (BTree.leaf 856))) (BTree.node (BTree.node (BTree.leaf 152) (BTree.leaf 836)) (BTree.node (BTree.leaf 431) (BTree.leaf 587))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 755) (BTree.leaf 458)) (BTree.node (BTree.leaf 954) (BTree.leaf 465))) (BTree.node (BTree.node (BTree.leaf 630) (BTree.leaf 659)) (BTree.node (BTree.leaf 578) (BTree.leaf 414))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 440) (BTree.leaf 547)) (BTree.node (BTree.leaf 767) (BTree.leaf 178))) (BTree.node (BTree.node (BTree.leaf 880) (BTree.leaf 966)) (BTree.node (BTree.leaf 773) (BTree.leaf 770))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 353) (BTree.leaf 500)) (BTree.node (BTree.leaf 334) (BTree.leaf 240))) (BTree.node (BTree.node (BTree.leaf 839) (BTree.leaf 85)) (BTree.node (BTree.leaf 52) (BTree.leaf 81)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 236) (BTree.leaf 543)) (BTree.node (BTree.leaf 591) (BTree.leaf 601))) (BTree.node (BTree.node (BTree.leaf 315) (BTree.leaf 545)) (BTree.node (BTree.leaf 990) (BTree.leaf 690))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 750) (BTree.leaf 109)) (BTree.node (BTree.leaf 941) (BTree.leaf 94))) (BTree.node (BTree.node (BTree.leaf 680) (BTree.leaf 567)) (BTree.node (BTree.leaf 854) (BTree.leaf 580))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 729) (BTree.leaf 597)) (BTree.node (BTree.leaf 757) (BTree.leaf 901))) (BTree.node (BTree.node (BTree.leaf 433) (BTree.leaf 985)) (BTree.node (BTree.leaf 214) (BTree.leaf 535))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 874) (BTree.leaf 133)) (BTree.node (BTree.leaf 630) (BTree.leaf 256))) (BTree.node (BTree.node (BTree.leaf 374) (BTree.leaf 276)) (BTree.node (BTree.leaf 351) (BTree.leaf 292)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 881) (BTree.leaf 130)) (BTree.node (BTree.leaf 830) (BTree.leaf 242))) (BTree.node (BTree.node (BTree.leaf 960) (BTree.leaf 675)) (BTree.node (BTree.leaf 374) (BTree.leaf 706))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 410) (BTree.leaf 752)) (BTree.node (BTree.leaf 87) (BTree.leaf 409))) (BTree.node (BTree.node (BTree.leaf 700) (BTree.leaf 571)) (BTree.node (BTree.leaf 488) (BTree.leaf 67)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 777) (BTree.leaf 248)) (BTree.node (BTree.leaf 527) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 956) (BTree.leaf 230)) (BTree.node (BTree.leaf 131) (BTree.leaf 452))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 595) (BTree.leaf 998)) (BTree.node (BTree.leaf 794) (BTree.leaf 657))) (BTree.node (BTree.node (BTree.leaf 468) (BTree.leaf 6)) (BTree.node (BTree.leaf 0) (BTree.leaf 773)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 717) (BTree.leaf 237)) (BTree.node (BTree.leaf 124) (BTree.leaf 754))) (BTree.node (BTree.node (BTree.leaf 506) (BTree.leaf 578)) (BTree.node (BTree.leaf 272) (BTree.leaf 625))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 457) (BTree.leaf 0)) (BTree.node (BTree.leaf 180) (BTree.leaf 375))) (BTree.node (BTree.node (BTree.leaf 3) (BTree.leaf 967)) (BTree.node (BTree.leaf 479) (BTree.leaf 296))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 46) (BTree.leaf 473)) (BTree.node (BTree.leaf 624) (BTree.leaf 710))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 31)) (BTree.node (BTree.leaf 450) (BTree.leaf 768))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 705) (BTree.leaf 284)) (BTree.node (BTree.leaf 828) (BTree.leaf 944))) (BTree.node (BTree.node (BTree.leaf 850) (BTree.leaf 351)) (BTree.node (BTree.leaf 949) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 906) (BTree.leaf 410)) (BTree.node (BTree.leaf 525) (BTree.leaf 568))) (BTree.node (BTree.node (BTree.leaf 337) (BTree.leaf 289)) (BTree.node (BTree.leaf 55) (BTree.leaf 109))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 176) (BTree.leaf 187)) (BTree.node (BTree.leaf 0) (BTree.leaf 748))) (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 513)) (BTree.node (BTree.leaf 38) (BTree.leaf 85))))))))))
  (BTree.node
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 149) (BTree.leaf 50)) (BTree.node (BTree.leaf 409) (BTree.leaf 193))) (BTree.node (BTree.node (BTree.leaf 947) (BTree.leaf 0)) (BTree.node (BTree.leaf 425) (BTree.leaf 398))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 559) (BTree.leaf 473)) (BTree.node (BTree.leaf 45) (BTree.leaf 408))) (BTree.node (BTree.node (BTree.leaf 151) (BTree.leaf 808)) (BTree.node (BTree.leaf 774) (BTree.leaf 221)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 149)) (BTree.node (BTree.leaf 183) (BTree.leaf 381))) (BTree.node (BTree.node (BTree.leaf 236) (BTree.leaf 958)) (BTree.node (BTree.leaf 241) (BTree.leaf 609))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 304) (BTree.leaf 276)) (BTree.node (BTree.leaf 966) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 465) (BTree.leaf 142)) (BTree.node (BTree.leaf 863) (BTree.leaf 753))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 872) (BTree.leaf 832)) (BTree.node (BTree.leaf 761) (BTree.leaf 853))) (BTree.node (BTree.node (BTree.leaf 559) (BTree.leaf 160)) (BTree.node (BTree.leaf 0) (BTree.leaf 539))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 745) (BTree.leaf 730)) (BTree.node (BTree.leaf 305) (BTree.leaf 303))) (BTree.node (BTree.node (BTree.leaf 342) (BTree.leaf 240)) (BTree.node (BTree.leaf 525) (BTree.leaf 27)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 660) (BTree.leaf 0)) (BTree.node (BTree.leaf 207) (BTree.leaf 692))) (BTree.node (BTree.node (BTree.leaf 198) (BTree.leaf 999)) (BTree.node (BTree.leaf 360) (BTree.leaf 245))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 244) (BTree.leaf 126)) (BTree.node (BTree.leaf 486) (BTree.leaf 398))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 31)) (BTree.node (BTree.leaf 371) (BTree.leaf 795)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 891) (BTree.leaf 65)) (BTree.node (BTree.leaf 76) (BTree.leaf 268))) (BTree.node (BTree.node (BTree.leaf 738) (BTree.leaf 507)) (BTree.node (BTree.leaf 922) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 797) (BTree.leaf 641)) (BTree.node (BTree.leaf 293) (BTree.leaf 641))) (BTree.node (BTree.node (BTree.leaf 114) (BTree.leaf 513)) (BTree.node (BTree.leaf 423) (BTree.leaf 375)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 922) (BTree.leaf 807)) (BTree.node (BTree.leaf 0) (BTree.leaf 820))) (BTree.node (BTree.node (BTree.leaf 633) (BTree.leaf 212)) (BTree.node (BTree.leaf 137) (BTree.leaf 451))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 747) (BTree.leaf 70)) (BTree.node (BTree.leaf 326) (BTree.leaf 838))) (BTree.node (BTree.node (BTree.leaf 15) (BTree.leaf 0)) (BTree.node (BTree.leaf 301) (BTree.leaf 826))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 760) (BTree.leaf 974)) (BTree.node (BTree.leaf 733) (BTree.leaf 329))) (BTree.node (BTree.node (BTree.leaf 193) (BTree.leaf 438)) (BTree.node (BTree.leaf 312) (BTree.leaf 4))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 510)) (BTree.node (BTree.leaf 675) (BTree.leaf 541))) (BTree.node (BTree.node (BTree.leaf 52) (BTree.leaf 788)) (BTree.node (BTree.leaf 757) (BTree.leaf 745)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 248) (BTree.leaf 913)) (BTree.node (BTree.leaf 871) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 437) (BTree.leaf 477)) (BTree.node (BTree.leaf 943) (BTree.leaf 791))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 527) (BTree.leaf 953)) (BTree.node (BTree.leaf 356) (BTree.leaf 654))) (BTree.node (BTree.node (BTree.leaf 156) (BTree.leaf 682)) (BTree.node (BTree.leaf 0) (BTree.leaf 58))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 627) (BTree.leaf 826)) (BTree.node (BTree.leaf 292) (BTree.leaf 552))) (BTree.node (BTree.node (BTree.leaf 344) (BTree.leaf 707)) (BTree.node (BTree.leaf 43) (BTree.leaf 340))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 994) (BTree.leaf 0)) (BTree.node (BTree.leaf 256) (BTree.leaf 756))) (BTree.node (BTree.node (BTree.leaf 1006) (BTree.leaf 203)) (BTree.node (BTree.leaf 489) (BTree.leaf 535)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 884) (BTree.leaf 490)) (BTree.node (BTree.leaf 44) (BTree.leaf 299))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 907)) (BTree.node (BTree.leaf 806) (BTree.leaf 984))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 859) (BTree.leaf 4)) (BTree.node (BTree.leaf 714) (BTree.leaf 727))) (BTree.node (BTree.node (BTree.leaf 38) (BTree.leaf 805)) (BTree.node (BTree.leaf 489) (BTree.leaf 0))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 483) (BTree.leaf 675)) (BTree.node (BTree.leaf 906) (BTree.leaf 489))) (BTree.node (BTree.node (BTree.leaf 906) (BTree.leaf 852)) (BTree.node (BTree.leaf 528) (BTree.leaf 934))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 698) (BTree.leaf 812)) (BTree.node (BTree.leaf 0) (BTree.leaf 833))) (BTree.node (BTree.node (BTree.leaf 602) (BTree.leaf 864)) (BTree.node (BTree.leaf 340) (BTree.leaf 861)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 842) (BTree.leaf 531)) (BTree.node (BTree.leaf 392) (BTree.leaf 69))) (BTree.node (BTree.node (BTree.leaf 746) (BTree.leaf 0)) (BTree.node (BTree.leaf 40) (BTree.leaf 702))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 577) (BTree.leaf 187)) (BTree.node (BTree.leaf 992) (BTree.leaf 574))) (BTree.node (BTree.node (BTree.leaf 658) (BTree.leaf 175)) (BTree.node (BTree.leaf 392) (BTree.leaf 40)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 110)) (BTree.node (BTree.leaf 160) (BTree.leaf 680))) (BTree.node (BTree.node (BTree.leaf 69) (BTree.leaf 930)) (BTree.node (BTree.leaf 783) (BTree.leaf 188))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 210) (BTree.leaf 259)) (BTree.node (BTree.leaf 165) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 732) (BTree.leaf 668)) (BTree.node (BTree.leaf 960) (BTree.leaf 472)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 806) (BTree.leaf 936)) (BTree.node (BTree.leaf 316) (BTree.leaf 639))) (BTree.node (BTree.node (BTree.leaf 626) (BTree.leaf 604)) (BTree.node (BTree.leaf 0) (BTree.leaf 962))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 212) (BTree.leaf 200)) (BTree.node (BTree.leaf 391) (BTree.leaf 519))) (BTree.node (BTree.node (BTree.leaf 894) (BTree.leaf 280)) (BTree.node (BTree.leaf 264) (BTree.leaf 379))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 735) (BTree.leaf 0)) (BTree.node (BTree.leaf 379) (BTree.leaf 867))) (BTree.node (BTree.node (BTree.leaf 161) (BTree.leaf 268)) (BTree.node (BTree.leaf 771) (BTree.leaf 471))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 556) (BTree.leaf 75)) (BTree.node (BTree.leaf 735) (BTree.leaf 454))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 423)) (BTree.node (BTree.leaf 516) (BTree.leaf 230)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 980) (BTree.leaf 236)) (BTree.node (BTree.leaf 731) (BTree.leaf 192))) (BTree.node (BTree.node (BTree.leaf 538) (BTree.leaf 714)) (BTree.node (BTree.leaf 256) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 832) (BTree.leaf 711)) (BTree.node (BTree.leaf 190) (BTree.leaf 748))) (BTree.node (BTree.node (BTree.leaf 940) (BTree.leaf 839)) (BTree.node (BTree.leaf 805) (BTree.leaf 614)))))))))
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 78) (BTree.leaf 1)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))))))
private theorem cTree0_depth : cTree0.isDepth 10 = true := by rfl
def cList0 : List Nat := cTree0.toList.take 770
private theorem zgrid0_ok : checkZGridFast zTree0 zGrid0 = true := by decide +kernel
private theorem lift0_ok : checkBernLiftFromZGrid zGrid0 cTree0 = true := by decide +kernel
private def kerRowOk0 (bs : BRowSpec) : Bool := Nat.beq (dotGroupZTree bs.i bs.r bs.t ((List.range 14).map (bScaledZModFast bs)) cTree0 % 1009) 0
private theorem ker0_c0 : ((specsList.drop 0).take 60).all kerRowOk0 = true := by decide +kernel
private theorem ker0_c1 : ((specsList.drop 60).take 60).all kerRowOk0 = true := by decide +kernel
private theorem ker0_c2 : ((specsList.drop 120).take 60).all kerRowOk0 = true := by decide +kernel
private theorem ker0_c3 : ((specsList.drop 180).take 60).all kerRowOk0 = true := by decide +kernel
private theorem ker0_c4 : ((specsList.drop 240).take 60).all kerRowOk0 = true := by decide +kernel
private theorem ker0_c5 : ((specsList.drop 300).take 60).all kerRowOk0 = true := by decide +kernel
private theorem ker0_c6 : ((specsList.drop 360).take 60).all kerRowOk0 = true := by decide +kernel
private theorem ker0_c7 : ((specsList.drop 420).take 48).all kerRowOk0 = true := by decide +kernel
private theorem ker0_tree_chk : checkKernelBSpecTreeFast specsList cTree0 = true := by
  unfold checkKernelBSpecTreeFast; apply List.all_eq_true.mpr; intro bs hbs
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hbs
  have hlen : specsList.length = 468 := specsList_len
  have htake : ∀ lo sz, lo ≤ k → k < lo + sz → ((specsList.drop lo).take sz).all kerRowOk0 = true → kerRowOk0 bs = true := by
    intro lo sz hlo hhi hc
    have hmem : bs ∈ (specsList.drop lo).take sz := by
      refine List.mem_iff_getElem.mpr ⟨k - lo, ?_, ?_⟩
      · simp only [List.length_take, List.length_drop]; omega
      · rw [List.getElem_take, List.getElem_drop, ← hkeq]; congr 1; omega
    exact List.all_eq_true.mp hc bs hmem
  by_cases h_0_8 : k < 240
  ·
    by_cases h_0_4 : k < 120
    ·
      by_cases h_0_2 : k < 60
      ·
        exact htake 0 60 (by omega) (by omega) ker0_c0
      ·
        exact htake 60 60 (by omega) (by omega) ker0_c1
    ·
      by_cases h_2_4 : k < 180
      ·
        exact htake 120 60 (by omega) (by omega) ker0_c2
      ·
        exact htake 180 60 (by omega) (by omega) ker0_c3
  ·
    by_cases h_4_8 : k < 360
    ·
      by_cases h_4_6 : k < 300
      ·
        exact htake 240 60 (by omega) (by omega) ker0_c4
      ·
        exact htake 300 60 (by omega) (by omega) ker0_c5
    ·
      by_cases h_6_8 : k < 420
      ·
        exact htake 360 60 (by omega) (by omega) ker0_c6
      ·
        exact htake 420 48 (by omega) (by omega) ker0_c7
private theorem ker0_chk : checkKernelBSpec specsList cList0 = true := checkKernelBSpec_of_treeFast specsList cTree0 cTree0_depth specs_valid ker0_tree_chk
theorem kernel0_ok : reduceMat 1009 rowMatrix *ᵥ kernel0 = 0 := by
  ext r; change (∑ j : Fin 490, (bspecEntry (repSpec r) (cols j) : ZMod 1009) * kernel0 j) = 0
  have hmem : repSpec r ∈ specsList := by unfold repSpec; rw [List.getD_eq_getElem _ _ (by rw [specsList_len]; exact r.isLt)]; exact List.getElem_mem _
  have hd := Nat.beq_eq.mp (List.all_eq_true.mp ker0_chk _ hmem)
  exact row_zero_of_dotGroupZ cols cols_par cols_ub (repSpec r) (specs_t_lt r) (specs_den_ne r) cList0 kernel0 (bernLift_eq_of_zGrid zTree0 zGrid0 cTree0 zTree0_depth cTree0_depth zgrid0_ok lift0_ok) hd
def poly0 : List Nat := [120,0,225,0,650,0,913,0,868,0,654,0,491,0,557,0,351,0,790,0,157,0,698,0,644,0,216,0,970,0,725,0,784,0,99]
def poly0Rev : List Nat := [99,0,784,0,725,0,970,0,216,0,644,0,698,0,157,0,790,0,351,0,557,0,491,0,654,0,868,0,913,0,650,0,225,0,120]

end
end Conjectures.Erdos.P931.IntegerBernsteinK5L3D2
