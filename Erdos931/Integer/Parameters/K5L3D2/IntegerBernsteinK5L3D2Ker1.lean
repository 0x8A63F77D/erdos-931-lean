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

def zTree1 : BTree ℕ :=
  BTree.node
  (BTree.node
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 636)) (BTree.node (BTree.leaf 665) (BTree.leaf 624))) (BTree.node (BTree.node (BTree.leaf 351) (BTree.leaf 651)) (BTree.node (BTree.leaf 798) (BTree.leaf 445))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 653) (BTree.leaf 390)) (BTree.node (BTree.leaf 17) (BTree.leaf 955))) (BTree.node (BTree.node (BTree.leaf 563) (BTree.leaf 300)) (BTree.node (BTree.leaf 695) (BTree.leaf 831)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 169) (BTree.leaf 611)) (BTree.node (BTree.leaf 371) (BTree.leaf 479))) (BTree.node (BTree.node (BTree.leaf 467) (BTree.leaf 88)) (BTree.node (BTree.leaf 340) (BTree.leaf 269))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 985) (BTree.leaf 247)) (BTree.node (BTree.leaf 354) (BTree.leaf 155))) (BTree.node (BTree.node (BTree.leaf 328) (BTree.leaf 192)) (BTree.node (BTree.leaf 607) (BTree.leaf 159))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 532) (BTree.leaf 115)) (BTree.node (BTree.leaf 292) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 585) (BTree.leaf 63)) (BTree.node (BTree.leaf 658) (BTree.leaf 784))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 166) (BTree.leaf 212)) (BTree.node (BTree.leaf 616) (BTree.leaf 258))) (BTree.node (BTree.node (BTree.leaf 318) (BTree.leaf 380)) (BTree.node (BTree.leaf 601) (BTree.leaf 241)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 361) (BTree.leaf 799)) (BTree.node (BTree.leaf 506) (BTree.leaf 831))) (BTree.node (BTree.node (BTree.leaf 966) (BTree.leaf 108)) (BTree.node (BTree.leaf 655) (BTree.leaf 619))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 355) (BTree.leaf 206)) (BTree.node (BTree.leaf 516) (BTree.leaf 705))) (BTree.node (BTree.node (BTree.leaf 93) (BTree.leaf 911)) (BTree.node (BTree.leaf 776) (BTree.leaf 291)))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 246) (BTree.leaf 618)) (BTree.node (BTree.leaf 103) (BTree.leaf 89))) (BTree.node (BTree.node (BTree.leaf 777) (BTree.leaf 400)) (BTree.node (BTree.leaf 0) (BTree.leaf 426))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 819) (BTree.leaf 244)) (BTree.node (BTree.leaf 49) (BTree.leaf 320))) (BTree.node (BTree.node (BTree.leaf 177) (BTree.leaf 887)) (BTree.node (BTree.leaf 366) (BTree.leaf 851)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 880) (BTree.leaf 45)) (BTree.node (BTree.leaf 965) (BTree.leaf 828))) (BTree.node (BTree.node (BTree.leaf 640) (BTree.leaf 523)) (BTree.node (BTree.leaf 451) (BTree.leaf 393))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 160) (BTree.leaf 328)) (BTree.node (BTree.leaf 953) (BTree.leaf 863))) (BTree.node (BTree.node (BTree.leaf 505) (BTree.leaf 11)) (BTree.node (BTree.leaf 742) (BTree.leaf 491))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 392) (BTree.leaf 461)) (BTree.node (BTree.leaf 921) (BTree.leaf 84))) (BTree.node (BTree.node (BTree.leaf 299) (BTree.leaf 23)) (BTree.node (BTree.leaf 597) (BTree.leaf 696))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 0)) (BTree.node (BTree.leaf 70) (BTree.leaf 627))) (BTree.node (BTree.node (BTree.leaf 166) (BTree.leaf 869)) (BTree.node (BTree.leaf 346) (BTree.leaf 323)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 544) (BTree.leaf 721)) (BTree.node (BTree.leaf 326) (BTree.leaf 329))) (BTree.node (BTree.node (BTree.leaf 735) (BTree.leaf 612)) (BTree.node (BTree.leaf 682) (BTree.leaf 501))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 160) (BTree.leaf 71)) (BTree.node (BTree.leaf 381) (BTree.leaf 447))) (BTree.node (BTree.node (BTree.leaf 635) (BTree.leaf 484)) (BTree.node (BTree.leaf 893) (BTree.leaf 386))))))))
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 934) (BTree.leaf 150)) (BTree.node (BTree.leaf 671) (BTree.leaf 944))) (BTree.node (BTree.node (BTree.leaf 440) (BTree.leaf 740)) (BTree.node (BTree.leaf 215) (BTree.leaf 248))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 69) (BTree.leaf 337)) (BTree.node (BTree.leaf 913) (BTree.leaf 268))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 464)) (BTree.node (BTree.leaf 557) (BTree.leaf 821)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 724) (BTree.leaf 212)) (BTree.node (BTree.leaf 411) (BTree.leaf 433))) (BTree.node (BTree.node (BTree.leaf 879) (BTree.leaf 520)) (BTree.node (BTree.leaf 299) (BTree.leaf 375))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 485) (BTree.leaf 99)) (BTree.node (BTree.leaf 899) (BTree.leaf 922))) (BTree.node (BTree.node (BTree.leaf 226) (BTree.leaf 979)) (BTree.node (BTree.leaf 196) (BTree.leaf 691))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 817) (BTree.leaf 285)) (BTree.node (BTree.leaf 86) (BTree.leaf 897))) (BTree.node (BTree.node (BTree.leaf 774) (BTree.leaf 123)) (BTree.node (BTree.leaf 222) (BTree.leaf 341))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 664) (BTree.leaf 673)) (BTree.node (BTree.leaf 572) (BTree.leaf 964))) (BTree.node (BTree.node (BTree.leaf 788) (BTree.leaf 756)) (BTree.node (BTree.leaf 150) (BTree.leaf 0)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 481) (BTree.leaf 739)) (BTree.node (BTree.leaf 610) (BTree.leaf 205))) (BTree.node (BTree.node (BTree.leaf 597) (BTree.leaf 133)) (BTree.node (BTree.leaf 630) (BTree.leaf 824))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 599) (BTree.leaf 818)) (BTree.node (BTree.leaf 101) (BTree.leaf 240))) (BTree.node (BTree.node (BTree.leaf 233) (BTree.leaf 686)) (BTree.node (BTree.leaf 60) (BTree.leaf 23)))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 204) (BTree.leaf 839)) (BTree.node (BTree.leaf 207) (BTree.leaf 165))) (BTree.node (BTree.node (BTree.leaf 257) (BTree.leaf 953)) (BTree.node (BTree.leaf 132) (BTree.leaf 769))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 190) (BTree.leaf 490)) (BTree.node (BTree.leaf 340) (BTree.leaf 40))) (BTree.node (BTree.node (BTree.leaf 519) (BTree.leaf 858)) (BTree.node (BTree.leaf 25) (BTree.leaf 45)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 151) (BTree.leaf 711)) (BTree.node (BTree.leaf 0) (BTree.leaf 547))) (BTree.node (BTree.node (BTree.leaf 903) (BTree.leaf 152)) (BTree.node (BTree.leaf 557) (BTree.leaf 663))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 782) (BTree.leaf 246)) (BTree.node (BTree.leaf 159) (BTree.leaf 998))) (BTree.node (BTree.node (BTree.leaf 55) (BTree.leaf 700)) (BTree.node (BTree.leaf 249) (BTree.leaf 77))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 25) (BTree.leaf 357)) (BTree.node (BTree.leaf 656) (BTree.leaf 922))) (BTree.node (BTree.node (BTree.leaf 934) (BTree.leaf 70)) (BTree.node (BTree.leaf 975) (BTree.leaf 688))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 816) (BTree.leaf 208)) (BTree.node (BTree.leaf 704) (BTree.leaf 412))) (BTree.node (BTree.node (BTree.leaf 967) (BTree.leaf 138)) (BTree.node (BTree.leaf 25) (BTree.leaf 300)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 858) (BTree.leaf 21)) (BTree.node (BTree.leaf 272) (BTree.leaf 428))) (BTree.node (BTree.node (BTree.leaf 577) (BTree.leaf 0)) (BTree.node (BTree.leaf 214) (BTree.leaf 745))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 411) (BTree.leaf 958)) (BTree.node (BTree.leaf 993) (BTree.leaf 752))) (BTree.node (BTree.node (BTree.leaf 283) (BTree.leaf 692)) (BTree.node (BTree.leaf 347) (BTree.leaf 984)))))))))
  (BTree.node
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 505) (BTree.leaf 5)) (BTree.node (BTree.leaf 536) (BTree.leaf 310))) (BTree.node (BTree.node (BTree.leaf 996) (BTree.leaf 37)) (BTree.node (BTree.leaf 122) (BTree.leaf 811))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 271) (BTree.leaf 606)) (BTree.node (BTree.leaf 135) (BTree.leaf 838))) (BTree.node (BTree.node (BTree.leaf 759) (BTree.leaf 205)) (BTree.node (BTree.leaf 573) (BTree.leaf 609)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 296) (BTree.leaf 106)) (BTree.node (BTree.leaf 508) (BTree.leaf 179))) (BTree.node (BTree.node (BTree.leaf 230) (BTree.leaf 905)) (BTree.node (BTree.leaf 85) (BTree.leaf 485))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 999)) (BTree.node (BTree.leaf 919) (BTree.leaf 325))) (BTree.node (BTree.node (BTree.leaf 329) (BTree.leaf 745)) (BTree.node (BTree.leaf 528) (BTree.leaf 452))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 754) (BTree.leaf 168)) (BTree.node (BTree.leaf 837) (BTree.leaf 479))) (BTree.node (BTree.node (BTree.leaf 232) (BTree.leaf 850)) (BTree.node (BTree.leaf 96) (BTree.leaf 227))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 754) (BTree.leaf 602)) (BTree.node (BTree.leaf 626) (BTree.leaf 187))) (BTree.node (BTree.node (BTree.leaf 218) (BTree.leaf 529)) (BTree.node (BTree.leaf 720) (BTree.leaf 224)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 653) (BTree.leaf 715)) (BTree.node (BTree.leaf 388) (BTree.leaf 621))) (BTree.node (BTree.node (BTree.leaf 459) (BTree.leaf 363)) (BTree.node (BTree.leaf 229) (BTree.leaf 831))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 943) (BTree.leaf 976)) (BTree.node (BTree.leaf 271) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 140) (BTree.leaf 550)) (BTree.node (BTree.leaf 709) (BTree.leaf 774)))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 139) (BTree.leaf 351)) (BTree.node (BTree.leaf 327) (BTree.leaf 267))) (BTree.node (BTree.node (BTree.leaf 443) (BTree.leaf 734)) (BTree.node (BTree.leaf 786) (BTree.leaf 336))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 386) (BTree.leaf 232)) (BTree.node (BTree.leaf 864) (BTree.leaf 13))) (BTree.node (BTree.node (BTree.leaf 881) (BTree.leaf 123)) (BTree.node (BTree.leaf 296) (BTree.leaf 152)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 379) (BTree.leaf 719)) (BTree.node (BTree.leaf 419) (BTree.leaf 246))) (BTree.node (BTree.node (BTree.leaf 397) (BTree.leaf 745)) (BTree.node (BTree.leaf 155) (BTree.leaf 753))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 712) (BTree.leaf 479)) (BTree.node (BTree.leaf 617) (BTree.leaf 980))) (BTree.node (BTree.node (BTree.leaf 577) (BTree.leaf 481)) (BTree.node (BTree.leaf 0) (BTree.leaf 343))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 833) (BTree.leaf 772)) (BTree.node (BTree.leaf 227) (BTree.leaf 891))) (BTree.node (BTree.node (BTree.leaf 808) (BTree.leaf 84)) (BTree.node (BTree.leaf 111) (BTree.leaf 344))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 618) (BTree.leaf 51)) (BTree.node (BTree.leaf 790) (BTree.leaf 899))) (BTree.node (BTree.node (BTree.leaf 154) (BTree.leaf 525)) (BTree.node (BTree.leaf 337) (BTree.leaf 415)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 864) (BTree.leaf 652)) (BTree.node (BTree.leaf 1006) (BTree.leaf 597))) (BTree.node (BTree.node (BTree.leaf 80) (BTree.leaf 121)) (BTree.node (BTree.leaf 974) (BTree.leaf 1))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 250) (BTree.leaf 55)) (BTree.node (BTree.leaf 398) (BTree.leaf 34))) (BTree.node (BTree.node (BTree.leaf 999) (BTree.leaf 334)) (BTree.node (BTree.leaf 96) (BTree.leaf 649))))))))
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 916) (BTree.leaf 0)) (BTree.node (BTree.leaf 257) (BTree.leaf 269))) (BTree.node (BTree.node (BTree.leaf 53) (BTree.leaf 780)) (BTree.node (BTree.leaf 475) (BTree.leaf 639))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 411) (BTree.leaf 388)) (BTree.node (BTree.leaf 989) (BTree.leaf 913))) (BTree.node (BTree.node (BTree.leaf 967) (BTree.leaf 13)) (BTree.node (BTree.leaf 214) (BTree.leaf 800)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 195) (BTree.leaf 159)) (BTree.node (BTree.leaf 371) (BTree.leaf 200))) (BTree.node (BTree.node (BTree.leaf 147) (BTree.leaf 516)) (BTree.node (BTree.leaf 989) (BTree.leaf 861))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 337) (BTree.leaf 467)) (BTree.node (BTree.leaf 774) (BTree.leaf 406))) (BTree.node (BTree.node (BTree.leaf 885) (BTree.leaf 407)) (BTree.node (BTree.leaf 267) (BTree.leaf 555))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 1007) (BTree.leaf 94)) (BTree.node (BTree.leaf 412) (BTree.leaf 331))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 297)) (BTree.node (BTree.leaf 524) (BTree.leaf 305))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 316) (BTree.leaf 725)) (BTree.node (BTree.leaf 466) (BTree.leaf 565))) (BTree.node (BTree.node (BTree.leaf 701) (BTree.leaf 599)) (BTree.node (BTree.leaf 666) (BTree.leaf 140)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 406) (BTree.leaf 576)) (BTree.node (BTree.leaf 424) (BTree.leaf 170))) (BTree.node (BTree.node (BTree.leaf 352) (BTree.leaf 75)) (BTree.node (BTree.leaf 496) (BTree.leaf 722))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 8) (BTree.leaf 811)) (BTree.node (BTree.leaf 892) (BTree.leaf 732))) (BTree.node (BTree.node (BTree.leaf 335) (BTree.leaf 53)) (BTree.node (BTree.leaf 352) (BTree.leaf 222)))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 486) (BTree.leaf 757)) (BTree.node (BTree.leaf 759) (BTree.leaf 320))) (BTree.node (BTree.node (BTree.leaf 131) (BTree.leaf 702)) (BTree.node (BTree.leaf 87) (BTree.leaf 0))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 162) (BTree.leaf 94)) (BTree.node (BTree.leaf 459) (BTree.leaf 354))) (BTree.node (BTree.node (BTree.leaf 470) (BTree.leaf 483)) (BTree.node (BTree.leaf 969) (BTree.leaf 544)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 550) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 64))) (BTree.node (BTree.node (BTree.leaf 989) (BTree.leaf 1)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
        (BTree.node
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
          (BTree.node
            (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
            (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))))))
private theorem zTree1_depth : zTree1.isDepth 9 = true := by rfl
def kernel1List : List Nat := zTree1.toList.take 490
theorem kernel1List_len : kernel1List.length = 490 := by simp [kernel1List, BTree.toList_length 9 zTree1 zTree1_depth]
def kernel1 : Fin 490 → ZMod 1009 := fun i => (kernel1List.getD i.val 0 : ZMod 1009)
def zGrid1 : BTree ℕ :=
  BTree.node
  (BTree.node
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 636)) (BTree.node (BTree.leaf 665) (BTree.leaf 624))) (BTree.node (BTree.node (BTree.leaf 351) (BTree.leaf 651)) (BTree.node (BTree.leaf 798) (BTree.leaf 445))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 653) (BTree.leaf 390)) (BTree.node (BTree.leaf 17) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 585) (BTree.leaf 63)) (BTree.node (BTree.leaf 658) (BTree.leaf 784)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 166) (BTree.leaf 212)) (BTree.node (BTree.leaf 616) (BTree.leaf 258))) (BTree.node (BTree.node (BTree.leaf 318) (BTree.leaf 380)) (BTree.node (BTree.leaf 0) (BTree.leaf 426))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 819) (BTree.leaf 244)) (BTree.node (BTree.leaf 49) (BTree.leaf 320))) (BTree.node (BTree.node (BTree.leaf 177) (BTree.leaf 887)) (BTree.node (BTree.leaf 366) (BTree.leaf 851))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 880) (BTree.leaf 0)) (BTree.node (BTree.leaf 70) (BTree.leaf 627))) (BTree.node (BTree.node (BTree.leaf 166) (BTree.leaf 869)) (BTree.node (BTree.leaf 346) (BTree.leaf 323))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 544) (BTree.leaf 721)) (BTree.node (BTree.leaf 326) (BTree.leaf 329))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 464)) (BTree.node (BTree.leaf 557) (BTree.leaf 821)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 724) (BTree.leaf 212)) (BTree.node (BTree.leaf 411) (BTree.leaf 433))) (BTree.node (BTree.node (BTree.leaf 879) (BTree.leaf 520)) (BTree.node (BTree.leaf 299) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 481) (BTree.leaf 739)) (BTree.node (BTree.leaf 610) (BTree.leaf 205))) (BTree.node (BTree.node (BTree.leaf 597) (BTree.leaf 133)) (BTree.node (BTree.leaf 630) (BTree.leaf 824)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 599) (BTree.leaf 818)) (BTree.node (BTree.leaf 0) (BTree.leaf 547))) (BTree.node (BTree.node (BTree.leaf 903) (BTree.leaf 152)) (BTree.node (BTree.leaf 557) (BTree.leaf 663))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 782) (BTree.leaf 246)) (BTree.node (BTree.leaf 159) (BTree.leaf 998))) (BTree.node (BTree.node (BTree.leaf 55) (BTree.leaf 0)) (BTree.node (BTree.leaf 214) (BTree.leaf 745)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 411) (BTree.leaf 958)) (BTree.node (BTree.leaf 993) (BTree.leaf 752))) (BTree.node (BTree.node (BTree.leaf 283) (BTree.leaf 692)) (BTree.node (BTree.leaf 347) (BTree.leaf 984))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 999)) (BTree.node (BTree.leaf 919) (BTree.leaf 325))) (BTree.node (BTree.node (BTree.leaf 329) (BTree.leaf 745)) (BTree.node (BTree.leaf 528) (BTree.leaf 452))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 754) (BTree.leaf 168)) (BTree.node (BTree.leaf 837) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 140) (BTree.leaf 550)) (BTree.node (BTree.leaf 709) (BTree.leaf 774))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 139) (BTree.leaf 351)) (BTree.node (BTree.leaf 327) (BTree.leaf 267))) (BTree.node (BTree.node (BTree.leaf 443) (BTree.leaf 734)) (BTree.node (BTree.leaf 0) (BTree.leaf 343)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 833) (BTree.leaf 772)) (BTree.node (BTree.leaf 227) (BTree.leaf 891))) (BTree.node (BTree.node (BTree.leaf 808) (BTree.leaf 84)) (BTree.node (BTree.leaf 111) (BTree.leaf 344))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 618) (BTree.leaf 0)) (BTree.node (BTree.leaf 257) (BTree.leaf 269))) (BTree.node (BTree.node (BTree.leaf 53) (BTree.leaf 780)) (BTree.node (BTree.leaf 475) (BTree.leaf 639))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 411) (BTree.leaf 388)) (BTree.node (BTree.leaf 989) (BTree.leaf 913))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 297)) (BTree.node (BTree.leaf 524) (BTree.leaf 305))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 316) (BTree.leaf 725)) (BTree.node (BTree.leaf 466) (BTree.leaf 565))) (BTree.node (BTree.node (BTree.leaf 701) (BTree.leaf 599)) (BTree.node (BTree.leaf 666) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 162) (BTree.leaf 94)) (BTree.node (BTree.leaf 459) (BTree.leaf 354))) (BTree.node (BTree.node (BTree.leaf 470) (BTree.leaf 483)) (BTree.node (BTree.leaf 969) (BTree.leaf 544))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 550) (BTree.leaf 0)) (BTree.node (BTree.leaf 955) (BTree.leaf 563))) (BTree.node (BTree.node (BTree.leaf 300) (BTree.leaf 695)) (BTree.node (BTree.leaf 831) (BTree.leaf 169))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 611) (BTree.leaf 371)) (BTree.node (BTree.leaf 479) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 601)) (BTree.node (BTree.leaf 241) (BTree.leaf 361))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 799) (BTree.leaf 506)) (BTree.node (BTree.leaf 831) (BTree.leaf 966))) (BTree.node (BTree.node (BTree.leaf 108) (BTree.leaf 655)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 45) (BTree.leaf 965)) (BTree.node (BTree.leaf 828) (BTree.leaf 640))) (BTree.node (BTree.node (BTree.leaf 523) (BTree.leaf 451)) (BTree.node (BTree.leaf 393) (BTree.leaf 160))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 328) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 735))) (BTree.node (BTree.node (BTree.leaf 612) (BTree.leaf 682)) (BTree.node (BTree.leaf 501) (BTree.leaf 160)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 71) (BTree.leaf 381)) (BTree.node (BTree.leaf 447) (BTree.leaf 635))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 375) (BTree.leaf 485))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 99) (BTree.leaf 899)) (BTree.node (BTree.leaf 922) (BTree.leaf 226))) (BTree.node (BTree.node (BTree.leaf 979) (BTree.leaf 196)) (BTree.node (BTree.leaf 691) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 101)) (BTree.node (BTree.leaf 240) (BTree.leaf 233))) (BTree.node (BTree.node (BTree.leaf 686) (BTree.leaf 60)) (BTree.node (BTree.leaf 23) (BTree.leaf 204))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 839) (BTree.leaf 207)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 700) (BTree.leaf 249)) (BTree.node (BTree.leaf 77) (BTree.leaf 25))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 357) (BTree.leaf 656)) (BTree.node (BTree.leaf 922) (BTree.leaf 934))) (BTree.node (BTree.node (BTree.leaf 70) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 505))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 5) (BTree.leaf 536)) (BTree.node (BTree.leaf 310) (BTree.leaf 996))) (BTree.node (BTree.node (BTree.leaf 37) (BTree.leaf 122)) (BTree.node (BTree.leaf 811) (BTree.leaf 271)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 479) (BTree.leaf 232))) (BTree.node (BTree.node (BTree.leaf 850) (BTree.leaf 96)) (BTree.node (BTree.leaf 227) (BTree.leaf 754))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 602) (BTree.leaf 626)) (BTree.node (BTree.leaf 187) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 786)) (BTree.node (BTree.leaf 336) (BTree.leaf 386)))))))))
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 232) (BTree.leaf 864)) (BTree.node (BTree.leaf 13) (BTree.leaf 881))) (BTree.node (BTree.node (BTree.leaf 123) (BTree.leaf 296)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 51) (BTree.leaf 790)) (BTree.node (BTree.leaf 899) (BTree.leaf 154))) (BTree.node (BTree.node (BTree.leaf 525) (BTree.leaf 337)) (BTree.node (BTree.leaf 415) (BTree.leaf 864)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 652) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 967))) (BTree.node (BTree.node (BTree.leaf 13) (BTree.leaf 214)) (BTree.node (BTree.leaf 800) (BTree.leaf 195))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 159) (BTree.leaf 371)) (BTree.node (BTree.leaf 200) (BTree.leaf 147))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 140) (BTree.leaf 406))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 576) (BTree.leaf 424)) (BTree.node (BTree.leaf 170) (BTree.leaf 352))) (BTree.node (BTree.node (BTree.leaf 75) (BTree.leaf 496)) (BTree.node (BTree.leaf 722) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 64) (BTree.leaf 989))) (BTree.node (BTree.node (BTree.leaf 1) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 467) (BTree.leaf 88)) (BTree.node (BTree.leaf 340) (BTree.leaf 269))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 985) (BTree.leaf 247)) (BTree.node (BTree.leaf 354) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 619)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 355) (BTree.leaf 206)) (BTree.node (BTree.leaf 516) (BTree.leaf 705))) (BTree.node (BTree.node (BTree.leaf 93) (BTree.leaf 911)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 953) (BTree.leaf 863))) (BTree.node (BTree.node (BTree.leaf 505) (BTree.leaf 11)) (BTree.node (BTree.leaf 742) (BTree.leaf 491)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 392) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 484)) (BTree.node (BTree.leaf 893) (BTree.leaf 386))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 934) (BTree.leaf 150)) (BTree.node (BTree.leaf 671) (BTree.leaf 944))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 817) (BTree.leaf 285)) (BTree.node (BTree.leaf 86) (BTree.leaf 897))) (BTree.node (BTree.node (BTree.leaf 774) (BTree.leaf 123)) (BTree.node (BTree.leaf 222) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 165))) (BTree.node (BTree.node (BTree.leaf 257) (BTree.leaf 953)) (BTree.node (BTree.leaf 132) (BTree.leaf 769)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 190) (BTree.leaf 490)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 975) (BTree.leaf 688))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 816) (BTree.leaf 208)) (BTree.node (BTree.leaf 704) (BTree.leaf 412))) (BTree.node (BTree.node (BTree.leaf 967) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 606)) (BTree.node (BTree.leaf 135) (BTree.leaf 838))) (BTree.node (BTree.node (BTree.leaf 759) (BTree.leaf 205)) (BTree.node (BTree.leaf 573) (BTree.leaf 609))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 218) (BTree.leaf 529)) (BTree.node (BTree.leaf 720) (BTree.leaf 224)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 653) (BTree.leaf 715)) (BTree.node (BTree.leaf 388) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 152))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 379) (BTree.leaf 719)) (BTree.node (BTree.leaf 419) (BTree.leaf 246))) (BTree.node (BTree.node (BTree.leaf 397) (BTree.leaf 745)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 1006) (BTree.leaf 597))) (BTree.node (BTree.node (BTree.leaf 80) (BTree.leaf 121)) (BTree.node (BTree.leaf 974) (BTree.leaf 1))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 250) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 516)) (BTree.node (BTree.leaf 989) (BTree.leaf 861)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 337) (BTree.leaf 467)) (BTree.node (BTree.leaf 774) (BTree.leaf 406))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 8) (BTree.leaf 811)) (BTree.node (BTree.leaf 892) (BTree.leaf 732))) (BTree.node (BTree.node (BTree.leaf 335) (BTree.leaf 53)) (BTree.node (BTree.leaf 352) (BTree.leaf 0)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 155) (BTree.leaf 328)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 192) (BTree.leaf 607)) (BTree.node (BTree.leaf 159) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 776)) (BTree.node (BTree.leaf 291) (BTree.leaf 246))) (BTree.node (BTree.node (BTree.leaf 618) (BTree.leaf 103)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 461) (BTree.leaf 921)) (BTree.node (BTree.leaf 84) (BTree.leaf 299))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 23) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 440)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 740) (BTree.leaf 215)) (BTree.node (BTree.leaf 248) (BTree.leaf 69))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 341) (BTree.leaf 664))) (BTree.node (BTree.node (BTree.leaf 673) (BTree.leaf 572)) (BTree.node (BTree.leaf 964) (BTree.leaf 0))))))))))
  (BTree.node
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 340)) (BTree.node (BTree.leaf 40) (BTree.leaf 519))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 858) (BTree.leaf 25)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 138) (BTree.leaf 25)) (BTree.node (BTree.leaf 300) (BTree.leaf 858))) (BTree.node (BTree.node (BTree.leaf 21) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 296))) (BTree.node (BTree.node (BTree.leaf 106) (BTree.leaf 508)) (BTree.node (BTree.leaf 179) (BTree.leaf 230))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 621) (BTree.leaf 459))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 363) (BTree.leaf 229)) (BTree.node (BTree.leaf 831) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 155)) (BTree.node (BTree.leaf 753) (BTree.leaf 712))) (BTree.node (BTree.node (BTree.leaf 479) (BTree.leaf 617)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 55) (BTree.leaf 398)) (BTree.node (BTree.leaf 34) (BTree.leaf 999)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 334) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 885))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 407) (BTree.leaf 267)) (BTree.node (BTree.leaf 555) (BTree.leaf 1007))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 222) (BTree.leaf 486))) (BTree.node (BTree.node (BTree.leaf 757) (BTree.leaf 759)) (BTree.node (BTree.leaf 320) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 532) (BTree.leaf 115)) (BTree.node (BTree.leaf 292) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 89))) (BTree.node (BTree.node (BTree.leaf 777) (BTree.leaf 400)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 597) (BTree.leaf 696))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 337)) (BTree.node (BTree.leaf 913) (BTree.leaf 268))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 788) (BTree.leaf 756)) (BTree.node (BTree.leaf 150) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 45))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 151) (BTree.leaf 711)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 272) (BTree.leaf 428))) (BTree.node (BTree.node (BTree.leaf 577) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 905)) (BTree.node (BTree.leaf 85) (BTree.leaf 485))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 943) (BTree.leaf 976)) (BTree.node (BTree.leaf 271) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 980))) (BTree.node (BTree.node (BTree.leaf 577) (BTree.leaf 481)) (BTree.node (BTree.leaf 0) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 96) (BTree.leaf 649))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 916) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 94)) (BTree.node (BTree.leaf 412) (BTree.leaf 331))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 131) (BTree.leaf 702)) (BTree.node (BTree.leaf 87) (BTree.leaf 0)))))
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
def cTree1 : BTree ℕ :=
  BTree.node
  (BTree.node
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 636)) (BTree.node (BTree.leaf 665) (BTree.leaf 624))) (BTree.node (BTree.node (BTree.leaf 351) (BTree.leaf 651)) (BTree.node (BTree.leaf 798) (BTree.leaf 445))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 653) (BTree.leaf 390)) (BTree.node (BTree.leaf 17) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 585) (BTree.leaf 63)) (BTree.node (BTree.leaf 658) (BTree.leaf 784)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 166) (BTree.leaf 212)) (BTree.node (BTree.leaf 616) (BTree.leaf 258))) (BTree.node (BTree.node (BTree.leaf 318) (BTree.leaf 380)) (BTree.node (BTree.leaf 0) (BTree.leaf 426))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 819) (BTree.leaf 244)) (BTree.node (BTree.leaf 49) (BTree.leaf 320))) (BTree.node (BTree.node (BTree.leaf 177) (BTree.leaf 887)) (BTree.node (BTree.leaf 366) (BTree.leaf 851))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 880) (BTree.leaf 0)) (BTree.node (BTree.leaf 70) (BTree.leaf 627))) (BTree.node (BTree.node (BTree.leaf 166) (BTree.leaf 869)) (BTree.node (BTree.leaf 346) (BTree.leaf 323))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 544) (BTree.leaf 721)) (BTree.node (BTree.leaf 326) (BTree.leaf 329))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 464)) (BTree.node (BTree.leaf 557) (BTree.leaf 821)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 724) (BTree.leaf 212)) (BTree.node (BTree.leaf 411) (BTree.leaf 433))) (BTree.node (BTree.node (BTree.leaf 879) (BTree.leaf 520)) (BTree.node (BTree.leaf 299) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 481) (BTree.leaf 739)) (BTree.node (BTree.leaf 610) (BTree.leaf 205))) (BTree.node (BTree.node (BTree.leaf 597) (BTree.leaf 133)) (BTree.node (BTree.leaf 630) (BTree.leaf 824)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 599) (BTree.leaf 818)) (BTree.node (BTree.leaf 0) (BTree.leaf 547))) (BTree.node (BTree.node (BTree.leaf 903) (BTree.leaf 152)) (BTree.node (BTree.leaf 557) (BTree.leaf 663))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 782) (BTree.leaf 246)) (BTree.node (BTree.leaf 159) (BTree.leaf 998))) (BTree.node (BTree.node (BTree.leaf 55) (BTree.leaf 0)) (BTree.node (BTree.leaf 214) (BTree.leaf 745)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 411) (BTree.leaf 958)) (BTree.node (BTree.leaf 993) (BTree.leaf 752))) (BTree.node (BTree.node (BTree.leaf 283) (BTree.leaf 692)) (BTree.node (BTree.leaf 347) (BTree.leaf 984))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 999)) (BTree.node (BTree.leaf 919) (BTree.leaf 325))) (BTree.node (BTree.node (BTree.leaf 329) (BTree.leaf 745)) (BTree.node (BTree.leaf 528) (BTree.leaf 452))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 754) (BTree.leaf 168)) (BTree.node (BTree.leaf 837) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 140) (BTree.leaf 550)) (BTree.node (BTree.leaf 709) (BTree.leaf 774))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 139) (BTree.leaf 351)) (BTree.node (BTree.leaf 327) (BTree.leaf 267))) (BTree.node (BTree.node (BTree.leaf 443) (BTree.leaf 734)) (BTree.node (BTree.leaf 0) (BTree.leaf 343)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 833) (BTree.leaf 772)) (BTree.node (BTree.leaf 227) (BTree.leaf 891))) (BTree.node (BTree.node (BTree.leaf 808) (BTree.leaf 84)) (BTree.node (BTree.leaf 111) (BTree.leaf 344))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 618) (BTree.leaf 0)) (BTree.node (BTree.leaf 257) (BTree.leaf 269))) (BTree.node (BTree.node (BTree.leaf 53) (BTree.leaf 780)) (BTree.node (BTree.leaf 475) (BTree.leaf 639))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 411) (BTree.leaf 388)) (BTree.node (BTree.leaf 989) (BTree.leaf 913))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 297)) (BTree.node (BTree.leaf 524) (BTree.leaf 305))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 316) (BTree.leaf 725)) (BTree.node (BTree.leaf 466) (BTree.leaf 565))) (BTree.node (BTree.node (BTree.leaf 701) (BTree.leaf 599)) (BTree.node (BTree.leaf 666) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 162) (BTree.leaf 94)) (BTree.node (BTree.leaf 459) (BTree.leaf 354))) (BTree.node (BTree.node (BTree.leaf 470) (BTree.leaf 483)) (BTree.node (BTree.leaf 969) (BTree.leaf 544))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 550) (BTree.leaf 0)) (BTree.node (BTree.leaf 793) (BTree.leaf 760))) (BTree.node (BTree.node (BTree.leaf 833) (BTree.leaf 231)) (BTree.node (BTree.leaf 692) (BTree.leaf 253))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 591) (BTree.leaf 237)) (BTree.node (BTree.leaf 492) (BTree.leaf 551))) (BTree.node (BTree.node (BTree.leaf 68) (BTree.leaf 386)) (BTree.node (BTree.leaf 277) (BTree.leaf 687))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 783) (BTree.leaf 115)) (BTree.node (BTree.leaf 961) (BTree.leaf 676))) (BTree.node (BTree.node (BTree.leaf 878) (BTree.leaf 625)) (BTree.node (BTree.leaf 263) (BTree.leaf 511)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 180) (BTree.leaf 519)) (BTree.node (BTree.leaf 534) (BTree.leaf 509))) (BTree.node (BTree.node (BTree.leaf 270) (BTree.leaf 57)) (BTree.node (BTree.leaf 262) (BTree.leaf 152))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 758) (BTree.leaf 377)) (BTree.node (BTree.leaf 493) (BTree.leaf 922))) (BTree.node (BTree.node (BTree.leaf 710) (BTree.leaf 191)) (BTree.node (BTree.leaf 650) (BTree.leaf 80)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 659) (BTree.leaf 798)) (BTree.node (BTree.leaf 937) (BTree.leaf 379))) (BTree.node (BTree.node (BTree.leaf 295) (BTree.leaf 307)) (BTree.node (BTree.leaf 491) (BTree.leaf 769))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 606) (BTree.leaf 826)) (BTree.node (BTree.leaf 530) (BTree.leaf 743))) (BTree.node (BTree.node (BTree.leaf 515) (BTree.leaf 498)) (BTree.node (BTree.leaf 226) (BTree.leaf 62)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 187) (BTree.leaf 404)) (BTree.node (BTree.leaf 866) (BTree.leaf 861))) (BTree.node (BTree.node (BTree.leaf 139) (BTree.leaf 51)) (BTree.node (BTree.leaf 462) (BTree.leaf 339))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 831) (BTree.leaf 88)) (BTree.node (BTree.leaf 378) (BTree.leaf 245))) (BTree.node (BTree.node (BTree.leaf 782) (BTree.leaf 157)) (BTree.node (BTree.leaf 893) (BTree.leaf 708))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 629) (BTree.leaf 231)) (BTree.node (BTree.leaf 762) (BTree.leaf 684))) (BTree.node (BTree.node (BTree.leaf 916) (BTree.leaf 965)) (BTree.node (BTree.leaf 220) (BTree.leaf 2))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 876) (BTree.leaf 79)) (BTree.node (BTree.leaf 866) (BTree.leaf 753))) (BTree.node (BTree.node (BTree.leaf 84) (BTree.leaf 469)) (BTree.node (BTree.leaf 340) (BTree.leaf 825)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 379) (BTree.leaf 909)) (BTree.node (BTree.leaf 907) (BTree.leaf 888))) (BTree.node (BTree.node (BTree.leaf 13) (BTree.leaf 675)) (BTree.node (BTree.leaf 206) (BTree.leaf 951))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 484) (BTree.leaf 276)) (BTree.node (BTree.leaf 737) (BTree.leaf 672))) (BTree.node (BTree.node (BTree.leaf 321) (BTree.leaf 117)) (BTree.node (BTree.leaf 895) (BTree.leaf 717)))))))))
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 737) (BTree.leaf 498)) (BTree.node (BTree.leaf 608) (BTree.leaf 892))) (BTree.node (BTree.node (BTree.leaf 791) (BTree.leaf 234)) (BTree.node (BTree.leaf 763) (BTree.leaf 918))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 204) (BTree.leaf 496)) (BTree.node (BTree.leaf 874) (BTree.leaf 677))) (BTree.node (BTree.node (BTree.leaf 990) (BTree.leaf 876)) (BTree.node (BTree.leaf 856) (BTree.leaf 765)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 25) (BTree.leaf 367)) (BTree.node (BTree.leaf 454) (BTree.leaf 841))) (BTree.node (BTree.node (BTree.leaf 71) (BTree.leaf 923)) (BTree.node (BTree.leaf 385) (BTree.leaf 873))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 518) (BTree.leaf 4)) (BTree.node (BTree.leaf 426) (BTree.leaf 122))) (BTree.node (BTree.node (BTree.leaf 929) (BTree.leaf 625)) (BTree.node (BTree.leaf 560) (BTree.leaf 794))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 364) (BTree.leaf 898)) (BTree.node (BTree.leaf 935) (BTree.leaf 272))) (BTree.node (BTree.node (BTree.leaf 146) (BTree.leaf 208)) (BTree.node (BTree.leaf 647) (BTree.leaf 378))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 646) (BTree.leaf 0)) (BTree.node (BTree.leaf 904) (BTree.leaf 296))) (BTree.node (BTree.node (BTree.leaf 831) (BTree.leaf 407)) (BTree.node (BTree.leaf 871) (BTree.leaf 923)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 849) (BTree.leaf 158)) (BTree.node (BTree.leaf 182) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 881)) (BTree.node (BTree.leaf 922) (BTree.leaf 244))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 595) (BTree.leaf 805)) (BTree.node (BTree.leaf 631) (BTree.leaf 59))) (BTree.node (BTree.node (BTree.leaf 585) (BTree.leaf 322)) (BTree.node (BTree.leaf 102) (BTree.leaf 972)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 983) (BTree.leaf 943)) (BTree.node (BTree.leaf 603) (BTree.leaf 867))) (BTree.node (BTree.node (BTree.leaf 348) (BTree.leaf 197)) (BTree.node (BTree.leaf 956) (BTree.leaf 327))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 899) (BTree.leaf 262)) (BTree.node (BTree.leaf 653) (BTree.leaf 701))) (BTree.node (BTree.node (BTree.leaf 732) (BTree.leaf 239)) (BTree.node (BTree.leaf 280) (BTree.leaf 53)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 951) (BTree.leaf 179)) (BTree.node (BTree.leaf 78) (BTree.leaf 61))) (BTree.node (BTree.node (BTree.leaf 235) (BTree.leaf 420)) (BTree.node (BTree.leaf 863) (BTree.leaf 969))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 763) (BTree.leaf 453)) (BTree.node (BTree.leaf 547) (BTree.leaf 425))) (BTree.node (BTree.node (BTree.leaf 556) (BTree.leaf 847)) (BTree.node (BTree.leaf 947) (BTree.leaf 965))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 419) (BTree.leaf 47)) (BTree.node (BTree.leaf 861) (BTree.leaf 805))) (BTree.node (BTree.node (BTree.leaf 549) (BTree.leaf 907)) (BTree.node (BTree.leaf 613) (BTree.leaf 914))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 449) (BTree.leaf 93)) (BTree.node (BTree.leaf 785) (BTree.leaf 825))) (BTree.node (BTree.node (BTree.leaf 797) (BTree.leaf 280)) (BTree.node (BTree.leaf 887) (BTree.leaf 128)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 844) (BTree.leaf 996)) (BTree.node (BTree.leaf 731) (BTree.leaf 365))) (BTree.node (BTree.node (BTree.leaf 567) (BTree.leaf 872)) (BTree.node (BTree.leaf 793) (BTree.leaf 125))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 227) (BTree.leaf 504)) (BTree.node (BTree.leaf 728) (BTree.leaf 280))) (BTree.node (BTree.node (BTree.leaf 958) (BTree.leaf 576)) (BTree.node (BTree.leaf 785) (BTree.leaf 943))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 330) (BTree.leaf 621)) (BTree.node (BTree.leaf 477) (BTree.leaf 94))) (BTree.node (BTree.node (BTree.leaf 168) (BTree.leaf 800)) (BTree.node (BTree.leaf 435) (BTree.leaf 585))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 331) (BTree.leaf 341)) (BTree.node (BTree.leaf 64) (BTree.leaf 859))) (BTree.node (BTree.node (BTree.leaf 155) (BTree.leaf 89)) (BTree.node (BTree.leaf 1000) (BTree.leaf 632)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 11) (BTree.leaf 742)) (BTree.node (BTree.leaf 456) (BTree.leaf 134))) (BTree.node (BTree.node (BTree.leaf 714) (BTree.leaf 1008)) (BTree.node (BTree.leaf 986) (BTree.leaf 765))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 846) (BTree.leaf 265)) (BTree.node (BTree.leaf 625) (BTree.leaf 786))) (BTree.node (BTree.node (BTree.leaf 279) (BTree.leaf 382)) (BTree.node (BTree.leaf 411) (BTree.leaf 109))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 640) (BTree.leaf 368)) (BTree.node (BTree.leaf 564) (BTree.leaf 910))) (BTree.node (BTree.node (BTree.leaf 922) (BTree.leaf 344)) (BTree.node (BTree.leaf 39) (BTree.leaf 325))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 711) (BTree.leaf 782)) (BTree.node (BTree.leaf 418) (BTree.leaf 46))) (BTree.node (BTree.node (BTree.leaf 681) (BTree.leaf 689)) (BTree.node (BTree.leaf 369) (BTree.leaf 805)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 175) (BTree.leaf 366)) (BTree.node (BTree.leaf 998) (BTree.leaf 656))) (BTree.node (BTree.node (BTree.leaf 830) (BTree.leaf 56)) (BTree.node (BTree.leaf 889) (BTree.leaf 433))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 799) (BTree.leaf 459)) (BTree.node (BTree.leaf 112) (BTree.leaf 468))) (BTree.node (BTree.node (BTree.leaf 215) (BTree.leaf 341)) (BTree.node (BTree.leaf 247) (BTree.leaf 261)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 762) (BTree.leaf 567)) (BTree.node (BTree.leaf 969) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 731) (BTree.leaf 324)) (BTree.node (BTree.leaf 748) (BTree.leaf 106))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 802) (BTree.leaf 880)) (BTree.node (BTree.leaf 769) (BTree.leaf 237))) (BTree.node (BTree.node (BTree.leaf 273) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 820)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 167) (BTree.leaf 779)) (BTree.node (BTree.leaf 604) (BTree.leaf 428))) (BTree.node (BTree.node (BTree.leaf 663) (BTree.leaf 178)) (BTree.node (BTree.leaf 288) (BTree.leaf 551))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 68) (BTree.leaf 0)) (BTree.node (BTree.leaf 910) (BTree.leaf 686))) (BTree.node (BTree.node (BTree.leaf 681) (BTree.leaf 18)) (BTree.node (BTree.leaf 495) (BTree.leaf 223))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 733) (BTree.leaf 820)) (BTree.node (BTree.leaf 263) (BTree.leaf 511))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 962)) (BTree.node (BTree.leaf 442) (BTree.leaf 901))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 409) (BTree.leaf 206)) (BTree.node (BTree.leaf 815) (BTree.leaf 423))) (BTree.node (BTree.node (BTree.leaf 355) (BTree.leaf 377)) (BTree.node (BTree.leaf 493) (BTree.leaf 0)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 822) (BTree.leaf 480)) (BTree.node (BTree.leaf 977) (BTree.leaf 486))) (BTree.node (BTree.node (BTree.leaf 501) (BTree.leaf 757)) (BTree.node (BTree.leaf 477) (BTree.leaf 414))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 295) (BTree.leaf 307)) (BTree.node (BTree.leaf 0) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 808) (BTree.leaf 682)) (BTree.node (BTree.leaf 533) (BTree.leaf 433))))))))))
  (BTree.node
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 316) (BTree.leaf 48)) (BTree.node (BTree.leaf 709) (BTree.leaf 62))) (BTree.node (BTree.node (BTree.leaf 187) (BTree.leaf 0)) (BTree.node (BTree.leaf 453) (BTree.leaf 852))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 187) (BTree.leaf 505)) (BTree.node (BTree.leaf 672) (BTree.leaf 498))) (BTree.node (BTree.node (BTree.leaf 480) (BTree.leaf 735)) (BTree.node (BTree.leaf 378) (BTree.leaf 245)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 540)) (BTree.node (BTree.leaf 407) (BTree.leaf 927))) (BTree.node (BTree.node (BTree.leaf 114) (BTree.leaf 501)) (BTree.node (BTree.leaf 740) (BTree.leaf 84))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 467) (BTree.leaf 965)) (BTree.node (BTree.leaf 220) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 921) (BTree.leaf 128)) (BTree.node (BTree.leaf 748) (BTree.leaf 740))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 554) (BTree.leaf 753)) (BTree.node (BTree.leaf 774) (BTree.leaf 975))) (BTree.node (BTree.node (BTree.leaf 379) (BTree.leaf 909)) (BTree.node (BTree.leaf 0) (BTree.leaf 616))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 617) (BTree.leaf 60)) (BTree.node (BTree.leaf 427) (BTree.leaf 602))) (BTree.node (BTree.node (BTree.leaf 563) (BTree.leaf 239)) (BTree.node (BTree.leaf 215) (BTree.leaf 672)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 321) (BTree.leaf 0)) (BTree.node (BTree.leaf 336) (BTree.leaf 742))) (BTree.node (BTree.node (BTree.leaf 243) (BTree.leaf 284)) (BTree.node (BTree.leaf 299) (BTree.leaf 501))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 766) (BTree.leaf 584)) (BTree.node (BTree.leaf 763) (BTree.leaf 918))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 942)) (BTree.node (BTree.leaf 694) (BTree.leaf 96)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 221) (BTree.leaf 577)) (BTree.node (BTree.leaf 68) (BTree.leaf 614))) (BTree.node (BTree.node (BTree.leaf 196) (BTree.leaf 367)) (BTree.node (BTree.leaf 454) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 358) (BTree.leaf 861)) (BTree.node (BTree.leaf 621) (BTree.leaf 96))) (BTree.node (BTree.node (BTree.leaf 324) (BTree.leaf 829)) (BTree.node (BTree.leaf 8) (BTree.leaf 289)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 929) (BTree.leaf 625)) (BTree.node (BTree.leaf 0) (BTree.leaf 558))) (BTree.node (BTree.node (BTree.leaf 235) (BTree.leaf 615)) (BTree.node (BTree.leaf 198) (BTree.leaf 748))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 911) (BTree.leaf 140)) (BTree.node (BTree.leaf 369) (BTree.leaf 378))) (BTree.node (BTree.node (BTree.leaf 646) (BTree.leaf 0)) (BTree.node (BTree.leaf 407) (BTree.leaf 136))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 839) (BTree.leaf 407)) (BTree.node (BTree.leaf 871) (BTree.leaf 923))) (BTree.node (BTree.node (BTree.leaf 849) (BTree.leaf 158)) (BTree.node (BTree.leaf 182) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 242)) (BTree.node (BTree.leaf 508) (BTree.leaf 142))) (BTree.node (BTree.node (BTree.leaf 350) (BTree.leaf 234)) (BTree.node (BTree.leaf 834) (BTree.leaf 920)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 551) (BTree.leaf 390)) (BTree.node (BTree.leaf 17) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 767) (BTree.leaf 858)) (BTree.node (BTree.leaf 203) (BTree.leaf 500))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 942) (BTree.leaf 490)) (BTree.node (BTree.leaf 39) (BTree.leaf 860))) (BTree.node (BTree.node (BTree.leaf 318) (BTree.leaf 380)) (BTree.node (BTree.leaf 0) (BTree.leaf 946))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 799) (BTree.leaf 927)) (BTree.node (BTree.leaf 350) (BTree.leaf 899))) (BTree.node (BTree.node (BTree.leaf 958) (BTree.leaf 518)) (BTree.node (BTree.leaf 669) (BTree.leaf 851))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 880) (BTree.leaf 0)) (BTree.node (BTree.leaf 239) (BTree.leaf 80))) (BTree.node (BTree.node (BTree.leaf 698) (BTree.leaf 253)) (BTree.node (BTree.leaf 267) (BTree.leaf 807)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 314) (BTree.leaf 234)) (BTree.node (BTree.leaf 326) (BTree.leaf 329))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 836)) (BTree.node (BTree.leaf 54) (BTree.leaf 891))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 799) (BTree.leaf 57)) (BTree.node (BTree.leaf 816) (BTree.leaf 208))) (BTree.node (BTree.node (BTree.leaf 616) (BTree.leaf 520)) (BTree.node (BTree.leaf 299) (BTree.leaf 0))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 355) (BTree.leaf 81)) (BTree.node (BTree.leaf 847) (BTree.leaf 223))) (BTree.node (BTree.node (BTree.leaf 702) (BTree.leaf 717)) (BTree.node (BTree.leaf 959) (BTree.leaf 643))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 599) (BTree.leaf 818)) (BTree.node (BTree.leaf 0) (BTree.leaf 621))) (BTree.node (BTree.node (BTree.leaf 568) (BTree.leaf 979)) (BTree.node (BTree.leaf 467) (BTree.leaf 798)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 771) (BTree.leaf 955)) (BTree.node (BTree.leaf 439) (BTree.leaf 998))) (BTree.node (BTree.node (BTree.leaf 55) (BTree.leaf 0)) (BTree.node (BTree.leaf 668) (BTree.leaf 430))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 26) (BTree.leaf 744)) (BTree.node (BTree.leaf 219) (BTree.leaf 894))) (BTree.node (BTree.node (BTree.leaf 500) (BTree.leaf 767)) (BTree.node (BTree.leaf 347) (BTree.leaf 984)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 40)) (BTree.node (BTree.leaf 484) (BTree.leaf 787))) (BTree.node (BTree.node (BTree.leaf 293) (BTree.leaf 66)) (BTree.node (BTree.leaf 63) (BTree.leaf 938))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 493) (BTree.leaf 168)) (BTree.node (BTree.leaf 837) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 643) (BTree.leaf 682)) (BTree.node (BTree.leaf 655) (BTree.leaf 231)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 489) (BTree.leaf 660)) (BTree.node (BTree.leaf 819) (BTree.leaf 442))) (BTree.node (BTree.node (BTree.leaf 443) (BTree.leaf 734)) (BTree.node (BTree.leaf 0) (BTree.leaf 853))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 221) (BTree.leaf 666)) (BTree.node (BTree.leaf 945) (BTree.leaf 237))) (BTree.node (BTree.node (BTree.leaf 414) (BTree.leaf 513)) (BTree.node (BTree.leaf 701) (BTree.leaf 344))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 618) (BTree.leaf 0)) (BTree.node (BTree.leaf 339) (BTree.leaf 690))) (BTree.node (BTree.node (BTree.leaf 778) (BTree.leaf 832)) (BTree.node (BTree.leaf 378) (BTree.leaf 547))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 202) (BTree.leaf 976)) (BTree.node (BTree.leaf 989) (BTree.leaf 913))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 706)) (BTree.node (BTree.leaf 37) (BTree.leaf 740)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 602) (BTree.leaf 963)) (BTree.node (BTree.leaf 344) (BTree.leaf 531))) (BTree.node (BTree.node (BTree.leaf 562) (BTree.leaf 599)) (BTree.node (BTree.leaf 666) (BTree.leaf 0))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 418) (BTree.leaf 14)) (BTree.node (BTree.leaf 463) (BTree.leaf 354))) (BTree.node (BTree.node (BTree.leaf 470) (BTree.leaf 483)) (BTree.node (BTree.leaf 969) (BTree.leaf 544)))))))))
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 550) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))) (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 0)) (BTree.node (BTree.leaf 0) (BTree.leaf 0))))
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
private theorem cTree1_depth : cTree1.isDepth 10 = true := by rfl
def cList1 : List Nat := cTree1.toList.take 770
private theorem zgrid1_ok : checkZGridFast zTree1 zGrid1 = true := by decide +kernel
private theorem lift1_ok : checkBernLiftFromZGrid zGrid1 cTree1 = true := by decide +kernel
private def kerRowOk1 (bs : BRowSpec) : Bool := Nat.beq (dotGroupZTree bs.i bs.r bs.t ((List.range 14).map (bScaledZModFast bs)) cTree1 % 1009) 0
private theorem ker1_c0 : ((specsList.drop 0).take 60).all kerRowOk1 = true := by decide +kernel
private theorem ker1_c1 : ((specsList.drop 60).take 60).all kerRowOk1 = true := by decide +kernel
private theorem ker1_c2 : ((specsList.drop 120).take 60).all kerRowOk1 = true := by decide +kernel
private theorem ker1_c3 : ((specsList.drop 180).take 60).all kerRowOk1 = true := by decide +kernel
private theorem ker1_c4 : ((specsList.drop 240).take 60).all kerRowOk1 = true := by decide +kernel
private theorem ker1_c5 : ((specsList.drop 300).take 60).all kerRowOk1 = true := by decide +kernel
private theorem ker1_c6 : ((specsList.drop 360).take 60).all kerRowOk1 = true := by decide +kernel
private theorem ker1_c7 : ((specsList.drop 420).take 48).all kerRowOk1 = true := by decide +kernel
private theorem ker1_tree_chk : checkKernelBSpecTreeFast specsList cTree1 = true := by
  unfold checkKernelBSpecTreeFast; apply List.all_eq_true.mpr; intro bs hbs
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hbs
  have hlen : specsList.length = 468 := specsList_len
  have htake : ∀ lo sz, lo ≤ k → k < lo + sz → ((specsList.drop lo).take sz).all kerRowOk1 = true → kerRowOk1 bs = true := by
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
        exact htake 0 60 (by omega) (by omega) ker1_c0
      ·
        exact htake 60 60 (by omega) (by omega) ker1_c1
    ·
      by_cases h_2_4 : k < 180
      ·
        exact htake 120 60 (by omega) (by omega) ker1_c2
      ·
        exact htake 180 60 (by omega) (by omega) ker1_c3
  ·
    by_cases h_4_8 : k < 360
    ·
      by_cases h_4_6 : k < 300
      ·
        exact htake 240 60 (by omega) (by omega) ker1_c4
      ·
        exact htake 300 60 (by omega) (by omega) ker1_c5
    ·
      by_cases h_6_8 : k < 420
      ·
        exact htake 360 60 (by omega) (by omega) ker1_c6
      ·
        exact htake 420 48 (by omega) (by omega) ker1_c7
private theorem ker1_chk : checkKernelBSpec specsList cList1 = true := checkKernelBSpec_of_treeFast specsList cTree1 cTree1_depth specs_valid ker1_tree_chk
theorem kernel1_ok : reduceMat 1009 rowMatrix *ᵥ kernel1 = 0 := by
  ext r; change (∑ j : Fin 490, (bspecEntry (repSpec r) (cols j) : ZMod 1009) * kernel1 j) = 0
  have hmem : repSpec r ∈ specsList := by unfold repSpec; rw [List.getD_eq_getElem _ _ (by rw [specsList_len]; exact r.isLt)]; exact List.getElem_mem _
  have hd := Nat.beq_eq.mp (List.all_eq_true.mp ker1_chk _ hmem)
  exact row_zero_of_dotGroupZ cols cols_par cols_ub (repSpec r) (specs_t_lt r) (specs_den_ne r) cList1 kernel1 (bernLift_eq_of_zGrid zTree1 zGrid1 cTree1 zTree1_depth cTree1_depth zgrid1_ok lift1_ok) hd
def poly1 : List Nat := [0,0,609,0,80,0,494,0,251,0,395,0,119,0,13,0,558,0,582,0,973,0,439,0,377,0,802,0,501,0,613,0,959,0,292]
def poly1Rev : List Nat := [292,0,959,0,613,0,501,0,802,0,377,0,439,0,973,0,582,0,558,0,13,0,119,0,395,0,251,0,494,0,80,0,609,0,0]

end
end Conjectures.Erdos.P931.IntegerBernsteinK5L3D2
