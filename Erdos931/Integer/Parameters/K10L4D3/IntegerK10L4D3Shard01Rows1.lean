module
public import Erdos931.Integer.Parameters.K10L4D3.IntegerK10L4D3Shard00Rows0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK10L4D3
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def rowRow25 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (5:ℤ)
    else
      (125:ℤ))
    else
      (if j.val < 18 then
      (3125:ℤ)
    else
      (78125:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (1953125:ℤ)
    else
      (48828125:ℤ))
    else
      (if j.val < 22 then
      (5:ℤ)
    else
      (125:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (3125:ℤ)
    else
      (-645120:ℤ))
    else
      (if j.val < 26 then
      (-16128000:ℤ)
    else
      (-403200000:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (-10080000000:ℤ)
    else
      (-252000000000:ℤ))
    else
      (if j.val < 30 then
      (-6300000000000:ℤ)
    else
      (-157500000000000:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (-3937500000000000:ℤ)
    else
      (-645120:ℤ))
    else
      (if j.val < 34 then
      (-16128000:ℤ)
    else
      (-403200000:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (-10080000000:ℤ)
    else
      (-252000000000:ℤ))
    else
      (if j.val < 38 then
      (-645120:ℤ)
    else
      (-16128000:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (1560674304000:ℤ)
    else
      (39016857600000:ℤ))
    else
      (if j.val < 42 then
      (975421440000000:ℤ)
    else
      (24385536000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (609638400000000000:ℤ)
    else
      (15240960000000000000:ℤ))
    else
      (if j.val < 46 then
      (1560674304000:ℤ)
    else
      (39016857600000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (975421440000000:ℤ)
    else
      (-134242960932864000:ℤ))
    else
      (if j.val < 50 then
      (-3356074023321600000:ℤ)
    else
      (-83901850583040000000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (-2097546264576000000000:ℤ)
    else
      (-52438656614400000000000:ℤ))
    else
      (if j.val < 54 then
      (-1310966415360000000000000:ℤ)
    else
      (-32774160384000000000000000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (-819354009600000000000000000:ℤ)
    else
      (-134242960932864000:ℤ))
    else
      (if j.val < 58 then
      (-3356074023321600000:ℤ)
    else
      (-83901850583040000000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (-2097546264576000000000:ℤ)
    else
      (-52438656614400000000000:ℤ))
    else
      (if j.val < 62 then
      (-134242960932864000:ℤ)
    else
      (-3356074023321600000:ℤ)))))))
def rowRow26 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (15625:ℤ)
    else
      (390625:ℤ))
    else
      (if j.val < 6 then
      (9765625:ℤ)
    else
      (244140625:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 10 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (15625:ℤ)
    else
      (390625:ℤ))
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (25:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-3225600:ℤ)
    else
      (-80640000:ℤ))
    else
      (if j.val < 18 then
      (-2016000000:ℤ)
    else
      (-50400000000:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-1260000000000:ℤ)
    else
      (-31500000000000:ℤ))
    else
      (if j.val < 22 then
      (-3225600:ℤ)
    else
      (-80640000:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-2016000000:ℤ)
    else
      (416179814400:ℤ))
    else
      (if j.val < 26 then
      (10404495360000:ℤ)
    else
      (260112384000000:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (6502809600000000:ℤ)
    else
      (162570240000000000:ℤ))
    else
      (if j.val < 30 then
      (4064256000000000000:ℤ)
    else
      (101606400000000000000:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (2540160000000000000000:ℤ)
    else
      (416179814400:ℤ))
    else
      (if j.val < 34 then
      (10404495360000:ℤ)
    else
      (260112384000000:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (6502809600000000:ℤ)
    else
      (162570240000000000:ℤ))
    else
      (if j.val < 38 then
      (416179814400:ℤ)
    else
      (10404495360000:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-1342429609328640000:ℤ)
    else
      (-33560740233216000000:ℤ))
    else
      (if j.val < 42 then
      (-839018505830400000000:ℤ)
    else
      (-20975462645760000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-524386566144000000000000:ℤ)
    else
      (-13109664153600000000000000:ℤ))
    else
      (if j.val < 46 then
      (-1342429609328640000:ℤ)
    else
      (-33560740233216000000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-839018505830400000000:ℤ)
    else
      (173205637914018447360000:ℤ))
    else
      (if j.val < 50 then
      (4330140947850461184000000:ℤ)
    else
      (108253523696261529600000000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (2706338092406538240000000000:ℤ)
    else
      (67658452310163456000000000000:ℤ))
    else
      (if j.val < 54 then
      (1691461307754086400000000000000:ℤ)
    else
      (42286532693852160000000000000000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (1057163317346304000000000000000000:ℤ)
    else
      (173205637914018447360000:ℤ))
    else
      (if j.val < 58 then
      (4330140947850461184000000:ℤ)
    else
      (108253523696261529600000000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (2706338092406538240000000000:ℤ)
    else
      (67658452310163456000000000000:ℤ))
    else
      (if j.val < 62 then
      (173205637914018447360000:ℤ)
    else
      (4330140947850461184000000:ℤ)))))))
def rowRow27 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (15625:ℤ)
    else
      (390625:ℤ))
    else
      (if j.val < 6 then
      (9765625:ℤ)
    else
      (244140625:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 10 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (15625:ℤ)
    else
      (390625:ℤ))
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (25:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-806400:ℤ)
    else
      (-20160000:ℤ))
    else
      (if j.val < 18 then
      (-504000000:ℤ)
    else
      (-12600000000:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-315000000000:ℤ)
    else
      (-7875000000000:ℤ))
    else
      (if j.val < 22 then
      (-806400:ℤ)
    else
      (-20160000:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-504000000:ℤ)
    else
      (26011238400:ℤ))
    else
      (if j.val < 26 then
      (650280960000:ℤ)
    else
      (16257024000000:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (406425600000000:ℤ)
    else
      (10160640000000000:ℤ))
    else
      (if j.val < 30 then
      (254016000000000000:ℤ)
    else
      (6350400000000000000:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (158760000000000000000:ℤ)
    else
      (26011238400:ℤ))
    else
      (if j.val < 34 then
      (650280960000:ℤ)
    else
      (16257024000000:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (406425600000000:ℤ)
    else
      (10160640000000000:ℤ))
    else
      (if j.val < 38 then
      (26011238400:ℤ)
    else
      (650280960000:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-20975462645760000:ℤ)
    else
      (-524386566144000000:ℤ))
    else
      (if j.val < 42 then
      (-13109664153600000000:ℤ)
    else
      (-327741603840000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-8193540096000000000000:ℤ)
    else
      (-204838502400000000000000:ℤ))
    else
      (if j.val < 46 then
      (-20975462645760000:ℤ)
    else
      (-524386566144000000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-13109664153600000000:ℤ)
    else
      (676584523101634560000:ℤ))
    else
      (if j.val < 50 then
      (16914613077540864000000:ℤ)
    else
      (422865326938521600000000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (10571633173463040000000000:ℤ)
    else
      (264290829336576000000000000:ℤ))
    else
      (if j.val < 54 then
      (6607270733414400000000000000:ℤ)
    else
      (165181768335360000000000000000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (4129544208384000000000000000000:ℤ)
    else
      (676584523101634560000:ℤ))
    else
      (if j.val < 58 then
      (16914613077540864000000:ℤ)
    else
      (422865326938521600000000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (10571633173463040000000000:ℤ)
    else
      (264290829336576000000000000:ℤ))
    else
      (if j.val < 62 then
      (676584523101634560000:ℤ)
    else
      (16914613077540864000000:ℤ)))))))
def rowRow28 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (2:ℤ))
    else
      (if j.val < 10 then
      (50:ℤ)
    else
      (1250:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (31250:ℤ)
    else
      (781250:ℤ))
    else
      (if j.val < 14 then
      (4:ℤ)
    else
      (100:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-1612800:ℤ)
    else
      (-40320000:ℤ))
    else
      (if j.val < 18 then
      (-1008000000:ℤ)
    else
      (-25200000000:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-630000000000:ℤ)
    else
      (-15750000000000:ℤ))
    else
      (if j.val < 22 then
      (-4838400:ℤ)
    else
      (-120960000:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-3024000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (208089907200:ℤ))
    else
      (if j.val < 34 then
      (5202247680000:ℤ)
    else
      (130056192000000:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (3251404800000000:ℤ)
    else
      (81285120000000000:ℤ))
    else
      (if j.val < 38 then
      (416179814400:ℤ)
    else
      (10404495360000:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-167803701166080000:ℤ)
    else
      (-4195092529152000000:ℤ))
    else
      (if j.val < 42 then
      (-104877313228800000000:ℤ)
    else
      (-2621932830720000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-65548320768000000000000:ℤ)
    else
      (-1638708019200000000000000:ℤ))
    else
      (if j.val < 46 then
      (-503411103498240000:ℤ)
    else
      (-12585277587456000000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-314631939686400000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 54 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (0:ℤ)
    else
      (21650704739252305920000:ℤ))
    else
      (if j.val < 58 then
      (541267618481307648000000:ℤ)
    else
      (13531690462032691200000000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (338292261550817280000000000:ℤ)
    else
      (8457306538770432000000000000:ℤ))
    else
      (if j.val < 62 then
      (43301409478504611840000:ℤ)
    else
      (1082535236962615296000000:ℤ)))))))
def rowRow29 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (15625:ℤ)
    else
      (390625:ℤ))
    else
      (if j.val < 6 then
      (9765625:ℤ)
    else
      (244140625:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 10 then
      (225:ℤ)
    else
      (5625:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (140625:ℤ)
    else
      (3515625:ℤ))
    else
      (if j.val < 14 then
      (81:ℤ)
    else
      (2025:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (1612800:ℤ)
    else
      (40320000:ℤ))
    else
      (if j.val < 18 then
      (1008000000:ℤ)
    else
      (25200000000:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (630000000000:ℤ)
    else
      (15750000000000:ℤ))
    else
      (if j.val < 22 then
      (14515200:ℤ)
    else
      (362880000:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (9072000000:ℤ)
    else
      (11560550400:ℤ))
    else
      (if j.val < 26 then
      (289013760000:ℤ)
    else
      (7225344000000:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (180633600000000:ℤ)
    else
      (4515840000000000:ℤ))
    else
      (if j.val < 30 then
      (112896000000000000:ℤ)
    else
      (2822400000000000000:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (70560000000000000000:ℤ)
    else
      (104044953600:ℤ))
    else
      (if j.val < 34 then
      (2601123840000:ℤ)
    else
      (65028096000000:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (1625702400000000:ℤ)
    else
      (40642560000000000:ℤ))
    else
      (if j.val < 38 then
      (936404582400:ℤ)
    else
      (23410114560000:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (18644855685120000:ℤ)
    else
      (466121392128000000:ℤ))
    else
      (if j.val < 42 then
      (11653034803200000000:ℤ)
    else
      (291325870080000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (7283146752000000000000:ℤ)
    else
      (182078668800000000000000:ℤ))
    else
      (if j.val < 46 then
      (167803701166080000:ℤ)
    else
      (4195092529152000000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (104877313228800000000:ℤ)
    else
      (133646325550940160000:ℤ))
    else
      (if j.val < 50 then
      (3341158138773504000000:ℤ)
    else
      (83528953469337600000000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (2088223836733440000000000:ℤ)
    else
      (52205595918336000000000000:ℤ))
    else
      (if j.val < 54 then
      (1305139897958400000000000000:ℤ)
    else
      (32628497448960000000000000000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (815712436224000000000000000000:ℤ)
    else
      (1202816929958461440000:ℤ))
    else
      (if j.val < 58 then
      (30070423248961536000000:ℤ)
    else
      (751760581224038400000000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (18794014530600960000000000:ℤ)
    else
      (469850363265024000000000000:ℤ))
    else
      (if j.val < 62 then
      (10825352369626152960000:ℤ)
    else
      (270633809240653824000000:ℤ)))))))
def rowRow30 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (15:ℤ)
    else
      (375:ℤ))
    else
      (if j.val < 18 then
      (9375:ℤ)
    else
      (234375:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (5859375:ℤ)
    else
      (146484375:ℤ))
    else
      (if j.val < 22 then
      (135:ℤ)
    else
      (3375:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (84375:ℤ)
    else
      (215040:ℤ))
    else
      (if j.val < 26 then
      (5376000:ℤ)
    else
      (134400000:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (3360000000:ℤ)
    else
      (84000000000:ℤ))
    else
      (if j.val < 30 then
      (2100000000000:ℤ)
    else
      (52500000000000:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (1312500000000000:ℤ)
    else
      (1935360:ℤ))
    else
      (if j.val < 34 then
      (48384000:ℤ)
    else
      (1209600000:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (30240000000:ℤ)
    else
      (756000000000:ℤ))
    else
      (if j.val < 38 then
      (17418240:ℤ)
    else
      (435456000:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (520224768000:ℤ)
    else
      (13005619200000:ℤ))
    else
      (if j.val < 42 then
      (325140480000000:ℤ)
    else
      (8128512000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (203212800000000000:ℤ)
    else
      (5080320000000000000:ℤ))
    else
      (if j.val < 46 then
      (4682022912000:ℤ)
    else
      (117050572800000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (2926264320000000:ℤ)
    else
      (4971961516032000:ℤ))
    else
      (if j.val < 50 then
      (124299037900800000:ℤ)
    else
      (3107475947520000000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (77686898688000000000:ℤ)
    else
      (1942172467200000000000:ℤ))
    else
      (if j.val < 54 then
      (48554311680000000000000:ℤ)
    else
      (1213857792000000000000000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (30346444800000000000000000:ℤ)
    else
      (44747653644288000:ℤ))
    else
      (if j.val < 58 then
      (1118691341107200000:ℤ)
    else
      (27967283527680000000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (699182088192000000000:ℤ)
    else
      (17479552204800000000000:ℤ))
    else
      (if j.val < 62 then
      (402728882798592000:ℤ)
    else
      (10068222069964800000:ℤ)))))))
def rowRow31 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (15625:ℤ)
    else
      (390625:ℤ))
    else
      (if j.val < 6 then
      (9765625:ℤ)
    else
      (244140625:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 10 then
      (225:ℤ)
    else
      (5625:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (140625:ℤ)
    else
      (3515625:ℤ))
    else
      (if j.val < 14 then
      (81:ℤ)
    else
      (2025:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (3225600:ℤ)
    else
      (80640000:ℤ))
    else
      (if j.val < 18 then
      (2016000000:ℤ)
    else
      (50400000000:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (1260000000000:ℤ)
    else
      (31500000000000:ℤ))
    else
      (if j.val < 22 then
      (29030400:ℤ)
    else
      (725760000:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (18144000000:ℤ)
    else
      (46242201600:ℤ))
    else
      (if j.val < 26 then
      (1156055040000:ℤ)
    else
      (28901376000000:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (722534400000000:ℤ)
    else
      (18063360000000000:ℤ))
    else
      (if j.val < 30 then
      (451584000000000000:ℤ)
    else
      (11289600000000000000:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (282240000000000000000:ℤ)
    else
      (416179814400:ℤ))
    else
      (if j.val < 34 then
      (10404495360000:ℤ)
    else
      (260112384000000:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (6502809600000000:ℤ)
    else
      (162570240000000000:ℤ))
    else
      (if j.val < 38 then
      (3745618329600:ℤ)
    else
      (93640458240000:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (149158845480960000:ℤ)
    else
      (3728971137024000000:ℤ))
    else
      (if j.val < 42 then
      (93224278425600000000:ℤ)
    else
      (2330606960640000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (58265174016000000000000:ℤ)
    else
      (1456629350400000000000000:ℤ))
    else
      (if j.val < 46 then
      (1342429609328640000:ℤ)
    else
      (33560740233216000000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (839018505830400000000:ℤ)
    else
      (2138341208815042560000:ℤ))
    else
      (if j.val < 50 then
      (53458530220376064000000:ℤ)
    else
      (1336463255509401600000000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (33411581387735040000000000:ℤ)
    else
      (835289534693376000000000000:ℤ))
    else
      (if j.val < 54 then
      (20882238367334400000000000000:ℤ)
    else
      (522055959183360000000000000000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (13051398979584000000000000000000:ℤ)
    else
      (19245070879335383040000:ℤ))
    else
      (if j.val < 58 then
      (481126771983384576000000:ℤ)
    else
      (12028169299584614400000000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (300704232489615360000000000:ℤ)
    else
      (7517605812240384000000000000:ℤ))
    else
      (if j.val < 62 then
      (173205637914018447360000:ℤ)
    else
      (4330140947850461184000000:ℤ)))))))
def rowRow32 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (15625:ℤ)
    else
      (390625:ℤ))
    else
      (if j.val < 6 then
      (9765625:ℤ)
    else
      (244140625:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 10 then
      (225:ℤ)
    else
      (5625:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (140625:ℤ)
    else
      (3515625:ℤ))
    else
      (if j.val < 14 then
      (81:ℤ)
    else
      (2025:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (806400:ℤ)
    else
      (20160000:ℤ))
    else
      (if j.val < 18 then
      (504000000:ℤ)
    else
      (12600000000:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (315000000000:ℤ)
    else
      (7875000000000:ℤ))
    else
      (if j.val < 22 then
      (7257600:ℤ)
    else
      (181440000:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (4536000000:ℤ)
    else
      (2890137600:ℤ))
    else
      (if j.val < 26 then
      (72253440000:ℤ)
    else
      (1806336000000:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (45158400000000:ℤ)
    else
      (1128960000000000:ℤ))
    else
      (if j.val < 30 then
      (28224000000000000:ℤ)
    else
      (705600000000000000:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (17640000000000000000:ℤ)
    else
      (26011238400:ℤ))
    else
      (if j.val < 34 then
      (650280960000:ℤ)
    else
      (16257024000000:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (406425600000000:ℤ)
    else
      (10160640000000000:ℤ))
    else
      (if j.val < 38 then
      (234101145600:ℤ)
    else
      (5852528640000:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (2330606960640000:ℤ)
    else
      (58265174016000000:ℤ))
    else
      (if j.val < 42 then
      (1456629350400000000:ℤ)
    else
      (36415733760000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (910393344000000000000:ℤ)
    else
      (22759833600000000000000:ℤ))
    else
      (if j.val < 46 then
      (20975462645760000:ℤ)
    else
      (524386566144000000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (13109664153600000000:ℤ)
    else
      (8352895346933760000:ℤ))
    else
      (if j.val < 50 then
      (208822383673344000000:ℤ)
    else
      (5220559591833600000000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (130513989795840000000000:ℤ)
    else
      (3262849744896000000000000:ℤ))
    else
      (if j.val < 54 then
      (81571243622400000000000000:ℤ)
    else
      (2039281090560000000000000000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (50982027264000000000000000000:ℤ)
    else
      (75176058122403840000:ℤ))
    else
      (if j.val < 58 then
      (1879401453060096000000:ℤ)
    else
      (46985036326502400000000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (1174625908162560000000000:ℤ)
    else
      (29365647704064000000000000:ℤ))
    else
      (if j.val < 62 then
      (676584523101634560000:ℤ)
    else
      (16914613077540864000000:ℤ)))))))
def rowRow33 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (6:ℤ))
    else
      (if j.val < 10 then
      (150:ℤ)
    else
      (3750:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (93750:ℤ)
    else
      (2343750:ℤ))
    else
      (if j.val < 14 then
      (108:ℤ)
    else
      (2700:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (537600:ℤ)
    else
      (13440000:ℤ))
    else
      (if j.val < 18 then
      (336000000:ℤ)
    else
      (8400000000:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (210000000000:ℤ)
    else
      (5250000000000:ℤ))
    else
      (if j.val < 22 then
      (14515200:ℤ)
    else
      (362880000:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (9072000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (69363302400:ℤ))
    else
      (if j.val < 34 then
      (1734082560000:ℤ)
    else
      (43352064000000:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (1083801600000000:ℤ)
    else
      (27095040000000000:ℤ))
    else
      (if j.val < 38 then
      (1248539443200:ℤ)
    else
      (31213486080000:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (6214951895040000:ℤ)
    else
      (155373797376000000:ℤ))
    else
      (if j.val < 42 then
      (3884344934400000000:ℤ)
    else
      (97108623360000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (2427715584000000000000:ℤ)
    else
      (60692889600000000000000:ℤ))
    else
      (if j.val < 46 then
      (167803701166080000:ℤ)
    else
      (4195092529152000000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (104877313228800000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 54 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (0:ℤ)
    else
      (801877953305640960000:ℤ))
    else
      (if j.val < 58 then
      (20046948832641024000000:ℤ)
    else
      (501173720816025600000000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (12529343020400640000000000:ℤ)
    else
      (313233575510016000000000000:ℤ))
    else
      (if j.val < 62 then
      (14433803159501537280000:ℤ)
    else
      (360845078987538432000000:ℤ)))))))
def rowRow34 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (10:ℤ)
    else
      (500:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (18750:ℤ)
    else
      (625000:ℤ))
    else
      (if j.val < 6 then
      (19531250:ℤ)
    else
      (585937500:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (17089843750:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (10:ℤ)
    else
      (500:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (18750:ℤ)
    else
      (625000:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (10:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-322560:ℤ)
    else
      (-24192000:ℤ))
    else
      (if j.val < 18 then
      (-1008000000:ℤ)
    else
      (-35280000000:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-1134000000000:ℤ)
    else
      (-34650000000000:ℤ))
    else
      (if j.val < 22 then
      (-322560:ℤ)
    else
      (-24192000:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-1008000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (1040449536000:ℤ)
    else
      (52022476800000:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (1950842880000000:ℤ)
    else
      (65028096000000000:ℤ))
    else
      (if j.val < 30 then
      (2032128000000000000:ℤ)
    else
      (60963840000000000000:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (1778112000000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (1040449536000:ℤ)
    else
      (52022476800000:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (1950842880000000:ℤ)
    else
      (65028096000000000:ℤ))
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (1040449536000:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-33560740233216000:ℤ)
    else
      (-2517055517491200000:ℤ))
    else
      (if j.val < 42 then
      (-104877313228800000000:ℤ)
    else
      (-3670705963008000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-117986977382400000000000:ℤ)
    else
      (-3605157642240000000000000:ℤ))
    else
      (if j.val < 46 then
      (-33560740233216000:ℤ)
    else
      (-2517055517491200000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-104877313228800000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (108253523696261529600000:ℤ)
    else
      (5412676184813076480000000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (202975356930490368000000000:ℤ)
    else
      (6765845231016345600000000000:ℤ))
    else
      (if j.val < 54 then
      (211432663469260800000000000000:ℤ)
    else
      (6342979904077824000000000000000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (185003580535603200000000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 58 then
      (108253523696261529600000:ℤ)
    else
      (5412676184813076480000000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (202975356930490368000000000:ℤ)
    else
      (6765845231016345600000000000:ℤ))
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (108253523696261529600000:ℤ)))))))
def rowRow35 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (10:ℤ)
    else
      (500:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (18750:ℤ)
    else
      (625000:ℤ))
    else
      (if j.val < 6 then
      (19531250:ℤ)
    else
      (585937500:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (17089843750:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (90:ℤ)
    else
      (4500:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (168750:ℤ)
    else
      (5625000:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (810:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (322560:ℤ)
    else
      (24192000:ℤ))
    else
      (if j.val < 18 then
      (1008000000:ℤ)
    else
      (35280000000:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (1134000000000:ℤ)
    else
      (34650000000000:ℤ))
    else
      (if j.val < 22 then
      (2903040:ℤ)
    else
      (217728000:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (9072000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (115605504000:ℤ)
    else
      (5780275200000:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (216760320000000:ℤ)
    else
      (7225344000000000:ℤ))
    else
      (if j.val < 30 then
      (225792000000000000:ℤ)
    else
      (6773760000000000000:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (197568000000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (1040449536000:ℤ)
    else
      (52022476800000:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (1950842880000000:ℤ)
    else
      (65028096000000000:ℤ))
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (9364045824000:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (3728971137024000:ℤ)
    else
      (279672835276800000:ℤ))
    else
      (if j.val < 42 then
      (11653034803200000000:ℤ)
    else
      (407856218112000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (13109664153600000000000:ℤ)
    else
      (400573071360000000000000:ℤ))
    else
      (if j.val < 46 then
      (33560740233216000:ℤ)
    else
      (2517055517491200000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (104877313228800000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (1336463255509401600000:ℤ)
    else
      (66823162775470080000000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (2505868604080128000000000:ℤ)
    else
      (83528953469337600000000000:ℤ))
    else
      (if j.val < 54 then
      (2610279795916800000000000000:ℤ)
    else
      (78308393877504000000000000000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (2283994821427200000000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 58 then
      (12028169299584614400000:ℤ)
    else
      (601408464979230720000000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (22552817436721152000000000:ℤ)
    else
      (751760581224038400000000000:ℤ))
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (108253523696261529600000:ℤ)))))))
def rowRow36 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (49:ℤ)
    else
      (2401:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (117649:ℤ)
    else
      (5764801:ℤ))
    else
      (if j.val < 6 then
      (282475249:ℤ)
    else
      (13841287201:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (678223072849:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 10 then
      (49:ℤ)
    else
      (2401:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (117649:ℤ)
    else
      (5764801:ℤ))
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (49:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (9031680:ℤ)
    else
      (442552320:ℤ))
    else
      (if j.val < 18 then
      (21685063680:ℤ)
    else
      (1062568120320:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (52065837895680:ℤ)
    else
      (2551226056888320:ℤ))
    else
      (if j.val < 22 then
      (9031680:ℤ)
    else
      (442552320:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (21685063680:ℤ)
    else
      (1664719257600:ℤ))
    else
      (if j.val < 26 then
      (81571243622400:ℤ)
    else
      (3996990937497600:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (195852555937382400:ℤ)
    else
      (9596775240931737600:ℤ))
    else
      (if j.val < 30 then
      (470241986805655142400:ℤ)
    else
      (23041857353477101977600:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (1129051010320377996902400:ℤ)
    else
      (1664719257600:ℤ))
    else
      (if j.val < 34 then
      (81571243622400:ℤ)
    else
      (3996990937497600:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (195852555937382400:ℤ)
    else
      (9596775240931737600:ℤ))
    else
      (if j.val < 38 then
      (1664719257600:ℤ)
    else
      (81571243622400:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (15035211624480768000:ℤ)
    else
      (736725369599557632000:ℤ))
    else
      (if j.val < 42 then
      (36099543110378323968000:ℤ)
    else
      (1768877612408537874432000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (86675003008018355847168000:ℤ)
    else
      (4247075147392899436511232000:ℤ))
    else
      (if j.val < 46 then
      (15035211624480768000:ℤ)
    else
      (736725369599557632000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (36099543110378323968000:ℤ)
    else
      (2771290206624295157760000:ℤ))
    else
      (if j.val < 50 then
      (135793220124590462730240000:ℤ)
    else
      (6653867786104932673781760000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (326039521519141701015306240000:ℤ)
    else
      (15975936554437943349750005760000:ℤ))
    else
      (if j.val < 54 then
      (782820891167459224137750282240000:ℤ)
    else
      (38358223667205501982749763829760000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (1879552959693069597154738427658240000:ℤ)
    else
      (2771290206624295157760000:ℤ))
    else
      (if j.val < 58 then
      (135793220124590462730240000:ℤ)
    else
      (6653867786104932673781760000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (326039521519141701015306240000:ℤ)
    else
      (15975936554437943349750005760000:ℤ))
    else
      (if j.val < 62 then
      (2771290206624295157760000:ℤ)
    else
      (135793220124590462730240000:ℤ)))))))
def rowRow37 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (7:ℤ)
    else
      (343:ℤ))
    else
      (if j.val < 18 then
      (16807:ℤ)
    else
      (823543:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (40353607:ℤ)
    else
      (1977326743:ℤ))
    else
      (if j.val < 22 then
      (7:ℤ)
    else
      (343:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (16807:ℤ)
    else
      (2580480:ℤ))
    else
      (if j.val < 26 then
      (126443520:ℤ)
    else
      (6195732480:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (303590891520:ℤ)
    else
      (14875953684480:ℤ))
    else
      (if j.val < 30 then
      (728921730539520:ℤ)
    else
      (35717164796436480:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (1750141075025387520:ℤ)
    else
      (2580480:ℤ))
    else
      (if j.val < 34 then
      (126443520:ℤ)
    else
      (6195732480:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (303590891520:ℤ)
    else
      (14875953684480:ℤ))
    else
      (if j.val < 38 then
      (2580480:ℤ)
    else
      (126443520:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (34959104409600:ℤ)
    else
      (1712996116070400:ℤ))
    else
      (if j.val < 42 then
      (83936809687449600:ℤ)
    else
      (4112903674685030400:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (201532280059566489600:ℤ)
    else
      (9875081722918757990400:ℤ))
    else
      (if j.val < 46 then
      (34959104409600:ℤ)
    else
      (1712996116070400:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (83936809687449600:ℤ)
    else
      (8591549499703296000:ℤ))
    else
      (if j.val < 50 then
      (420985925485461504000:ℤ)
    else
      (20628310348787613696000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (1010787207090593071104000:ℤ)
    else
      (49528573147439060484096000:ℤ))
    else
      (if j.val < 54 then
      (2426900084224513963720704000:ℤ)
    else
      (118918104127001184222314496000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (5826987102223058026893410304000:ℤ)
    else
      (8591549499703296000:ℤ))
    else
      (if j.val < 58 then
      (420985925485461504000:ℤ)
    else
      (20628310348787613696000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (1010787207090593071104000:ℤ)
    else
      (49528573147439060484096000:ℤ))
    else
      (if j.val < 62 then
      (8591549499703296000:ℤ)
    else
      (420985925485461504000:ℤ)))))))
def rowRow38 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (49:ℤ)
    else
      (2401:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (117649:ℤ)
    else
      (5764801:ℤ))
    else
      (if j.val < 6 then
      (282475249:ℤ)
    else
      (13841287201:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (678223072849:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 10 then
      (49:ℤ)
    else
      (2401:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (117649:ℤ)
    else
      (5764801:ℤ))
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (49:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (18063360:ℤ)
    else
      (885104640:ℤ))
    else
      (if j.val < 18 then
      (43370127360:ℤ)
    else
      (2125136240640:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (104131675791360:ℤ)
    else
      (5102452113776640:ℤ))
    else
      (if j.val < 22 then
      (18063360:ℤ)
    else
      (885104640:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (43370127360:ℤ)
    else
      (6658877030400:ℤ))
    else
      (if j.val < 26 then
      (326284974489600:ℤ)
    else
      (15987963749990400:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (783410223749529600:ℤ)
    else
      (38387100963726950400:ℤ))
    else
      (if j.val < 30 then
      (1880967947222620569600:ℤ)
    else
      (92167429413908407910400:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (4516204041281511987609600:ℤ)
    else
      (6658877030400:ℤ))
    else
      (if j.val < 34 then
      (326284974489600:ℤ)
    else
      (15987963749990400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (783410223749529600:ℤ)
    else
      (38387100963726950400:ℤ))
    else
      (if j.val < 38 then
      (6658877030400:ℤ)
    else
      (326284974489600:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (120281692995846144000:ℤ)
    else
      (5893802956796461056000:ℤ))
    else
      (if j.val < 42 then
      (288796344883026591744000:ℤ)
    else
      (14151020899268302995456000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (693400024064146846777344000:ℤ)
    else
      (33976601179143195492089856000:ℤ))
    else
      (if j.val < 46 then
      (120281692995846144000:ℤ)
    else
      (5893802956796461056000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (288796344883026591744000:ℤ)
    else
      (44340643305988722524160000:ℤ))
    else
      (if j.val < 50 then
      (2172691521993447403683840000:ℤ)
    else
      (106461884577678922780508160000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (5216632344306267216244899840000:ℤ)
    else
      (255614984871007093596000092160000:ℤ))
    else
      (if j.val < 54 then
      (12525134258679347586204004515840000:ℤ)
    else
      (613731578675288031723996221276160000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (30072847355089113554475814842531840000:ℤ)
    else
      (44340643305988722524160000:ℤ))
    else
      (if j.val < 58 then
      (2172691521993447403683840000:ℤ)
    else
      (106461884577678922780508160000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (5216632344306267216244899840000:ℤ)
    else
      (255614984871007093596000092160000:ℤ))
    else
      (if j.val < 62 then
      (44340643305988722524160000:ℤ)
    else
      (2172691521993447403683840000:ℤ)))))))
def rowRow39 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (49:ℤ)
    else
      (2401:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (117649:ℤ)
    else
      (5764801:ℤ))
    else
      (if j.val < 6 then
      (282475249:ℤ)
    else
      (13841287201:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (678223072849:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 10 then
      (49:ℤ)
    else
      (2401:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (117649:ℤ)
    else
      (5764801:ℤ))
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (49:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (4515840:ℤ)
    else
      (221276160:ℤ))
    else
      (if j.val < 18 then
      (10842531840:ℤ)
    else
      (531284060160:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (26032918947840:ℤ)
    else
      (1275613028444160:ℤ))
    else
      (if j.val < 22 then
      (4515840:ℤ)
    else
      (221276160:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (10842531840:ℤ)
    else
      (416179814400:ℤ))
    else
      (if j.val < 26 then
      (20392810905600:ℤ)
    else
      (999247734374400:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (48963138984345600:ℤ)
    else
      (2399193810232934400:ℤ))
    else
      (if j.val < 30 then
      (117560496701413785600:ℤ)
    else
      (5760464338369275494400:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (282262752580094499225600:ℤ)
    else
      (416179814400:ℤ))
    else
      (if j.val < 34 then
      (20392810905600:ℤ)
    else
      (999247734374400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (48963138984345600:ℤ)
    else
      (2399193810232934400:ℤ))
    else
      (if j.val < 38 then
      (416179814400:ℤ)
    else
      (20392810905600:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (1879401453060096000:ℤ)
    else
      (92090671199944704000:ℤ))
    else
      (if j.val < 42 then
      (4512442888797290496000:ℤ)
    else
      (221109701551067234304000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (10834375376002294480896000:ℤ)
    else
      (530884393424112429563904000:ℤ))
    else
      (if j.val < 46 then
      (1879401453060096000:ℤ)
    else
      (92090671199944704000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (4512442888797290496000:ℤ)
    else
      (173205637914018447360000:ℤ))
    else
      (if j.val < 50 then
      (8487076257786903920640000:ℤ)
    else
      (415866736631558292111360000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (20377470094946356313456640000:ℤ)
    else
      (998496034652371459359375360000:ℤ))
    else
      (if j.val < 54 then
      (48926305697966201508609392640000:ℤ)
    else
      (2397388979200343873921860239360000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (117472059980816849822171151728640000:ℤ)
    else
      (173205637914018447360000:ℤ))
    else
      (if j.val < 58 then
      (8487076257786903920640000:ℤ)
    else
      (415866736631558292111360000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (20377470094946356313456640000:ℤ)
    else
      (998496034652371459359375360000:ℤ))
    else
      (if j.val < 62 then
      (173205637914018447360000:ℤ)
    else
      (8487076257786903920640000:ℤ)))))))
def rowRow40 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (2:ℤ))
    else
      (if j.val < 10 then
      (98:ℤ)
    else
      (4802:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (235298:ℤ)
    else
      (11529602:ℤ))
    else
      (if j.val < 14 then
      (4:ℤ)
    else
      (196:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (9031680:ℤ)
    else
      (442552320:ℤ))
    else
      (if j.val < 18 then
      (21685063680:ℤ)
    else
      (1062568120320:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (52065837895680:ℤ)
    else
      (2551226056888320:ℤ))
    else
      (if j.val < 22 then
      (27095040:ℤ)
    else
      (1327656960:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (65055191040:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (3329438515200:ℤ))
    else
      (if j.val < 34 then
      (163142487244800:ℤ)
    else
      (7993981874995200:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (391705111874764800:ℤ)
    else
      (19193550481863475200:ℤ))
    else
      (if j.val < 38 then
      (6658877030400:ℤ)
    else
      (326284974489600:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (15035211624480768000:ℤ)
    else
      (736725369599557632000:ℤ))
    else
      (if j.val < 42 then
      (36099543110378323968000:ℤ)
    else
      (1768877612408537874432000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (86675003008018355847168000:ℤ)
    else
      (4247075147392899436511232000:ℤ))
    else
      (if j.val < 46 then
      (45105634873442304000:ℤ)
    else
      (2210176108798672896000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (108298629331134971904000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 54 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (0:ℤ)
    else
      (5542580413248590315520000:ℤ))
    else
      (if j.val < 58 then
      (271586440249180925460480000:ℤ)
    else
      (13307735572209865347563520000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (652079043038283402030612480000:ℤ)
    else
      (31951873108875886699500011520000:ℤ))
    else
      (if j.val < 62 then
      (11085160826497180631040000:ℤ)
    else
      (543172880498361850920960000:ℤ)))))))
def rowRow41 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (49:ℤ)
    else
      (2401:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (117649:ℤ)
    else
      (5764801:ℤ))
    else
      (if j.val < 6 then
      (282475249:ℤ)
    else
      (13841287201:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (678223072849:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 10 then
      (441:ℤ)
    else
      (21609:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (1058841:ℤ)
    else
      (51883209:ℤ))
    else
      (if j.val < 14 then
      (81:ℤ)
    else
      (3969:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-9031680:ℤ)
    else
      (-442552320:ℤ))
    else
      (if j.val < 18 then
      (-21685063680:ℤ)
    else
      (-1062568120320:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-52065837895680:ℤ)
    else
      (-2551226056888320:ℤ))
    else
      (if j.val < 22 then
      (-81285120:ℤ)
    else
      (-3982970880:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-195165573120:ℤ)
    else
      (184968806400:ℤ))
    else
      (if j.val < 26 then
      (9063471513600:ℤ)
    else
      (444110104166400:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (21761395104153600:ℤ)
    else
      (1066308360103526400:ℤ))
    else
      (if j.val < 30 then
      (52249109645072793600:ℤ)
    else
      (2560206372608566886400:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (125450112257819777433600:ℤ)
    else
      (1664719257600:ℤ))
    else
      (if j.val < 34 then
      (81571243622400:ℤ)
    else
      (3996990937497600:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (195852555937382400:ℤ)
    else
      (9596775240931737600:ℤ))
    else
      (if j.val < 38 then
      (14982473318400:ℤ)
    else
      (734141192601600:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-1670579069386752000:ℤ)
    else
      (-81858374399950848000:ℤ))
    else
      (if j.val < 42 then
      (-4011060345597591552000:ℤ)
    else
      (-196541956934281986048000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-9630555889779817316352000:ℤ)
    else
      (-471897238599211048501248000:ℤ))
    else
      (if j.val < 46 then
      (-15035211624480768000:ℤ)
    else
      (-736725369599557632000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-36099543110378323968000:ℤ)
    else
      (34213459341040680960000:ℤ))
    else
      (if j.val < 50 then
      (1676459507710993367040000:ℤ)
    else
      (82146515877838674984960000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (4025179278014095074263040000:ℤ)
    else
      (197233784622690658638888960000:ℤ))
    else
      (if j.val < 54 then
      (9664455446511842273305559040000:ℤ)
    else
      (473558316879080271391972392960000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (23204357527074933298206647255040000:ℤ)
    else
      (307921134069366128640000:ℤ))
    else
      (if j.val < 58 then
      (15088135569398940303360000:ℤ)
    else
      (739318642900548074864640000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (36226613502126855668367360000:ℤ)
    else
      (1775104061604215927750000640000:ℤ))
    else
      (if j.val < 62 then
      (2771290206624295157760000:ℤ)
    else
      (135793220124590462730240000:ℤ)))))))
def rowRow42 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (21:ℤ)
    else
      (1029:ℤ))
    else
      (if j.val < 18 then
      (50421:ℤ)
    else
      (2470629:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (121060821:ℤ)
    else
      (5931980229:ℤ))
    else
      (if j.val < 22 then
      (189:ℤ)
    else
      (9261:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (453789:ℤ)
    else
      (-860160:ℤ))
    else
      (if j.val < 26 then
      (-42147840:ℤ)
    else
      (-2065244160:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (-101196963840:ℤ)
    else
      (-4958651228160:ℤ))
    else
      (if j.val < 30 then
      (-242973910179840:ℤ)
    else
      (-11905721598812160:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (-583380358341795840:ℤ)
    else
      (-7741440:ℤ))
    else
      (if j.val < 34 then
      (-379330560:ℤ)
    else
      (-18587197440:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (-910772674560:ℤ)
    else
      (-44627861053440:ℤ))
    else
      (if j.val < 38 then
      (-69672960:ℤ)
    else
      (-3413975040:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (11653034803200:ℤ)
    else
      (570998705356800:ℤ))
    else
      (if j.val < 42 then
      (27978936562483200:ℤ)
    else
      (1370967891561676800:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (67177426686522163200:ℤ)
    else
      (3291693907639585996800:ℤ))
    else
      (if j.val < 46 then
      (104877313228800:ℤ)
    else
      (5138988348211200:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (251810429062348800:ℤ)
    else
      (-318205537026048000:ℤ))
    else
      (if j.val < 50 then
      (-15592071314276352000:ℤ)
    else
      (-764011494399541248000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (-37436563225577521152000:ℤ)
    else
      (-1834391598053298536448000:ℤ))
    else
      (if j.val < 54 then
      (-89885188304611628285952000:ℤ)
    else
      (-4404374226925969786011648000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (-215814337119372519514570752000:ℤ)
    else
      (-2863849833234432000:ℤ))
    else
      (if j.val < 58 then
      (-140328641828487168000:ℤ)
    else
      (-6876103449595871232000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (-336929069030197690368000:ℤ)
    else
      (-16509524382479686828032000:ℤ))
    else
      (if j.val < 62 then
      (-25774648499109888000:ℤ)
    else
      (-1262957776456384512000:ℤ)))))))
def rowRow43 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (49:ℤ)
    else
      (2401:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (117649:ℤ)
    else
      (5764801:ℤ))
    else
      (if j.val < 6 then
      (282475249:ℤ)
    else
      (13841287201:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (678223072849:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 10 then
      (441:ℤ)
    else
      (21609:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (1058841:ℤ)
    else
      (51883209:ℤ))
    else
      (if j.val < 14 then
      (81:ℤ)
    else
      (3969:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-18063360:ℤ)
    else
      (-885104640:ℤ))
    else
      (if j.val < 18 then
      (-43370127360:ℤ)
    else
      (-2125136240640:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-104131675791360:ℤ)
    else
      (-5102452113776640:ℤ))
    else
      (if j.val < 22 then
      (-162570240:ℤ)
    else
      (-7965941760:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-390331146240:ℤ)
    else
      (739875225600:ℤ))
    else
      (if j.val < 26 then
      (36253886054400:ℤ)
    else
      (1776440416665600:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (87045580416614400:ℤ)
    else
      (4265233440414105600:ℤ))
    else
      (if j.val < 30 then
      (208996438580291174400:ℤ)
    else
      (10240825490434267545600:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (501800449031279109734400:ℤ)
    else
      (6658877030400:ℤ))
    else
      (if j.val < 34 then
      (326284974489600:ℤ)
    else
      (15987963749990400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (783410223749529600:ℤ)
    else
      (38387100963726950400:ℤ))
    else
      (if j.val < 38 then
      (59929893273600:ℤ)
    else
      (2936564770406400:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-13364632555094016000:ℤ)
    else
      (-654866995199606784000:ℤ))
    else
      (if j.val < 42 then
      (-32088482764780732416000:ℤ)
    else
      (-1572335655474255888384000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-77044447118238538530816000:ℤ)
    else
      (-3775177908793688388009984000:ℤ))
    else
      (if j.val < 46 then
      (-120281692995846144000:ℤ)
    else
      (-5893802956796461056000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-288796344883026591744000:ℤ)
    else
      (547415349456650895360000:ℤ))
    else
      (if j.val < 50 then
      (26823352123375893872640000:ℤ)
    else
      (1314344254045418799759360000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (64402868448225521188208640000:ℤ)
    else
      (3155740553963050538222223360000:ℤ))
    else
      (if j.val < 54 then
      (154631287144189476372888944640000:ℤ)
    else
      (7576933070065284342271558287360000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (371269720433198932771306356080640000:ℤ)
    else
      (4926738145109858058240000:ℤ))
    else
      (if j.val < 58 then
      (241410169110383044853760000:ℤ)
    else
      (11829098286408769197834240000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (579625816034029690693877760000:ℤ)
    else
      (28401664985667454844000010240000:ℤ))
    else
      (if j.val < 62 then
      (44340643305988722524160000:ℤ)
    else
      (2172691521993447403683840000:ℤ)))))))
def rowRow44 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (49:ℤ)
    else
      (2401:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (117649:ℤ)
    else
      (5764801:ℤ))
    else
      (if j.val < 6 then
      (282475249:ℤ)
    else
      (13841287201:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (678223072849:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 10 then
      (441:ℤ)
    else
      (21609:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (1058841:ℤ)
    else
      (51883209:ℤ))
    else
      (if j.val < 14 then
      (81:ℤ)
    else
      (3969:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-4515840:ℤ)
    else
      (-221276160:ℤ))
    else
      (if j.val < 18 then
      (-10842531840:ℤ)
    else
      (-531284060160:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-26032918947840:ℤ)
    else
      (-1275613028444160:ℤ))
    else
      (if j.val < 22 then
      (-40642560:ℤ)
    else
      (-1991485440:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-97582786560:ℤ)
    else
      (46242201600:ℤ))
    else
      (if j.val < 26 then
      (2265867878400:ℤ)
    else
      (111027526041600:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (5440348776038400:ℤ)
    else
      (266577090025881600:ℤ))
    else
      (if j.val < 30 then
      (13062277411268198400:ℤ)
    else
      (640051593152141721600:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (31362528064454944358400:ℤ)
    else
      (416179814400:ℤ))
    else
      (if j.val < 34 then
      (20392810905600:ℤ)
    else
      (999247734374400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (48963138984345600:ℤ)
    else
      (2399193810232934400:ℤ))
    else
      (if j.val < 38 then
      (3745618329600:ℤ)
    else
      (183535298150400:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-208822383673344000:ℤ)
    else
      (-10232296799993856000:ℤ))
    else
      (if j.val < 42 then
      (-501382543199698944000:ℤ)
    else
      (-24567744616785248256000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-1203819486222477164544000:ℤ)
    else
      (-58987154824901381062656000:ℤ))
    else
      (if j.val < 46 then
      (-1879401453060096000:ℤ)
    else
      (-92090671199944704000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-4512442888797290496000:ℤ)
    else
      (2138341208815042560000:ℤ))
    else
      (if j.val < 50 then
      (104778719231937085440000:ℤ)
    else
      (5134157242364917186560000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (251573704875880942141440000:ℤ)
    else
      (12327111538918166164930560000:ℤ))
    else
      (if j.val < 54 then
      (604028465406990142081597440000:ℤ)
    else
      (29597394804942516961998274560000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (1450272345442183331137915453440000:ℤ)
    else
      (19245070879335383040000:ℤ))
    else
      (if j.val < 58 then
      (943008473087433768960000:ℤ)
    else
      (46207415181284254679040000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (2264163343882928479272960000:ℤ)
    else
      (110944003850263495484375040000:ℤ))
    else
      (if j.val < 62 then
      (173205637914018447360000:ℤ)
    else
      (8487076257786903920640000:ℤ)))))))
def rowRow45 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (6:ℤ))
    else
      (if j.val < 10 then
      (294:ℤ)
    else
      (14406:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (705894:ℤ)
    else
      (34588806:ℤ))
    else
      (if j.val < 14 then
      (108:ℤ)
    else
      (5292:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-3010560:ℤ)
    else
      (-147517440:ℤ))
    else
      (if j.val < 18 then
      (-7228354560:ℤ)
    else
      (-354189373440:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-17355279298560:ℤ)
    else
      (-850408685629440:ℤ))
    else
      (if j.val < 22 then
      (-81285120:ℤ)
    else
      (-3982970880:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-195165573120:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (0:ℤ)
    else
      (1109812838400:ℤ))
    else
      (if j.val < 34 then
      (54380829081600:ℤ)
    else
      (2664660624998400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (130568370624921600:ℤ)
    else
      (6397850160621158400:ℤ))
    else
      (if j.val < 38 then
      (19976631091200:ℤ)
    else
      (978854923468800:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-556859689795584000:ℤ)
    else
      (-27286124799983616000:ℤ))
    else
      (if j.val < 42 then
      (-1337020115199197184000:ℤ)
    else
      (-65513985644760662016000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-3210185296593272438784000:ℤ)
    else
      (-157299079533070349500416000:ℤ))
    else
      (if j.val < 46 then
      (-15035211624480768000:ℤ)
    else
      (-736725369599557632000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-36099543110378323968000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 54 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (0:ℤ)
    else
      (205280756046244085760000:ℤ))
    else
      (if j.val < 58 then
      (10058757046265960202240000:ℤ)
    else
      (492879095267032049909760000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (24151075668084570445578240000:ℤ)
    else
      (1183402707736143951833333760000:ℤ))
    else
      (if j.val < 62 then
      (3695053608832393543680000:ℤ)
    else
      (181057626832787283640320000:ℤ)))))))
def rowRow46 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (14:ℤ)
    else
      (1372:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (100842:ℤ)
    else
      (6588344:ℤ))
    else
      (if j.val < 6 then
      (403536070:ℤ)
    else
      (23727920916:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1356446145698:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (14:ℤ)
    else
      (1372:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (100842:ℤ)
    else
      (6588344:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (14:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (1290240:ℤ)
    else
      (189665280:ℤ))
    else
      (if j.val < 18 then
      (15489331200:ℤ)
    else
      (1062568120320:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (66941791580160:ℤ)
    else
      (4009069517967360:ℤ))
    else
      (if j.val < 22 then
      (1290240:ℤ)
    else
      (189665280:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (15489331200:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (23306069606400:ℤ)
    else
      (2283994821427200:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (167873619374899200:ℤ)
    else
      (10967743132493414400:ℤ))
    else
      (if j.val < 30 then
      (671774266865221632000:ℤ)
    else
      (39500326891675031961600:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (2258102020640755993804800:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (23306069606400:ℤ)
    else
      (2283994821427200:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (167873619374899200:ℤ)
    else
      (10967743132493414400:ℤ))
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (23306069606400:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (2147887374925824000:ℤ)
    else
      (315739444114096128000:ℤ))
    else
      (if j.val < 42 then
      (25785387935984517120000:ℤ)
    else
      (1768877612408537874432000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (111439289581737886089216000:ℤ)
    else
      (6673975231617413400231936000:ℤ))
    else
      (if j.val < 46 then
      (2147887374925824000:ℤ)
    else
      (315739444114096128000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (25785387935984517120000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (38798062892740132208640000:ℤ)
    else
      (3802210163488532956446720000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (279462447016407172298833920000:ℤ)
    else
      (18258213205071935256857149440000:ℤ))
    else
      (if j.val < 54 then
      (1118315558810656034482500403200000:ℤ)
    else
      (65756954858066574827571023708160000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (3759105919386139194309476855316480000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 58 then
      (38798062892740132208640000:ℤ)
    else
      (3802210163488532956446720000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (279462447016407172298833920000:ℤ)
    else
      (18258213205071935256857149440000:ℤ))
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (38798062892740132208640000:ℤ)))))))
def rowRow47 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (14:ℤ)
    else
      (1372:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (100842:ℤ)
    else
      (6588344:ℤ))
    else
      (if j.val < 6 then
      (403536070:ℤ)
    else
      (23727920916:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1356446145698:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (126:ℤ)
    else
      (12348:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (907578:ℤ)
    else
      (59295096:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (1134:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-1290240:ℤ)
    else
      (-189665280:ℤ))
    else
      (if j.val < 18 then
      (-15489331200:ℤ)
    else
      (-1062568120320:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-66941791580160:ℤ)
    else
      (-4009069517967360:ℤ))
    else
      (if j.val < 22 then
      (-11612160:ℤ)
    else
      (-1706987520:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-139403980800:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (2589563289600:ℤ)
    else
      (253777202380800:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (18652624374988800:ℤ)
    else
      (1218638125832601600:ℤ))
    else
      (if j.val < 30 then
      (74641585207246848000:ℤ)
    else
      (4388925210186114662400:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (250900224515639554867200:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (23306069606400:ℤ)
    else
      (2283994821427200:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (167873619374899200:ℤ)
    else
      (10967743132493414400:ℤ))
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (209754626457600:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-238654152769536000:ℤ)
    else
      (-35082160457121792000:ℤ))
    else
      (if j.val < 42 then
      (-2865043103998279680000:ℤ)
    else
      (-196541956934281986048000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-12382143286859765121024000:ℤ)
    else
      (-741552803513045933359104000:ℤ))
    else
      (if j.val < 46 then
      (-2147887374925824000:ℤ)
    else
      (-315739444114096128000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-25785387935984517120000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (478988430774569533440000:ℤ)
    else
      (46940866215907814277120000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (3450153666869224349368320000:ℤ)
    else
      (225410039568789324158730240000:ℤ))
    else
      (if j.val < 54 then
      (13806364923588346104722227200000:ℤ)
    else
      (811814257506994750957666959360000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (46408715054149866596413294510080000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 58 then
      (4310895876971125800960000:ℤ)
    else
      (422467795943170328494080000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (31051383001823019144314880000:ℤ)
    else
      (2028690356119103917428572160000:ℤ))
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (38798062892740132208640000:ℤ)))))))
def rowRow48 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (81:ℤ)
    else
      (6561:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (531441:ℤ)
    else
      (43046721:ℤ))
    else
      (if j.val < 6 then
      (3486784401:ℤ)
    else
      (282429536481:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (22876792454961:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 10 then
      (81:ℤ)
    else
      (6561:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (531441:ℤ)
    else
      (43046721:ℤ))
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (81:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-104509440:ℤ)
    else
      (-8465264640:ℤ))
    else
      (if j.val < 18 then
      (-685686435840:ℤ)
    else
      (-55540601303040:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-4498788705546240:ℤ)
    else
      (-364401885149245440:ℤ))
    else
      (if j.val < 22 then
      (-104509440:ℤ)
    else
      (-8465264640:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-685686435840:ℤ)
    else
      (134842259865600:ℤ))
    else
      (if j.val < 26 then
      (10922223049113600:ℤ)
    else
      (884700066978201600:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (71660705425234329600:ℤ)
    else
      (5804517139443980697600:ℤ))
    else
      (if j.val < 30 then
      (470165888294962436505600:ℤ)
    else
      (38083436951891957356953600:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (3084758393103248545913241600:ℤ)
    else
      (134842259865600:ℤ))
    else
      (if j.val < 34 then
      (10922223049113600:ℤ)
    else
      (884700066978201600:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (71660705425234329600:ℤ)
    else
      (5804517139443980697600:ℤ))
    else
      (if j.val < 38 then
      (134842259865600:ℤ)
    else
      (10922223049113600:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-14092289066888331264000:ℤ)
    else
      (-1141475414417954832384000:ℤ))
    else
      (if j.val < 42 then
      (-92459508567854341423104000:ℤ)
    else
      (-7489220193996201655271424000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-606626835713692334076985344000:ℤ)
    else
      (-49136773692809079060235812864000:ℤ))
    else
      (if j.val < 46 then
      (-14092289066888331264000:ℤ)
    else
      (-1141475414417954832384000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-92459508567854341423104000:ℤ)
    else
      (18182435045662000530063360000:ℤ))
    else
      (if j.val < 50 then
      (1472777238698622042935132160000:ℤ)
    else
      (119294956334588385477745704960000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (9662891463101659223697402101760000:ℤ)
    else
      (782694208511234397119489570242560000:ℤ))
    else
      (if j.val < 54 then
      (63398230889409986166678655189647360000:ℤ)
    else
      (5135256702042208879500971070361436160000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (415955792865418919239578656699276328960000:ℤ)
    else
      (18182435045662000530063360000:ℤ))
    else
      (if j.val < 58 then
      (1472777238698622042935132160000:ℤ)
    else
      (119294956334588385477745704960000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (9662891463101659223697402101760000:ℤ)
    else
      (782694208511234397119489570242560000:ℤ))
    else
      (if j.val < 62 then
      (18182435045662000530063360000:ℤ)
    else
      (1472777238698622042935132160000:ℤ)))))))
def rowRow49 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 6 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (9:ℤ)
    else
      (729:ℤ))
    else
      (if j.val < 18 then
      (59049:ℤ)
    else
      (4782969:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (387420489:ℤ)
    else
      (31381059609:ℤ))
    else
      (if j.val < 22 then
      (9:ℤ)
    else
      (729:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (59049:ℤ)
    else
      (-23224320:ℤ))
    else
      (if j.val < 26 then
      (-1881169920:ℤ)
    else
      (-152374763520:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (-12342355845120:ℤ)
    else
      (-999730823454720:ℤ))
    else
      (if j.val < 30 then
      (-80978196699832320:ℤ)
    else
      (-6559233932686417920:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (-531297948547599851520:ℤ)
    else
      (-23224320:ℤ))
    else
      (if j.val < 34 then
      (-1881169920:ℤ)
    else
      (-152374763520:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (-12342355845120:ℤ)
    else
      (-999730823454720:ℤ))
    else
      (if j.val < 38 then
      (-23224320:ℤ)
    else
      (-1881169920:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (3640741016371200:ℤ)
    else
      (294900022326067200:ℤ))
    else
      (if j.val < 42 then
      (23886901808411443200:ℤ)
    else
      (1934839046481326899200:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (156721962764987478835200:ℤ)
    else
      (12694478983963985785651200:ℤ))
    else
      (if j.val < 46 then
      (3640741016371200:ℤ)
    else
      (294900022326067200:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (23886901808411443200:ℤ)
    else
      (-6263239585283702784000:ℤ))
    else
      (if j.val < 50 then
      (-507322406407979925504000:ℤ)
    else
      (-41093114919046373965824000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (-3328542308442756291231744000:ℤ)
    else
      (-269611926983863259589771264000:ℤ))
    else
      (if j.val < 54 then
      (-21838566085692924026771472384000:ℤ)
    else
      (-1768923852941126846168489263104000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (-143282832088231274539647630311424000:ℤ)
    else
      (-6263239585283702784000:ℤ))
    else
      (if j.val < 58 then
      (-507322406407979925504000:ℤ)
    else
      (-41093114919046373965824000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (-3328542308442756291231744000:ℤ)
    else
      (-269611926983863259589771264000:ℤ))
    else
      (if j.val < 62 then
      (-6263239585283702784000:ℤ)
    else
      (-507322406407979925504000:ℤ)))))))
end
end Conjectures.Erdos.P931.IntegerK10L4D3
