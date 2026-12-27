module
public import Erdos931.Integer.Parameters.K16L4D5.IntegerK16L4D5Shard00Rows0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK16L4D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def rowRow25 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (5:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (125:ℤ)
    else
      (if j.val < 27 then
      (3125:ℤ)
    else
      (78125:ℤ)))
    else
      (if j.val < 29 then
      (1953125:ℤ)
    else
      (if j.val < 30 then
      (48828125:ℤ)
    else
      (1220703125:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (30517578125:ℤ)
    else
      (if j.val < 33 then
      (762939453125:ℤ)
    else
      (19073486328125:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (5:ℤ)
    else
      (125:ℤ))
    else
      (if j.val < 37 then
      (3125:ℤ)
    else
      (78125:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (1953125:ℤ)
    else
      (if j.val < 40 then
      (1783627776000:ℤ)
    else
      (44590694400000:ℤ)))
    else
      (if j.val < 42 then
      (1114767360000000:ℤ)
    else
      (if j.val < 43 then
      (27869184000000000:ℤ)
    else
      (696729600000000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (17418240000000000000:ℤ)
    else
      (if j.val < 46 then
      (435456000000000000000:ℤ)
    else
      (10886400000000000000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (272160000000000000000000:ℤ)
    else
      (6804000000000000000000000:ℤ))
    else
      (if j.val < 50 then
      (170100000000000000000000000:ℤ)
    else
      (4252500000000000000000000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (106312500000000000000000000000:ℤ)
    else
      (if j.val < 53 then
      (1783627776000:ℤ)
    else
      (44590694400000:ℤ)))
    else
      (if j.val < 55 then
      (1114767360000000:ℤ)
    else
      (if j.val < 56 then
      (27869184000000000:ℤ)
    else
      (696729600000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (17418240000000000000:ℤ)
    else
      (if j.val < 59 then
      (435456000000000000000:ℤ)
    else
      (10886400000000000000000:ℤ)))
    else
      (if j.val < 61 then
      (1783627776000:ℤ)
    else
      (if j.val < 62 then
      (44590694400000:ℤ)
    else
      (1114767360000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (11929980162445148160000000:ℤ)
    else
      (if j.val < 65 then
      (298249504061128704000000000:ℤ)
    else
      (7456237601528217600000000000:ℤ)))
    else
      (if j.val < 67 then
      (186405940038205440000000000000:ℤ)
    else
      (if j.val < 68 then
      (4660148500955136000000000000000:ℤ)
    else
      (116503712523878400000000000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (2912592813096960000000000000000000:ℤ)
    else
      (if j.val < 71 then
      (72814820327424000000000000000000000:ℤ)
    else
      (1820370508185600000000000000000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (45509262704640000000000000000000000000:ℤ)
    else
      (11929980162445148160000000:ℤ))
    else
      (if j.val < 75 then
      (298249504061128704000000000:ℤ)
    else
      (7456237601528217600000000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (186405940038205440000000000000:ℤ)
    else
      (if j.val < 78 then
      (4660148500955136000000000000000:ℤ)
    else
      (2837152531315487777948172288000000000:ℤ)))
    else
      (if j.val < 80 then
      (70928813282887194448704307200000000000:ℤ)
    else
      (if j.val < 81 then
      (1773220332072179861217607680000000000000:ℤ)
    else
      (44330508301804496530440192000000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (1108262707545112413261004800000000000000000:ℤ)
    else
      (if j.val < 84 then
      (27706567688627810331525120000000000000000000:ℤ)
    else
      (692664192215695258288128000000000000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (17316604805392381457203200000000000000000000000:ℤ)
    else
      (432915120134809536430080000000000000000000000000:ℤ))
    else
      (if j.val < 88 then
      (10822878003370238410752000000000000000000000000000:ℤ)
    else
      (270571950084255960268800000000000000000000000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (6764298752106399006720000000000000000000000000000000:ℤ)
    else
      (if j.val < 91 then
      (169107468802659975168000000000000000000000000000000000:ℤ)
    else
      (2837152531315487777948172288000000000:ℤ)))
    else
      (if j.val < 93 then
      (70928813282887194448704307200000000000:ℤ)
    else
      (if j.val < 94 then
      (1773220332072179861217607680000000000000:ℤ)
    else
      (44330508301804496530440192000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (1108262707545112413261004800000000000000000:ℤ)
    else
      (if j.val < 97 then
      (27706567688627810331525120000000000000000000:ℤ)
    else
      (692664192215695258288128000000000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (17316604805392381457203200000000000000000000000:ℤ)
    else
      (2837152531315487777948172288000000000:ℤ))
    else
      (if j.val < 101 then
      (70928813282887194448704307200000000000:ℤ)
    else
      (1773220332072179861217607680000000000000:ℤ))))))))
def rowRow26 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 4 then
      (15625:ℤ)
    else
      (if j.val < 5 then
      (390625:ℤ)
    else
      (9765625:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (244140625:ℤ)
    else
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (152587890625:ℤ)))
    else
      (if j.val < 10 then
      (3814697265625:ℤ)
    else
      (if j.val < 11 then
      (95367431640625:ℤ)
    else
      (2384185791015625:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (59604644775390625:ℤ)
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (25:ℤ)))
    else
      (if j.val < 16 then
      (625:ℤ)
    else
      (if j.val < 17 then
      (15625:ℤ)
    else
      (390625:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (9765625:ℤ)
    else
      (if j.val < 20 then
      (244140625:ℤ)
    else
      (6103515625:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (1:ℤ)
    else
      (25:ℤ))
    else
      (if j.val < 24 then
      (625:ℤ)
    else
      (8918138880000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (222953472000000:ℤ)
    else
      (if j.val < 27 then
      (5573836800000000:ℤ)
    else
      (139345920000000000:ℤ)))
    else
      (if j.val < 29 then
      (3483648000000000000:ℤ)
    else
      (if j.val < 30 then
      (87091200000000000000:ℤ)
    else
      (2177280000000000000000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (54432000000000000000000:ℤ)
    else
      (if j.val < 33 then
      (1360800000000000000000000:ℤ)
    else
      (34020000000000000000000000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (8918138880000:ℤ)
    else
      (222953472000000:ℤ))
    else
      (if j.val < 37 then
      (5573836800000000:ℤ)
    else
      (139345920000000000:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (3483648000000000000:ℤ)
    else
      (if j.val < 40 then
      (3181328043318706176000000:ℤ)
    else
      (79533201082967654400000000:ℤ)))
    else
      (if j.val < 42 then
      (1988330027074191360000000000:ℤ)
    else
      (if j.val < 43 then
      (49708250676854784000000000000:ℤ)
    else
      (1242706266921369600000000000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (31067656673034240000000000000000:ℤ)
    else
      (if j.val < 46 then
      (776691416825856000000000000000000:ℤ)
    else
      (19417285420646400000000000000000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (485432135516160000000000000000000000:ℤ)
    else
      (12135803387904000000000000000000000000:ℤ))
    else
      (if j.val < 50 then
      (303395084697600000000000000000000000000:ℤ)
    else
      (7584877117440000000000000000000000000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (189621927936000000000000000000000000000000:ℤ)
    else
      (if j.val < 53 then
      (3181328043318706176000000:ℤ)
    else
      (79533201082967654400000000:ℤ)))
    else
      (if j.val < 55 then
      (1988330027074191360000000000:ℤ)
    else
      (if j.val < 56 then
      (49708250676854784000000000000:ℤ)
    else
      (1242706266921369600000000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (31067656673034240000000000000000:ℤ)
    else
      (if j.val < 59 then
      (776691416825856000000000000000000:ℤ)
    else
      (19417285420646400000000000000000000:ℤ)))
    else
      (if j.val < 61 then
      (3181328043318706176000000:ℤ)
    else
      (if j.val < 62 then
      (79533201082967654400000000:ℤ)
    else
      (1988330027074191360000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (28371525313154877779481722880000000000:ℤ)
    else
      (if j.val < 65 then
      (709288132828871944487043072000000000000:ℤ)
    else
      (17732203320721798612176076800000000000000:ℤ)))
    else
      (if j.val < 67 then
      (443305083018044965304401920000000000000000:ℤ)
    else
      (if j.val < 68 then
      (11082627075451124132610048000000000000000000:ℤ)
    else
      (277065676886278103315251200000000000000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (6926641922156952582881280000000000000000000000:ℤ)
    else
      (if j.val < 71 then
      (173166048053923814572032000000000000000000000000:ℤ)
    else
      (4329151201348095364300800000000000000000000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (108228780033702384107520000000000000000000000000000:ℤ)
    else
      (28371525313154877779481722880000000000:ℤ))
    else
      (if j.val < 75 then
      (709288132828871944487043072000000000000:ℤ)
    else
      (17732203320721798612176076800000000000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (443305083018044965304401920000000000000000:ℤ)
    else
      (if j.val < 78 then
      (11082627075451124132610048000000000000000000:ℤ)
    else
      (10120848119206027639473760762620542976000000000000:ℤ)))
    else
      (if j.val < 80 then
      (253021202980150690986844019065513574400000000000000:ℤ)
    else
      (if j.val < 81 then
      (6325530074503767274671100476637839360000000000000000:ℤ)
    else
      (158138251862594181866777511915945984000000000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (3953456296564854546669437797898649600000000000000000000:ℤ)
    else
      (if j.val < 84 then
      (98836407414121363666735944947466240000000000000000000000:ℤ)
    else
      (2470910185353034091668398623686656000000000000000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (61772754633825852291709965592166400000000000000000000000000:ℤ)
    else
      (1544318865845646307292749139804160000000000000000000000000000:ℤ))
    else
      (if j.val < 88 then
      (38607971646141157682318728495104000000000000000000000000000000:ℤ)
    else
      (965199291153528942057968212377600000000000000000000000000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (24129982278838223551449205309440000000000000000000000000000000000:ℤ)
    else
      (if j.val < 91 then
      (603249556970955588786230132736000000000000000000000000000000000000:ℤ)
    else
      (10120848119206027639473760762620542976000000000000:ℤ)))
    else
      (if j.val < 93 then
      (253021202980150690986844019065513574400000000000000:ℤ)
    else
      (if j.val < 94 then
      (6325530074503767274671100476637839360000000000000000:ℤ)
    else
      (158138251862594181866777511915945984000000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (3953456296564854546669437797898649600000000000000000000:ℤ)
    else
      (if j.val < 97 then
      (98836407414121363666735944947466240000000000000000000000:ℤ)
    else
      (2470910185353034091668398623686656000000000000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (61772754633825852291709965592166400000000000000000000000000:ℤ)
    else
      (10120848119206027639473760762620542976000000000000:ℤ))
    else
      (if j.val < 101 then
      (253021202980150690986844019065513574400000000000000:ℤ)
    else
      (6325530074503767274671100476637839360000000000000000:ℤ))))))))
def rowRow27 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 4 then
      (15625:ℤ)
    else
      (if j.val < 5 then
      (390625:ℤ)
    else
      (9765625:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (244140625:ℤ)
    else
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (152587890625:ℤ)))
    else
      (if j.val < 10 then
      (3814697265625:ℤ)
    else
      (if j.val < 11 then
      (95367431640625:ℤ)
    else
      (2384185791015625:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (59604644775390625:ℤ)
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (25:ℤ)))
    else
      (if j.val < 16 then
      (625:ℤ)
    else
      (if j.val < 17 then
      (15625:ℤ)
    else
      (390625:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (9765625:ℤ)
    else
      (if j.val < 20 then
      (244140625:ℤ)
    else
      (6103515625:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (1:ℤ)
    else
      (25:ℤ))
    else
      (if j.val < 24 then
      (625:ℤ)
    else
      (2229534720000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (55738368000000:ℤ)
    else
      (if j.val < 27 then
      (1393459200000000:ℤ)
    else
      (34836480000000000:ℤ)))
    else
      (if j.val < 29 then
      (870912000000000000:ℤ)
    else
      (if j.val < 30 then
      (21772800000000000000:ℤ)
    else
      (544320000000000000000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (13608000000000000000000:ℤ)
    else
      (if j.val < 33 then
      (340200000000000000000000:ℤ)
    else
      (8505000000000000000000000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (2229534720000:ℤ)
    else
      (55738368000000:ℤ))
    else
      (if j.val < 37 then
      (1393459200000000:ℤ)
    else
      (34836480000000000:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (870912000000000000:ℤ)
    else
      (if j.val < 40 then
      (198833002707419136000000:ℤ)
    else
      (4970825067685478400000000:ℤ)))
    else
      (if j.val < 42 then
      (124270626692136960000000000:ℤ)
    else
      (if j.val < 43 then
      (3106765667303424000000000000:ℤ)
    else
      (77669141682585600000000000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (1941728542064640000000000000000:ℤ)
    else
      (if j.val < 46 then
      (48543213551616000000000000000000:ℤ)
    else
      (1213580338790400000000000000000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (30339508469760000000000000000000000:ℤ)
    else
      (758487711744000000000000000000000000:ℤ))
    else
      (if j.val < 50 then
      (18962192793600000000000000000000000000:ℤ)
    else
      (474054819840000000000000000000000000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (11851370496000000000000000000000000000000:ℤ)
    else
      (if j.val < 53 then
      (198833002707419136000000:ℤ)
    else
      (4970825067685478400000000:ℤ)))
    else
      (if j.val < 55 then
      (124270626692136960000000000:ℤ)
    else
      (if j.val < 56 then
      (3106765667303424000000000000:ℤ)
    else
      (77669141682585600000000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (1941728542064640000000000000000:ℤ)
    else
      (if j.val < 59 then
      (48543213551616000000000000000000:ℤ)
    else
      (1213580338790400000000000000000000:ℤ)))
    else
      (if j.val < 61 then
      (198833002707419136000000:ℤ)
    else
      (if j.val < 62 then
      (4970825067685478400000000:ℤ)
    else
      (124270626692136960000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (443305083018044965304401920000000000:ℤ)
    else
      (if j.val < 65 then
      (11082627075451124132610048000000000000:ℤ)
    else
      (277065676886278103315251200000000000000:ℤ)))
    else
      (if j.val < 67 then
      (6926641922156952582881280000000000000000:ℤ)
    else
      (if j.val < 68 then
      (173166048053923814572032000000000000000000:ℤ)
    else
      (4329151201348095364300800000000000000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (108228780033702384107520000000000000000000000:ℤ)
    else
      (if j.val < 71 then
      (2705719500842559602688000000000000000000000000:ℤ)
    else
      (67642987521063990067200000000000000000000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (1691074688026599751680000000000000000000000000000:ℤ)
    else
      (443305083018044965304401920000000000:ℤ))
    else
      (if j.val < 75 then
      (11082627075451124132610048000000000000:ℤ)
    else
      (277065676886278103315251200000000000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (6926641922156952582881280000000000000000:ℤ)
    else
      (if j.val < 78 then
      (173166048053923814572032000000000000000000:ℤ)
    else
      (39534562965648545466694377978986496000000000000:ℤ)))
    else
      (if j.val < 80 then
      (988364074141213636667359449474662400000000000000:ℤ)
    else
      (if j.val < 81 then
      (24709101853530340916683986236866560000000000000000:ℤ)
    else
      (617727546338258522917099655921664000000000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (15443188658456463072927491398041600000000000000000000:ℤ)
    else
      (if j.val < 84 then
      (386079716461411576823187284951040000000000000000000000:ℤ)
    else
      (9651992911535289420579682123776000000000000000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (241299822788382235514492053094400000000000000000000000000:ℤ)
    else
      (6032495569709555887862301327360000000000000000000000000000:ℤ))
    else
      (if j.val < 88 then
      (150812389242738897196557533184000000000000000000000000000000:ℤ)
    else
      (3770309731068472429913938329600000000000000000000000000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (94257743276711810747848458240000000000000000000000000000000000:ℤ)
    else
      (if j.val < 91 then
      (2356443581917795268696211456000000000000000000000000000000000000:ℤ)
    else
      (39534562965648545466694377978986496000000000000:ℤ)))
    else
      (if j.val < 93 then
      (988364074141213636667359449474662400000000000000:ℤ)
    else
      (if j.val < 94 then
      (24709101853530340916683986236866560000000000000000:ℤ)
    else
      (617727546338258522917099655921664000000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (15443188658456463072927491398041600000000000000000000:ℤ)
    else
      (if j.val < 97 then
      (386079716461411576823187284951040000000000000000000000:ℤ)
    else
      (9651992911535289420579682123776000000000000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (241299822788382235514492053094400000000000000000000000000:ℤ)
    else
      (39534562965648545466694377978986496000000000000:ℤ))
    else
      (if j.val < 101 then
      (988364074141213636667359449474662400000000000000:ℤ)
    else
      (24709101853530340916683986236866560000000000000000:ℤ))))))))
def rowRow28 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (2:ℤ)
    else
      (50:ℤ)))
    else
      (if j.val < 16 then
      (1250:ℤ)
    else
      (if j.val < 17 then
      (31250:ℤ)
    else
      (781250:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (19531250:ℤ)
    else
      (if j.val < 20 then
      (488281250:ℤ)
    else
      (12207031250:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (4:ℤ)
    else
      (100:ℤ))
    else
      (if j.val < 24 then
      (2500:ℤ)
    else
      (4459069440000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (111476736000000:ℤ)
    else
      (if j.val < 27 then
      (2786918400000000:ℤ)
    else
      (69672960000000000:ℤ)))
    else
      (if j.val < 29 then
      (1741824000000000000:ℤ)
    else
      (if j.val < 30 then
      (43545600000000000000:ℤ)
    else
      (1088640000000000000000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (27216000000000000000000:ℤ)
    else
      (if j.val < 33 then
      (680400000000000000000000:ℤ)
    else
      (17010000000000000000000000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (13377208320000:ℤ)
    else
      (334430208000000:ℤ))
    else
      (if j.val < 37 then
      (8360755200000000:ℤ)
    else
      (209018880000000000:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (5225472000000000000:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (if j.val < 43 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (if j.val < 53 then
      (1590664021659353088000000:ℤ)
    else
      (39766600541483827200000000:ℤ)))
    else
      (if j.val < 55 then
      (994165013537095680000000000:ℤ)
    else
      (if j.val < 56 then
      (24854125338427392000000000000:ℤ)
    else
      (621353133460684800000000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (15533828336517120000000000000000:ℤ)
    else
      (if j.val < 59 then
      (388345708412928000000000000000000:ℤ)
    else
      (9708642710323200000000000000000000:ℤ)))
    else
      (if j.val < 61 then
      (3181328043318706176000000:ℤ)
    else
      (if j.val < 62 then
      (79533201082967654400000000:ℤ)
    else
      (1988330027074191360000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (3546440664144359722435215360000000000:ℤ)
    else
      (if j.val < 65 then
      (88661016603608993060880384000000000000:ℤ)
    else
      (2216525415090224826522009600000000000000:ℤ)))
    else
      (if j.val < 67 then
      (55413135377255620663050240000000000000000:ℤ)
    else
      (if j.val < 68 then
      (1385328384431390516576256000000000000000000:ℤ)
    else
      (34633209610784762914406400000000000000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (865830240269619072860160000000000000000000000:ℤ)
    else
      (if j.val < 71 then
      (21645756006740476821504000000000000000000000000:ℤ)
    else
      (541143900168511920537600000000000000000000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (13528597504212798013440000000000000000000000000000:ℤ)
    else
      (10639321992433079167305646080000000000:ℤ))
    else
      (if j.val < 75 then
      (265983049810826979182641152000000000000:ℤ)
    else
      (6649576245270674479566028800000000000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (166239406131766861989150720000000000000000:ℤ)
    else
      (if j.val < 78 then
      (4155985153294171549728768000000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (if j.val < 81 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (0:ℤ)
    else
      (if j.val < 84 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (0:ℤ)
    else
      (if j.val < 91 then
      (0:ℤ)
    else
      (1265106014900753454934220095327567872000000000000:ℤ)))
    else
      (if j.val < 93 then
      (31627650372518836373355502383189196800000000000000:ℤ)
    else
      (if j.val < 94 then
      (790691259312970909333887559579729920000000000000000:ℤ)
    else
      (19767281482824272733347188989493248000000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (494182037070606818333679724737331200000000000000000000:ℤ)
    else
      (if j.val < 97 then
      (12354550926765170458341993118433280000000000000000000000:ℤ)
    else
      (308863773169129261458549827960832000000000000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (7721594329228231536463745699020800000000000000000000000000:ℤ)
    else
      (2530212029801506909868440190655135744000000000000:ℤ))
    else
      (if j.val < 101 then
      (63255300745037672746711004766378393600000000000000:ℤ)
    else
      (1581382518625941818667775119159459840000000000000000:ℤ))))))))
def rowRow29 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 4 then
      (15625:ℤ)
    else
      (if j.val < 5 then
      (390625:ℤ)
    else
      (9765625:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (244140625:ℤ)
    else
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (152587890625:ℤ)))
    else
      (if j.val < 10 then
      (3814697265625:ℤ)
    else
      (if j.val < 11 then
      (95367431640625:ℤ)
    else
      (2384185791015625:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (59604644775390625:ℤ)
    else
      (if j.val < 14 then
      (9:ℤ)
    else
      (225:ℤ)))
    else
      (if j.val < 16 then
      (5625:ℤ)
    else
      (if j.val < 17 then
      (140625:ℤ)
    else
      (3515625:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (87890625:ℤ)
    else
      (if j.val < 20 then
      (2197265625:ℤ)
    else
      (54931640625:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (81:ℤ)
    else
      (2025:ℤ))
    else
      (if j.val < 24 then
      (50625:ℤ)
    else
      (-4459069440000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-111476736000000:ℤ)
    else
      (if j.val < 27 then
      (-2786918400000000:ℤ)
    else
      (-69672960000000000:ℤ)))
    else
      (if j.val < 29 then
      (-1741824000000000000:ℤ)
    else
      (if j.val < 30 then
      (-43545600000000000000:ℤ)
    else
      (-1088640000000000000000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-27216000000000000000000:ℤ)
    else
      (if j.val < 33 then
      (-680400000000000000000000:ℤ)
    else
      (-17010000000000000000000000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-40131624960000:ℤ)
    else
      (-1003290624000000:ℤ))
    else
      (if j.val < 37 then
      (-25082265600000000:ℤ)
    else
      (-627056640000000000:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-15676416000000000000:ℤ)
    else
      (if j.val < 40 then
      (88370223425519616000000:ℤ)
    else
      (2209255585637990400000000:ℤ)))
    else
      (if j.val < 42 then
      (55231389640949760000000000:ℤ)
    else
      (if j.val < 43 then
      (1380784741023744000000000000:ℤ)
    else
      (34519618525593600000000000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (862990463139840000000000000000:ℤ)
    else
      (if j.val < 46 then
      (21574761578496000000000000000000:ℤ)
    else
      (539369039462400000000000000000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (13484225986560000000000000000000000:ℤ)
    else
      (337105649664000000000000000000000000:ℤ))
    else
      (if j.val < 50 then
      (8427641241600000000000000000000000000:ℤ)
    else
      (210691031040000000000000000000000000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (5267275776000000000000000000000000000000:ℤ)
    else
      (if j.val < 53 then
      (795332010829676544000000:ℤ)
    else
      (19883300270741913600000000:ℤ)))
    else
      (if j.val < 55 then
      (497082506768547840000000000:ℤ)
    else
      (if j.val < 56 then
      (12427062669213696000000000000:ℤ)
    else
      (310676566730342400000000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (7766914168258560000000000000000:ℤ)
    else
      (if j.val < 59 then
      (194172854206464000000000000000000:ℤ)
    else
      (4854321355161600000000000000000000:ℤ)))
    else
      (if j.val < 61 then
      (7157988097467088896000000:ℤ)
    else
      (if j.val < 62 then
      (178949702436677222400000000:ℤ)
    else
      (4473742560916930560000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-394048962682706635826135040000000000:ℤ)
    else
      (if j.val < 65 then
      (-9851224067067665895653376000000000000:ℤ)
    else
      (-246280601676691647391334400000000000000:ℤ)))
    else
      (if j.val < 67 then
      (-6157015041917291184783360000000000000000:ℤ)
    else
      (if j.val < 68 then
      (-153925376047932279619584000000000000000000:ℤ)
    else
      (-3848134401198306990489600000000000000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-96203360029957674762240000000000000000000000:ℤ)
    else
      (if j.val < 71 then
      (-2405084000748941869056000000000000000000000000:ℤ)
    else
      (-60127100018723546726400000000000000000000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-1503177500468088668160000000000000000000000000000:ℤ)
    else
      (-3546440664144359722435215360000000000:ℤ))
    else
      (if j.val < 75 then
      (-88661016603608993060880384000000000000:ℤ)
    else
      (-2216525415090224826522009600000000000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-55413135377255620663050240000000000000000:ℤ)
    else
      (if j.val < 78 then
      (-1385328384431390516576256000000000000000000:ℤ)
    else
      (7809296388276255894655679600787456000000000000:ℤ)))
    else
      (if j.val < 80 then
      (195232409706906397366391990019686400000000000000:ℤ)
    else
      (if j.val < 81 then
      (4880810242672659934159799750492160000000000000000:ℤ)
    else
      (122020256066816498353994993762304000000000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (3050506401670412458849874844057600000000000000000000:ℤ)
    else
      (if j.val < 84 then
      (76262660041760311471246871101440000000000000000000000:ℤ)
    else
      (1906566501044007786781171777536000000000000000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (47664162526100194669529294438400000000000000000000000000:ℤ)
    else
      (1191604063152504866738232360960000000000000000000000000000:ℤ))
    else
      (if j.val < 88 then
      (29790101578812621668455809024000000000000000000000000000000:ℤ)
    else
      (744752539470315541711395225600000000000000000000000000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (18618813486757888542784880640000000000000000000000000000000000:ℤ)
    else
      (if j.val < 91 then
      (465470337168947213569622016000000000000000000000000000000000000:ℤ)
    else
      (70283667494486303051901116407087104000000000000:ℤ)))
    else
      (if j.val < 93 then
      (1757091687362157576297527910177177600000000000000:ℤ)
    else
      (if j.val < 94 then
      (43927292184053939407438197754429440000000000000000:ℤ)
    else
      (1098182304601348485185954943860736000000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (27454557615033712129648873596518400000000000000000000:ℤ)
    else
      (if j.val < 97 then
      (686363940375842803241221839912960000000000000000000000:ℤ)
    else
      (17159098509396070081030545997824000000000000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (428977462734901752025763649945600000000000000000000000000:ℤ)
    else
      (632553007450376727467110047663783936000000000000:ℤ))
    else
      (if j.val < 101 then
      (15813825186259418186677751191594598400000000000000:ℤ)
    else
      (395345629656485454666943779789864960000000000000000:ℤ))))))))
def rowRow30 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (15:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (375:ℤ)
    else
      (if j.val < 27 then
      (9375:ℤ)
    else
      (234375:ℤ)))
    else
      (if j.val < 29 then
      (5859375:ℤ)
    else
      (if j.val < 30 then
      (146484375:ℤ)
    else
      (3662109375:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (91552734375:ℤ)
    else
      (if j.val < 33 then
      (2288818359375:ℤ)
    else
      (57220458984375:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (135:ℤ)
    else
      (3375:ℤ))
    else
      (if j.val < 37 then
      (84375:ℤ)
    else
      (2109375:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (52734375:ℤ)
    else
      (if j.val < 40 then
      (-594542592000:ℤ)
    else
      (-14863564800000:ℤ)))
    else
      (if j.val < 42 then
      (-371589120000000:ℤ)
    else
      (if j.val < 43 then
      (-9289728000000000:ℤ)
    else
      (-232243200000000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (-5806080000000000000:ℤ)
    else
      (if j.val < 46 then
      (-145152000000000000000:ℤ)
    else
      (-3628800000000000000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (-90720000000000000000000:ℤ)
    else
      (-2268000000000000000000000:ℤ))
    else
      (if j.val < 50 then
      (-56700000000000000000000000:ℤ)
    else
      (-1417500000000000000000000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (-35437500000000000000000000000:ℤ)
    else
      (if j.val < 53 then
      (-5350883328000:ℤ)
    else
      (-133772083200000:ℤ)))
    else
      (if j.val < 55 then
      (-3344302080000000:ℤ)
    else
      (if j.val < 56 then
      (-83607552000000000:ℤ)
    else
      (-2090188800000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (-52254720000000000000:ℤ)
    else
      (if j.val < 59 then
      (-1306368000000000000000:ℤ)
    else
      (-32659200000000000000000:ℤ)))
    else
      (if j.val < 61 then
      (-48157949952000:ℤ)
    else
      (if j.val < 62 then
      (-1203948748800000:ℤ)
    else
      (-30098718720000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (3976660054148382720000000:ℤ)
    else
      (if j.val < 65 then
      (99416501353709568000000000:ℤ)
    else
      (2485412533842739200000000000:ℤ)))
    else
      (if j.val < 67 then
      (62135313346068480000000000000:ℤ)
    else
      (if j.val < 68 then
      (1553382833651712000000000000000:ℤ)
    else
      (38834570841292800000000000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (970864271032320000000000000000000:ℤ)
    else
      (if j.val < 71 then
      (24271606775808000000000000000000000:ℤ)
    else
      (606790169395200000000000000000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (15169754234880000000000000000000000000:ℤ)
    else
      (35789940487335444480000000:ℤ))
    else
      (if j.val < 75 then
      (894748512183386112000000000:ℤ)
    else
      (22368712804584652800000000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (559217820114616320000000000000:ℤ)
    else
      (if j.val < 78 then
      (13980445502865408000000000000000:ℤ)
    else
      (-105079723382055102886969344000000000:ℤ)))
    else
      (if j.val < 80 then
      (-2626993084551377572174233600000000000:ℤ)
    else
      (if j.val < 81 then
      (-65674827113784439304355840000000000000:ℤ)
    else
      (-1641870677844610982608896000000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (-41046766946115274565222400000000000000000:ℤ)
    else
      (if j.val < 84 then
      (-1026169173652881864130560000000000000000000:ℤ)
    else
      (-25654229341322046603264000000000000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (-641355733533051165081600000000000000000000000:ℤ)
    else
      (-16033893338326279127040000000000000000000000000:ℤ))
    else
      (if j.val < 88 then
      (-400847333458156978176000000000000000000000000000:ℤ)
    else
      (-10021183336453924454400000000000000000000000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (-250529583411348111360000000000000000000000000000000:ℤ)
    else
      (if j.val < 91 then
      (-6263239585283702784000000000000000000000000000000000:ℤ)
    else
      (-945717510438495925982724096000000000:ℤ)))
    else
      (if j.val < 93 then
      (-23642937760962398149568102400000000000:ℤ)
    else
      (if j.val < 94 then
      (-591073444024059953739202560000000000000:ℤ)
    else
      (-14776836100601498843480064000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (-369420902515037471087001600000000000000000:ℤ)
    else
      (if j.val < 97 then
      (-9235522562875936777175040000000000000000000:ℤ)
    else
      (-230888064071898419429376000000000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (-5772201601797460485734400000000000000000000000:ℤ)
    else
      (-8511457593946463333844516864000000000:ℤ))
    else
      (if j.val < 101 then
      (-212786439848661583346112921600000000000:ℤ)
    else
      (-5319660996216539583652823040000000000000:ℤ))))))))
def rowRow31 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 4 then
      (15625:ℤ)
    else
      (if j.val < 5 then
      (390625:ℤ)
    else
      (9765625:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (244140625:ℤ)
    else
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (152587890625:ℤ)))
    else
      (if j.val < 10 then
      (3814697265625:ℤ)
    else
      (if j.val < 11 then
      (95367431640625:ℤ)
    else
      (2384185791015625:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (59604644775390625:ℤ)
    else
      (if j.val < 14 then
      (9:ℤ)
    else
      (225:ℤ)))
    else
      (if j.val < 16 then
      (5625:ℤ)
    else
      (if j.val < 17 then
      (140625:ℤ)
    else
      (3515625:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (87890625:ℤ)
    else
      (if j.val < 20 then
      (2197265625:ℤ)
    else
      (54931640625:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (81:ℤ)
    else
      (2025:ℤ))
    else
      (if j.val < 24 then
      (50625:ℤ)
    else
      (-8918138880000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-222953472000000:ℤ)
    else
      (if j.val < 27 then
      (-5573836800000000:ℤ)
    else
      (-139345920000000000:ℤ)))
    else
      (if j.val < 29 then
      (-3483648000000000000:ℤ)
    else
      (if j.val < 30 then
      (-87091200000000000000:ℤ)
    else
      (-2177280000000000000000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-54432000000000000000000:ℤ)
    else
      (if j.val < 33 then
      (-1360800000000000000000000:ℤ)
    else
      (-34020000000000000000000000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-80263249920000:ℤ)
    else
      (-2006581248000000:ℤ))
    else
      (if j.val < 37 then
      (-50164531200000000:ℤ)
    else
      (-1254113280000000000:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-31352832000000000000:ℤ)
    else
      (if j.val < 40 then
      (353480893702078464000000:ℤ)
    else
      (8837022342551961600000000:ℤ)))
    else
      (if j.val < 42 then
      (220925558563799040000000000:ℤ)
    else
      (if j.val < 43 then
      (5523138964094976000000000000:ℤ)
    else
      (138078474102374400000000000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (3451961852559360000000000000000:ℤ)
    else
      (if j.val < 46 then
      (86299046313984000000000000000000:ℤ)
    else
      (2157476157849600000000000000000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (53936903946240000000000000000000000:ℤ)
    else
      (1348422598656000000000000000000000000:ℤ))
    else
      (if j.val < 50 then
      (33710564966400000000000000000000000000:ℤ)
    else
      (842764124160000000000000000000000000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (21069103104000000000000000000000000000000:ℤ)
    else
      (if j.val < 53 then
      (3181328043318706176000000:ℤ)
    else
      (79533201082967654400000000:ℤ)))
    else
      (if j.val < 55 then
      (1988330027074191360000000000:ℤ)
    else
      (if j.val < 56 then
      (49708250676854784000000000000:ℤ)
    else
      (1242706266921369600000000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (31067656673034240000000000000000:ℤ)
    else
      (if j.val < 59 then
      (776691416825856000000000000000000:ℤ)
    else
      (19417285420646400000000000000000000:ℤ)))
    else
      (if j.val < 61 then
      (28631952389868355584000000:ℤ)
    else
      (if j.val < 62 then
      (715798809746708889600000000:ℤ)
    else
      (17894970243667722240000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-3152391701461653086609080320000000000:ℤ)
    else
      (if j.val < 65 then
      (-78809792536541327165227008000000000000:ℤ)
    else
      (-1970244813413533179130675200000000000000:ℤ)))
    else
      (if j.val < 67 then
      (-49256120335338329478266880000000000000000:ℤ)
    else
      (if j.val < 68 then
      (-1231403008383458236956672000000000000000000:ℤ)
    else
      (-30785075209586455923916800000000000000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-769626880239661398097920000000000000000000000:ℤ)
    else
      (if j.val < 71 then
      (-19240672005991534952448000000000000000000000000:ℤ)
    else
      (-481016800149788373811200000000000000000000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-12025420003744709345280000000000000000000000000000:ℤ)
    else
      (-28371525313154877779481722880000000000:ℤ))
    else
      (if j.val < 75 then
      (-709288132828871944487043072000000000000:ℤ)
    else
      (-17732203320721798612176076800000000000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-443305083018044965304401920000000000000000:ℤ)
    else
      (if j.val < 78 then
      (-11082627075451124132610048000000000000000000:ℤ)
    else
      (124948742212420094314490873612599296000000000000:ℤ)))
    else
      (if j.val < 80 then
      (3123718555310502357862271840314982400000000000000:ℤ)
    else
      (if j.val < 81 then
      (78092963882762558946556796007874560000000000000000:ℤ)
    else
      (1952324097069063973663919900196864000000000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (48808102426726599341597997504921600000000000000000000:ℤ)
    else
      (if j.val < 84 then
      (1220202560668164983539949937623040000000000000000000000:ℤ)
    else
      (30505064016704124588498748440576000000000000000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (762626600417603114712468711014400000000000000000000000000:ℤ)
    else
      (19065665010440077867811717775360000000000000000000000000000:ℤ))
    else
      (if j.val < 88 then
      (476641625261001946695292944384000000000000000000000000000000:ℤ)
    else
      (11916040631525048667382323609600000000000000000000000000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (297901015788126216684558090240000000000000000000000000000000000:ℤ)
    else
      (if j.val < 91 then
      (7447525394703155417113952256000000000000000000000000000000000000:ℤ)
    else
      (1124538679911780848830417862513393664000000000000:ℤ)))
    else
      (if j.val < 93 then
      (28113466997794521220760446562834841600000000000000:ℤ)
    else
      (if j.val < 94 then
      (702836674944863030519011164070871040000000000000000:ℤ)
    else
      (17570916873621575762975279101771776000000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (439272921840539394074381977544294400000000000000000000:ℤ)
    else
      (if j.val < 97 then
      (10981823046013484851859549438607360000000000000000000000:ℤ)
    else
      (274545576150337121296488735965184000000000000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (6863639403758428032412218399129600000000000000000000000000:ℤ)
    else
      (10120848119206027639473760762620542976000000000000:ℤ))
    else
      (if j.val < 101 then
      (253021202980150690986844019065513574400000000000000:ℤ)
    else
      (6325530074503767274671100476637839360000000000000000:ℤ))))))))
def rowRow32 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (25:ℤ)
    else
      (625:ℤ)))
    else
      (if j.val < 4 then
      (15625:ℤ)
    else
      (if j.val < 5 then
      (390625:ℤ)
    else
      (9765625:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (244140625:ℤ)
    else
      (if j.val < 8 then
      (6103515625:ℤ)
    else
      (152587890625:ℤ)))
    else
      (if j.val < 10 then
      (3814697265625:ℤ)
    else
      (if j.val < 11 then
      (95367431640625:ℤ)
    else
      (2384185791015625:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (59604644775390625:ℤ)
    else
      (if j.val < 14 then
      (9:ℤ)
    else
      (225:ℤ)))
    else
      (if j.val < 16 then
      (5625:ℤ)
    else
      (if j.val < 17 then
      (140625:ℤ)
    else
      (3515625:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (87890625:ℤ)
    else
      (if j.val < 20 then
      (2197265625:ℤ)
    else
      (54931640625:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (81:ℤ)
    else
      (2025:ℤ))
    else
      (if j.val < 24 then
      (50625:ℤ)
    else
      (-2229534720000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-55738368000000:ℤ)
    else
      (if j.val < 27 then
      (-1393459200000000:ℤ)
    else
      (-34836480000000000:ℤ)))
    else
      (if j.val < 29 then
      (-870912000000000000:ℤ)
    else
      (if j.val < 30 then
      (-21772800000000000000:ℤ)
    else
      (-544320000000000000000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-13608000000000000000000:ℤ)
    else
      (if j.val < 33 then
      (-340200000000000000000000:ℤ)
    else
      (-8505000000000000000000000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-20065812480000:ℤ)
    else
      (-501645312000000:ℤ))
    else
      (if j.val < 37 then
      (-12541132800000000:ℤ)
    else
      (-313528320000000000:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-7838208000000000000:ℤ)
    else
      (if j.val < 40 then
      (22092555856379904000000:ℤ)
    else
      (552313896409497600000000:ℤ)))
    else
      (if j.val < 42 then
      (13807847410237440000000000:ℤ)
    else
      (if j.val < 43 then
      (345196185255936000000000000:ℤ)
    else
      (8629904631398400000000000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (215747615784960000000000000000:ℤ)
    else
      (if j.val < 46 then
      (5393690394624000000000000000000:ℤ)
    else
      (134842259865600000000000000000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (3371056496640000000000000000000000:ℤ)
    else
      (84276412416000000000000000000000000:ℤ))
    else
      (if j.val < 50 then
      (2106910310400000000000000000000000000:ℤ)
    else
      (52672757760000000000000000000000000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (1316818944000000000000000000000000000000:ℤ)
    else
      (if j.val < 53 then
      (198833002707419136000000:ℤ)
    else
      (4970825067685478400000000:ℤ)))
    else
      (if j.val < 55 then
      (124270626692136960000000000:ℤ)
    else
      (if j.val < 56 then
      (3106765667303424000000000000:ℤ)
    else
      (77669141682585600000000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (1941728542064640000000000000000:ℤ)
    else
      (if j.val < 59 then
      (48543213551616000000000000000000:ℤ)
    else
      (1213580338790400000000000000000000:ℤ)))
    else
      (if j.val < 61 then
      (1789497024366772224000000:ℤ)
    else
      (if j.val < 62 then
      (44737425609169305600000000:ℤ)
    else
      (1118435640229232640000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-49256120335338329478266880000000000:ℤ)
    else
      (if j.val < 65 then
      (-1231403008383458236956672000000000000:ℤ)
    else
      (-30785075209586455923916800000000000000:ℤ)))
    else
      (if j.val < 67 then
      (-769626880239661398097920000000000000000:ℤ)
    else
      (if j.val < 68 then
      (-19240672005991534952448000000000000000000:ℤ)
    else
      (-481016800149788373811200000000000000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-12025420003744709345280000000000000000000000:ℤ)
    else
      (if j.val < 71 then
      (-300635500093617733632000000000000000000000000:ℤ)
    else
      (-7515887502340443340800000000000000000000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-187897187558511083520000000000000000000000000000:ℤ)
    else
      (-443305083018044965304401920000000000:ℤ))
    else
      (if j.val < 75 then
      (-11082627075451124132610048000000000000:ℤ)
    else
      (-277065676886278103315251200000000000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-6926641922156952582881280000000000000000:ℤ)
    else
      (if j.val < 78 then
      (-173166048053923814572032000000000000000000:ℤ)
    else
      (488081024267265993415979975049216000000000000:ℤ)))
    else
      (if j.val < 80 then
      (12202025606681649835399499376230400000000000000:ℤ)
    else
      (if j.val < 81 then
      (305050640167041245884987484405760000000000000000:ℤ)
    else
      (7626266004176031147124687110144000000000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (190656650104400778678117177753600000000000000000000:ℤ)
    else
      (if j.val < 84 then
      (4766416252610019466952929443840000000000000000000000:ℤ)
    else
      (119160406315250486673823236096000000000000000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (2979010157881262166845580902400000000000000000000000000:ℤ)
    else
      (74475253947031554171139522560000000000000000000000000000:ℤ))
    else
      (if j.val < 88 then
      (1861881348675788854278488064000000000000000000000000000000:ℤ)
    else
      (46547033716894721356962201600000000000000000000000000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (1163675842922368033924055040000000000000000000000000000000000:ℤ)
    else
      (if j.val < 91 then
      (29091896073059200848101376000000000000000000000000000000000000:ℤ)
    else
      (4392729218405393940743819775442944000000000000:ℤ)))
    else
      (if j.val < 93 then
      (109818230460134848518595494386073600000000000000:ℤ)
    else
      (if j.val < 94 then
      (2745455761503371212964887359651840000000000000000:ℤ)
    else
      (68636394037584280324122183991296000000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (1715909850939607008103054599782400000000000000000000:ℤ)
    else
      (if j.val < 97 then
      (42897746273490175202576364994560000000000000000000000:ℤ)
    else
      (1072443656837254380064409124864000000000000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (26811091420931359501610228121600000000000000000000000000:ℤ)
    else
      (39534562965648545466694377978986496000000000000:ℤ))
    else
      (if j.val < 101 then
      (988364074141213636667359449474662400000000000000:ℤ)
    else
      (24709101853530340916683986236866560000000000000000:ℤ))))))))
def rowRow33 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (6:ℤ)
    else
      (150:ℤ)))
    else
      (if j.val < 16 then
      (3750:ℤ)
    else
      (if j.val < 17 then
      (93750:ℤ)
    else
      (2343750:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (58593750:ℤ)
    else
      (if j.val < 20 then
      (1464843750:ℤ)
    else
      (36621093750:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (108:ℤ)
    else
      (2700:ℤ))
    else
      (if j.val < 24 then
      (67500:ℤ)
    else
      (-1486356480000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-37158912000000:ℤ)
    else
      (if j.val < 27 then
      (-928972800000000:ℤ)
    else
      (-23224320000000000:ℤ)))
    else
      (if j.val < 29 then
      (-580608000000000000:ℤ)
    else
      (if j.val < 30 then
      (-14515200000000000000:ℤ)
    else
      (-362880000000000000000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-9072000000000000000000:ℤ)
    else
      (if j.val < 33 then
      (-226800000000000000000000:ℤ)
    else
      (-5670000000000000000000000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-40131624960000:ℤ)
    else
      (-1003290624000000:ℤ))
    else
      (if j.val < 37 then
      (-25082265600000000:ℤ)
    else
      (-627056640000000000:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-15676416000000000000:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (if j.val < 43 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (if j.val < 53 then
      (530221340553117696000000:ℤ)
    else
      (13255533513827942400000000:ℤ)))
    else
      (if j.val < 55 then
      (331388337845698560000000000:ℤ)
    else
      (if j.val < 56 then
      (8284708446142464000000000000:ℤ)
    else
      (207117711153561600000000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (5177942778839040000000000000000:ℤ)
    else
      (if j.val < 59 then
      (129448569470976000000000000000000:ℤ)
    else
      (3236214236774400000000000000000000:ℤ)))
    else
      (if j.val < 61 then
      (9543984129956118528000000:ℤ)
    else
      (if j.val < 62 then
      (238599603248902963200000000:ℤ)
    else
      (5964990081222574080000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-131349654227568878608711680000000000:ℤ)
    else
      (if j.val < 65 then
      (-3283741355689221965217792000000000000:ℤ)
    else
      (-82093533892230549130444800000000000000:ℤ)))
    else
      (if j.val < 67 then
      (-2052338347305763728261120000000000000000:ℤ)
    else
      (if j.val < 68 then
      (-51308458682644093206528000000000000000000:ℤ)
    else
      (-1282711467066102330163200000000000000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-32067786676652558254080000000000000000000000:ℤ)
    else
      (if j.val < 71 then
      (-801694666916313956352000000000000000000000000:ℤ)
    else
      (-20042366672907848908800000000000000000000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-501059166822696222720000000000000000000000000000:ℤ)
    else
      (-3546440664144359722435215360000000000:ℤ))
    else
      (if j.val < 75 then
      (-88661016603608993060880384000000000000:ℤ)
    else
      (-2216525415090224826522009600000000000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-55413135377255620663050240000000000000000:ℤ)
    else
      (if j.val < 78 then
      (-1385328384431390516576256000000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (if j.val < 81 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (0:ℤ)
    else
      (if j.val < 84 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (0:ℤ)
    else
      (if j.val < 91 then
      (0:ℤ)
    else
      (46855778329657535367934077604724736000000000000:ℤ)))
    else
      (if j.val < 93 then
      (1171394458241438384198351940118118400000000000000:ℤ)
    else
      (if j.val < 94 then
      (29284861456035959604958798502952960000000000000000:ℤ)
    else
      (732121536400898990123969962573824000000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (18303038410022474753099249064345600000000000000000000:ℤ)
    else
      (if j.val < 97 then
      (457575960250561868827481226608640000000000000000000000:ℤ)
    else
      (11439399006264046720687030665216000000000000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (285984975156601168017175766630400000000000000000000000000:ℤ)
    else
      (843404009933835636622813396885045248000000000000:ℤ))
    else
      (if j.val < 101 then
      (21085100248345890915570334922126131200000000000000:ℤ)
    else
      (527127506208647272889258373053153280000000000000000:ℤ))))))))
def rowRow34 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (10:ℤ)
    else
      (500:ℤ)))
    else
      (if j.val < 4 then
      (18750:ℤ)
    else
      (if j.val < 5 then
      (625000:ℤ)
    else
      (19531250:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (585937500:ℤ)
    else
      (if j.val < 8 then
      (17089843750:ℤ)
    else
      (488281250000:ℤ)))
    else
      (if j.val < 10 then
      (13732910156250:ℤ)
    else
      (if j.val < 11 then
      (381469726562500:ℤ)
    else
      (10490417480468750:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (286102294921875000:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (10:ℤ)))
    else
      (if j.val < 16 then
      (500:ℤ)
    else
      (if j.val < 17 then
      (18750:ℤ)
    else
      (625000:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (19531250:ℤ)
    else
      (if j.val < 20 then
      (585937500:ℤ)
    else
      (17089843750:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (10:ℤ))
    else
      (if j.val < 24 then
      (500:ℤ)
    else
      (891813888000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (66886041600000:ℤ)
    else
      (if j.val < 27 then
      (2786918400000000:ℤ)
    else
      (97542144000000000:ℤ)))
    else
      (if j.val < 29 then
      (3135283200000000000:ℤ)
    else
      (if j.val < 30 then
      (95800320000000000000:ℤ)
    else
      (2830464000000000000000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (81648000000000000000000:ℤ)
    else
      (if j.val < 33 then
      (2313360000000000000000000:ℤ)
    else
      (64638000000000000000000000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (891813888000:ℤ)
    else
      (66886041600000:ℤ))
    else
      (if j.val < 37 then
      (2786918400000000:ℤ)
    else
      (97542144000000000:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (3135283200000000000:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (7953320108296765440000000:ℤ)))
    else
      (if j.val < 42 then
      (397666005414838272000000000:ℤ)
    else
      (if j.val < 43 then
      (14912475203056435200000000000:ℤ)
    else
      (497082506768547840000000000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (15533828336517120000000000000000:ℤ)
    else
      (if j.val < 46 then
      (466014850095513600000000000000000:ℤ)
    else
      (13592099794452480000000000000000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (388345708412928000000000000000000000:ℤ)
    else
      (10922223049113600000000000000000000000:ℤ))
    else
      (if j.val < 50 then
      (303395084697600000000000000000000000000:ℤ)
    else
      (8343364829184000000000000000000000000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (227546313523200000000000000000000000000000:ℤ)
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (7953320108296765440000000:ℤ)))
    else
      (if j.val < 55 then
      (397666005414838272000000000:ℤ)
    else
      (if j.val < 56 then
      (14912475203056435200000000000:ℤ)
    else
      (497082506768547840000000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (15533828336517120000000000000000:ℤ)
    else
      (if j.val < 59 then
      (466014850095513600000000000000000:ℤ)
    else
      (13592099794452480000000000000000000:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (7953320108296765440000000:ℤ)
    else
      (397666005414838272000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (709288132828871944487043072000000000:ℤ)
    else
      (if j.val < 65 then
      (53196609962165395836528230400000000000:ℤ)
    else
      (2216525415090224826522009600000000000000:ℤ)))
    else
      (if j.val < 67 then
      (77578389528157868928270336000000000000000:ℤ)
    else
      (if j.val < 68 then
      (2493591091976502929837260800000000000000000:ℤ)
    else
      (76193061143726478411694080000000000000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (2251158624701009589436416000000000000000000000:ℤ)
    else
      (if j.val < 71 then
      (64937268020221430464512000000000000000000000000:ℤ)
    else
      (1839889260572940529827840000000000000000000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (51408670516008632451072000000000000000000000000000:ℤ)
    else
      (709288132828871944487043072000000000:ℤ))
    else
      (if j.val < 75 then
      (53196609962165395836528230400000000000:ℤ)
    else
      (2216525415090224826522009600000000000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (77578389528157868928270336000000000000000:ℤ)
    else
      (if j.val < 78 then
      (2493591091976502929837260800000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 80 then
      (6325530074503767274671100476637839360000000000000:ℤ)
    else
      (if j.val < 81 then
      (316276503725188363733555023831891968000000000000000:ℤ)
    else
      (11860368889694563640008313393695948800000000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (395345629656485454666943779789864960000000000000000000:ℤ)
    else
      (if j.val < 84 then
      (12354550926765170458341993118433280000000000000000000000:ℤ)
    else
      (370636527802955113750259793552998400000000000000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (10810232060919524151049243978629120000000000000000000000000:ℤ)
    else
      (308863773169129261458549827960832000000000000000000000000000:ℤ))
    else
      (if j.val < 88 then
      (8686793620381760478521713911398400000000000000000000000000000:ℤ)
    else
      (241299822788382235514492053094400000000000000000000000000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (6635745126680511476648531460096000000000000000000000000000000000:ℤ)
    else
      (if j.val < 91 then
      (180974867091286676635869039820800000000000000000000000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 93 then
      (6325530074503767274671100476637839360000000000000:ℤ)
    else
      (if j.val < 94 then
      (316276503725188363733555023831891968000000000000000:ℤ)
    else
      (11860368889694563640008313393695948800000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (395345629656485454666943779789864960000000000000000000:ℤ)
    else
      (if j.val < 97 then
      (12354550926765170458341993118433280000000000000000000000:ℤ)
    else
      (370636527802955113750259793552998400000000000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (10810232060919524151049243978629120000000000000000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 101 then
      (6325530074503767274671100476637839360000000000000:ℤ)
    else
      (316276503725188363733555023831891968000000000000000:ℤ))))))))
def rowRow35 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (10:ℤ)
    else
      (500:ℤ)))
    else
      (if j.val < 4 then
      (18750:ℤ)
    else
      (if j.val < 5 then
      (625000:ℤ)
    else
      (19531250:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (585937500:ℤ)
    else
      (if j.val < 8 then
      (17089843750:ℤ)
    else
      (488281250000:ℤ)))
    else
      (if j.val < 10 then
      (13732910156250:ℤ)
    else
      (if j.val < 11 then
      (381469726562500:ℤ)
    else
      (10490417480468750:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (286102294921875000:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (90:ℤ)))
    else
      (if j.val < 16 then
      (4500:ℤ)
    else
      (if j.val < 17 then
      (168750:ℤ)
    else
      (5625000:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (175781250:ℤ)
    else
      (if j.val < 20 then
      (5273437500:ℤ)
    else
      (153808593750:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (810:ℤ))
    else
      (if j.val < 24 then
      (40500:ℤ)
    else
      (-891813888000:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-66886041600000:ℤ)
    else
      (if j.val < 27 then
      (-2786918400000000:ℤ)
    else
      (-97542144000000000:ℤ)))
    else
      (if j.val < 29 then
      (-3135283200000000000:ℤ)
    else
      (if j.val < 30 then
      (-95800320000000000000:ℤ)
    else
      (-2830464000000000000000:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-81648000000000000000000:ℤ)
    else
      (if j.val < 33 then
      (-2313360000000000000000000:ℤ)
    else
      (-64638000000000000000000000:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-8026324992000:ℤ)
    else
      (-601974374400000:ℤ))
    else
      (if j.val < 37 then
      (-25082265600000000:ℤ)
    else
      (-877879296000000000:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-28217548800000000000:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (883702234255196160000000:ℤ)))
    else
      (if j.val < 42 then
      (44185111712759808000000000:ℤ)
    else
      (if j.val < 43 then
      (1656941689228492800000000000:ℤ)
    else
      (55231389640949760000000000000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (1725980926279680000000000000000:ℤ)
    else
      (if j.val < 46 then
      (51779427788390400000000000000000:ℤ)
    else
      (1510233310494720000000000000000000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (43149523156992000000000000000000000:ℤ)
    else
      (1213580338790400000000000000000000000:ℤ))
    else
      (if j.val < 50 then
      (33710564966400000000000000000000000000:ℤ)
    else
      (927040536576000000000000000000000000000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (25282923724800000000000000000000000000000:ℤ)
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (7953320108296765440000000:ℤ)))
    else
      (if j.val < 55 then
      (397666005414838272000000000:ℤ)
    else
      (if j.val < 56 then
      (14912475203056435200000000000:ℤ)
    else
      (497082506768547840000000000000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (15533828336517120000000000000000:ℤ)
    else
      (if j.val < 59 then
      (466014850095513600000000000000000:ℤ)
    else
      (13592099794452480000000000000000000:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (71579880974670888960000000:ℤ)
    else
      (3578994048733544448000000000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-78809792536541327165227008000000000:ℤ)
    else
      (if j.val < 65 then
      (-5910734440240599537392025600000000000:ℤ)
    else
      (-246280601676691647391334400000000000000:ℤ)))
    else
      (if j.val < 67 then
      (-8619821058684207658696704000000000000000:ℤ)
    else
      (if j.val < 68 then
      (-277065676886278103315251200000000000000000:ℤ)
    else
      (-8465895682636275379077120000000000000000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-250128736077889954381824000000000000000000000:ℤ)
    else
      (if j.val < 71 then
      (-7215252002246825607168000000000000000000000000:ℤ)
    else
      (-204432140063660058869760000000000000000000000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-5712074501778736939008000000000000000000000000000:ℤ)
    else
      (-709288132828871944487043072000000000:ℤ))
    else
      (if j.val < 75 then
      (-53196609962165395836528230400000000000:ℤ)
    else
      (-2216525415090224826522009600000000000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-77578389528157868928270336000000000000000:ℤ)
    else
      (if j.val < 78 then
      (-2493591091976502929837260800000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 80 then
      (78092963882762558946556796007874560000000000000:ℤ)
    else
      (if j.val < 81 then
      (3904648194138127947327839800393728000000000000000:ℤ)
    else
      (146424307280179798024793992514764800000000000000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (4880810242672659934159799750492160000000000000000000:ℤ)
    else
      (if j.val < 84 then
      (152525320083520622942493742202880000000000000000000000:ℤ)
    else
      (4575759602505618688274812266086400000000000000000000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (133459655073080545074682024427520000000000000000000000000:ℤ)
    else
      (3813133002088015573562343555072000000000000000000000000000:ℤ))
    else
      (if j.val < 88 then
      (107244365683725438006440912486400000000000000000000000000000:ℤ)
    else
      (2979010157881262166845580902400000000000000000000000000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (81922779341734709588253474816000000000000000000000000000000000:ℤ)
    else
      (if j.val < 91 then
      (2234257618410946625134185676800000000000000000000000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 93 then
      (702836674944863030519011164070871040000000000000:ℤ)
    else
      (if j.val < 94 then
      (35141833747243151525950558203543552000000000000000:ℤ)
    else
      (1317818765521618182223145932632883200000000000000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (43927292184053939407438197754429440000000000000000000:ℤ)
    else
      (if j.val < 97 then
      (1372727880751685606482443679825920000000000000000000000:ℤ)
    else
      (41181836422550568194473310394777600000000000000000000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (1201136895657724905672138219847680000000000000000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 101 then
      (6325530074503767274671100476637839360000000000000:ℤ)
    else
      (316276503725188363733555023831891968000000000000000:ℤ))))))))
def rowRow36 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (49:ℤ)
    else
      (2401:ℤ)))
    else
      (if j.val < 4 then
      (117649:ℤ)
    else
      (if j.val < 5 then
      (5764801:ℤ)
    else
      (282475249:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (13841287201:ℤ)
    else
      (if j.val < 8 then
      (678223072849:ℤ)
    else
      (33232930569601:ℤ)))
    else
      (if j.val < 10 then
      (1628413597910449:ℤ)
    else
      (if j.val < 11 then
      (79792266297612001:ℤ)
    else
      (3909821048582988049:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (191581231380566414401:ℤ)
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (49:ℤ)))
    else
      (if j.val < 16 then
      (2401:ℤ)
    else
      (if j.val < 17 then
      (117649:ℤ)
    else
      (5764801:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (282475249:ℤ)
    else
      (if j.val < 20 then
      (13841287201:ℤ)
    else
      (678223072849:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (1:ℤ)
    else
      (49:ℤ))
    else
      (if j.val < 24 then
      (2401:ℤ)
    else
      (-13733933875200:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-672962759884800:ℤ)
    else
      (if j.val < 27 then
      (-32975175234355200:ℤ)
    else
      (-1615783586483404800:ℤ)))
    else
      (if j.val < 29 then
      (-79173395737686835200:ℤ)
    else
      (if j.val < 30 then
      (-3879496391146654924800:ℤ)
    else
      (-190095323166186091315200:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-9314670835143118474444800:ℤ)
    else
      (if j.val < 33 then
      (-456418870922012805247795200:ℤ)
    else
      (-22364524675178627457141964800:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-13733933875200:ℤ)
    else
      (-672962759884800:ℤ))
    else
      (if j.val < 37 then
      (-32975175234355200:ℤ)
    else
      (-1615783586483404800:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-79173395737686835200:ℤ)
    else
      (if j.val < 40 then
      (3849406932415634472960000:ℤ)
    else
      (188620939688366089175040000:ℤ)))
    else
      (if j.val < 42 then
      (9242426044729938369576960000:ℤ)
    else
      (if j.val < 43 then
      (452878876191766980109271040000:ℤ)
    else
      (22191064933396582025354280960000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (1087362181736432519242359767040000:ℤ)
    else
      (if j.val < 46 then
      (53280746905085193442875628584960000:ℤ)
    else
      (2610756598349174478700905800663040000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (127927073319109549456344384232488960000:ℤ)
    else
      (6268426592636367923360874827391959040000:ℤ))
    else
      (if j.val < 50 then
      (307152903039182028244682866542205992960000:ℤ)
    else
      (15050492248919919383989460460568093655040000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (737474120197076049815483562567836589096960000:ℤ)
    else
      (if j.val < 53 then
      (3849406932415634472960000:ℤ)
    else
      (188620939688366089175040000:ℤ)))
    else
      (if j.val < 55 then
      (9242426044729938369576960000:ℤ)
    else
      (if j.val < 56 then
      (452878876191766980109271040000:ℤ)
    else
      (22191064933396582025354280960000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (1087362181736432519242359767040000:ℤ)
    else
      (if j.val < 59 then
      (53280746905085193442875628584960000:ℤ)
    else
      (2610756598349174478700905800663040000:ℤ)))
    else
      (if j.val < 61 then
      (3849406932415634472960000:ℤ)
    else
      (if j.val < 62 then
      (188620939688366089175040000:ℤ)
    else
      (9242426044729938369576960000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-52867500268532799254286242414592000000:ℤ)
    else
      (if j.val < 65 then
      (-2590507513158107163460025878315008000000:ℤ)
    else
      (-126934868144747251009541268037435392000000:ℤ)))
    else
      (if j.val < 67 then
      (-6219808539092615299467522133834334208000000:ℤ)
    else
      (if j.val < 68 then
      (-304770618415538149673908584557882376192000000:ℤ)
    else
      (-14933760302361369334021520643336236433408000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-731754254815707097367054511523475585236992000000:ℤ)
    else
      (if j.val < 71 then
      (-35855958485969647770985671064650303676612608000000:ℤ)
    else
      (-1756941965812512740778297882167864880154017792000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-86090156324813124298136596226225379127546871808000000:ℤ)
    else
      (-52867500268532799254286242414592000000:ℤ))
    else
      (if j.val < 75 then
      (-2590507513158107163460025878315008000000:ℤ)
    else
      (-126934868144747251009541268037435392000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-6219808539092615299467522133834334208000000:ℤ)
    else
      (if j.val < 78 then
      (-304770618415538149673908584557882376192000000:ℤ)
    else
      (14817933731329545066953533132552736971161600000000:ℤ)))
    else
      (if j.val < 80 then
      (726078752835147708280723123495084111586918400000000:ℤ)
    else
      (if j.val < 81 then
      (35577858888922237705755433051259121467759001600000000:ℤ)
    else
      (1743315085557189647582016219511696951920191078400000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (85422439192302292731518794756073150644089362841600000000:ℤ)
    else
      (if j.val < 84 then
      (4185699520422812343844420943047584381560378779238400000000:ℤ)
    else
      (205099276500717804848376626209331634696458560182681600000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (10049864548535172437570454684257250100126469448951398400000000:ℤ)
    else
      (492443362878223449440952279528605254906197002998618521600000000:ℤ))
    else
      (if j.val < 88 then
      (24129724781032949022606661696901657490403653146932307558400000000:ℤ)
    else
      (1182356514270614502107726423148181217029779004199683070361600000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (57935469199260110603278594734260879634459171205784470447718400000000:ℤ)
    else
      (if j.val < 91 then
      (2838837990763745419560651141978783102088499389083439051938201600000000:ℤ)
    else
      (14817933731329545066953533132552736971161600000000:ℤ)))
    else
      (if j.val < 93 then
      (726078752835147708280723123495084111586918400000000:ℤ)
    else
      (if j.val < 94 then
      (35577858888922237705755433051259121467759001600000000:ℤ)
    else
      (1743315085557189647582016219511696951920191078400000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (85422439192302292731518794756073150644089362841600000000:ℤ)
    else
      (if j.val < 97 then
      (4185699520422812343844420943047584381560378779238400000000:ℤ)
    else
      (205099276500717804848376626209331634696458560182681600000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (10049864548535172437570454684257250100126469448951398400000000:ℤ)
    else
      (14817933731329545066953533132552736971161600000000:ℤ))
    else
      (if j.val < 101 then
      (726078752835147708280723123495084111586918400000000:ℤ)
    else
      (35577858888922237705755433051259121467759001600000000:ℤ))))))))
def rowRow37 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (7:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (343:ℤ)
    else
      (if j.val < 27 then
      (16807:ℤ)
    else
      (823543:ℤ)))
    else
      (if j.val < 29 then
      (40353607:ℤ)
    else
      (if j.val < 30 then
      (1977326743:ℤ)
    else
      (96889010407:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (4747561509943:ℤ)
    else
      (if j.val < 33 then
      (232630513987207:ℤ)
    else
      (11398895185373143:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (7:ℤ)
    else
      (343:ℤ))
    else
      (if j.val < 37 then
      (16807:ℤ)
    else
      (823543:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (40353607:ℤ)
    else
      (if j.val < 40 then
      (-3923981107200:ℤ)
    else
      (-192275074252800:ℤ)))
    else
      (if j.val < 42 then
      (-9421478638387200:ℤ)
    else
      (if j.val < 43 then
      (-461652453280972800:ℤ)
    else
      (-22620970210767667200:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (-1108427540327615692800:ℤ)
    else
      (if j.val < 46 then
      (-54312949476053168947200:ℤ)
    else
      (-2661334524326605278412800:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (-130405391692003658642227200:ℤ)
    else
      (-6389864192908179273469132800:ℤ))
    else
      (if j.val < 50 then
      (-313103345452500784399987507200:ℤ)
    else
      (-15342063927172538435599387852800:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (-751761132431454383344370004787200:ℤ)
    else
      (if j.val < 53 then
      (-3923981107200:ℤ)
    else
      (-192275074252800:ℤ)))
    else
      (if j.val < 55 then
      (-9421478638387200:ℤ)
    else
      (if j.val < 56 then
      (-461652453280972800:ℤ)
    else
      (-22620970210767667200:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (-1108427540327615692800:ℤ)
    else
      (if j.val < 59 then
      (-54312949476053168947200:ℤ)
    else
      (-2661334524326605278412800:ℤ)))
    else
      (if j.val < 61 then
      (-3923981107200:ℤ)
    else
      (if j.val < 62 then
      (-192275074252800:ℤ)
    else
      (-9421478638387200:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (80837545580728323932160000:ℤ)
    else
      (if j.val < 65 then
      (3961039733455687872675840000:ℤ)
    else
      (194090946939328705761116160000:ℤ)))
    else
      (if j.val < 67 then
      (9510456400027106582294691840000:ℤ)
    else
      (if j.val < 68 then
      (466012363601328222532439900160000:ℤ)
    else
      (22834605816465082904089555107840000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (1118895685006789062300388200284160000:ℤ)
    else
      (if j.val < 71 then
      (54825888565332664052719021813923840000:ℤ)
    else
      (2686468539701300538583232068882268160000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (131636958445363726390578371375231139840000:ℤ)
    else
      (80837545580728323932160000:ℤ))
    else
      (if j.val < 75 then
      (3961039733455687872675840000:ℤ)
    else
      (194090946939328705761116160000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (9510456400027106582294691840000:ℤ)
    else
      (if j.val < 78 then
      (466012363601328222532439900160000:ℤ)
    else
      (-30210000153447313859592138522624000000:ℤ)))
    else
      (if j.val < 80 then
      (-1480290007518918379120014787608576000000:ℤ)
    else
      (if j.val < 81 then
      (-72534210368427000576880724592820224000000:ℤ)
    else
      (-3554176308052923028267155505048190976000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (-174154639094593228385090619747361357824000000:ℤ)
    else
      (if j.val < 84 then
      (-8533577315635068190869440367620706533376000000:ℤ)
    else
      (-418145288466118341352602578013414620135424000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (-20489119134839798726277526322657316386635776000000:ℤ)
    else
      (-1003966837607150137587598789810208502945153024000000:ℤ))
    else
      (if j.val < 88 then
      (-49194375042750356741792340700700216644312498176000000:ℤ)
    else
      (-2410524377094767480347824694334310615571312410624000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (-118115694477643606537043410022381220162994308120576000000:ℤ)
    else
      (if j.val < 91 then
      (-5787669029404536720315127091096679787986721097908224000000:ℤ)
    else
      (-30210000153447313859592138522624000000:ℤ)))
    else
      (if j.val < 93 then
      (-1480290007518918379120014787608576000000:ℤ)
    else
      (if j.val < 94 then
      (-72534210368427000576880724592820224000000:ℤ)
    else
      (-3554176308052923028267155505048190976000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (-174154639094593228385090619747361357824000000:ℤ)
    else
      (if j.val < 97 then
      (-8533577315635068190869440367620706533376000000:ℤ)
    else
      (-418145288466118341352602578013414620135424000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (-20489119134839798726277526322657316386635776000000:ℤ)
    else
      (-30210000153447313859592138522624000000:ℤ))
    else
      (if j.val < 101 then
      (-1480290007518918379120014787608576000000:ℤ)
    else
      (-72534210368427000576880724592820224000000:ℤ))))))))
def rowRow38 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (49:ℤ)
    else
      (2401:ℤ)))
    else
      (if j.val < 4 then
      (117649:ℤ)
    else
      (if j.val < 5 then
      (5764801:ℤ)
    else
      (282475249:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (13841287201:ℤ)
    else
      (if j.val < 8 then
      (678223072849:ℤ)
    else
      (33232930569601:ℤ)))
    else
      (if j.val < 10 then
      (1628413597910449:ℤ)
    else
      (if j.val < 11 then
      (79792266297612001:ℤ)
    else
      (3909821048582988049:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (191581231380566414401:ℤ)
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (49:ℤ)))
    else
      (if j.val < 16 then
      (2401:ℤ)
    else
      (if j.val < 17 then
      (117649:ℤ)
    else
      (5764801:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (282475249:ℤ)
    else
      (if j.val < 20 then
      (13841287201:ℤ)
    else
      (678223072849:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (1:ℤ)
    else
      (49:ℤ))
    else
      (if j.val < 24 then
      (2401:ℤ)
    else
      (-27467867750400:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-1345925519769600:ℤ)
    else
      (if j.val < 27 then
      (-65950350468710400:ℤ)
    else
      (-3231567172966809600:ℤ)))
    else
      (if j.val < 29 then
      (-158346791475373670400:ℤ)
    else
      (if j.val < 30 then
      (-7758992782293309849600:ℤ)
    else
      (-380190646332372182630400:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-18629341670286236948889600:ℤ)
    else
      (if j.val < 33 then
      (-912837741844025610495590400:ℤ)
    else
      (-44729049350357254914283929600:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-27467867750400:ℤ)
    else
      (-1345925519769600:ℤ))
    else
      (if j.val < 37 then
      (-65950350468710400:ℤ)
    else
      (-3231567172966809600:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-158346791475373670400:ℤ)
    else
      (if j.val < 40 then
      (15397627729662537891840000:ℤ)
    else
      (754483758753464356700160000:ℤ)))
    else
      (if j.val < 42 then
      (36969704178919753478307840000:ℤ)
    else
      (if j.val < 43 then
      (1811515504767067920437084160000:ℤ)
    else
      (88764259733586328101417123840000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (4349448726945730076969439068160000:ℤ)
    else
      (if j.val < 46 then
      (213122987620340773771502514339840000:ℤ)
    else
      (10443026393396697914803623202652160000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (511708293276438197825377536929955840000:ℤ)
    else
      (25073706370545471693443499309567836160000:ℤ))
    else
      (if j.val < 50 then
      (1228611612156728112978731466168823971840000:ℤ)
    else
      (60201968995679677535957841842272374620160000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (2949896480788304199261934250271346356387840000:ℤ)
    else
      (if j.val < 53 then
      (15397627729662537891840000:ℤ)
    else
      (754483758753464356700160000:ℤ)))
    else
      (if j.val < 55 then
      (36969704178919753478307840000:ℤ)
    else
      (if j.val < 56 then
      (1811515504767067920437084160000:ℤ)
    else
      (88764259733586328101417123840000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (4349448726945730076969439068160000:ℤ)
    else
      (if j.val < 59 then
      (213122987620340773771502514339840000:ℤ)
    else
      (10443026393396697914803623202652160000:ℤ)))
    else
      (if j.val < 61 then
      (15397627729662537891840000:ℤ)
    else
      (if j.val < 62 then
      (754483758753464356700160000:ℤ)
    else
      (36969704178919753478307840000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-422940002148262394034289939316736000000:ℤ)
    else
      (if j.val < 65 then
      (-20724060105264857307680207026520064000000:ℤ)
    else
      (-1015478945157978008076330144299483136000000:ℤ)))
    else
      (if j.val < 67 then
      (-49758468312740922395740177070674673664000000:ℤ)
    else
      (if j.val < 68 then
      (-2438164947324305197391268676463059009536000000:ℤ)
    else
      (-119470082418890954672172165146689891467264000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-5854034038525656778936436092187804681895936000000:ℤ)
    else
      (if j.val < 71 then
      (-286847667887757182167885368517202429412900864000000:ℤ)
    else
      (-14055535726500101926226383057342919041232142336000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-688721250598504994385092769809803033020374974464000000:ℤ)
    else
      (-422940002148262394034289939316736000000:ℤ))
    else
      (if j.val < 75 then
      (-20724060105264857307680207026520064000000:ℤ)
    else
      (-1015478945157978008076330144299483136000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-49758468312740922395740177070674673664000000:ℤ)
    else
      (if j.val < 78 then
      (-2438164947324305197391268676463059009536000000:ℤ)
    else
      (237086939701272721071256530120843791538585600000000:ℤ)))
    else
      (if j.val < 80 then
      (11617260045362363332491569975921345785390694400000000:ℤ)
    else
      (if j.val < 81 then
      (569245742222755803292086928820145943484144025600000000:ℤ)
    else
      (27893041368915034361312259512187151230723057254400000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (1366759027076836683704300716097170410305429805465600000000:ℤ)
    else
      (if j.val < 84 then
      (66971192326764997501510735088761350104966060467814400000000:ℤ)
    else
      (3281588424011484877574026019349306155143336962922905600000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (160797832776562759001127274948116001602023511183222374400000000:ℤ)
    else
      (7879093806051575191055236472457684078499152047977896345600000000:ℤ))
    else
      (if j.val < 88 then
      (386075596496527184361706587150426519846458450350916920934400000000:ℤ)
    else
      (18917704228329832033723622770370899472476464067194929125785600000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (926967507188161769652457515748174074151346739292551527163494400000000:ℤ)
    else
      (if j.val < 91 then
      (45421407852219926712970418271660529633415990225335024831011225600000000:ℤ)
    else
      (237086939701272721071256530120843791538585600000000:ℤ)))
    else
      (if j.val < 93 then
      (11617260045362363332491569975921345785390694400000000:ℤ)
    else
      (if j.val < 94 then
      (569245742222755803292086928820145943484144025600000000:ℤ)
    else
      (27893041368915034361312259512187151230723057254400000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (1366759027076836683704300716097170410305429805465600000000:ℤ)
    else
      (if j.val < 97 then
      (66971192326764997501510735088761350104966060467814400000000:ℤ)
    else
      (3281588424011484877574026019349306155143336962922905600000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (160797832776562759001127274948116001602023511183222374400000000:ℤ)
    else
      (237086939701272721071256530120843791538585600000000:ℤ))
    else
      (if j.val < 101 then
      (11617260045362363332491569975921345785390694400000000:ℤ)
    else
      (569245742222755803292086928820145943484144025600000000:ℤ))))))))
def rowRow39 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (49:ℤ)
    else
      (2401:ℤ)))
    else
      (if j.val < 4 then
      (117649:ℤ)
    else
      (if j.val < 5 then
      (5764801:ℤ)
    else
      (282475249:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (13841287201:ℤ)
    else
      (if j.val < 8 then
      (678223072849:ℤ)
    else
      (33232930569601:ℤ)))
    else
      (if j.val < 10 then
      (1628413597910449:ℤ)
    else
      (if j.val < 11 then
      (79792266297612001:ℤ)
    else
      (3909821048582988049:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (191581231380566414401:ℤ)
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (49:ℤ)))
    else
      (if j.val < 16 then
      (2401:ℤ)
    else
      (if j.val < 17 then
      (117649:ℤ)
    else
      (5764801:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (282475249:ℤ)
    else
      (if j.val < 20 then
      (13841287201:ℤ)
    else
      (678223072849:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (1:ℤ)
    else
      (49:ℤ))
    else
      (if j.val < 24 then
      (2401:ℤ)
    else
      (-6866966937600:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-336481379942400:ℤ)
    else
      (if j.val < 27 then
      (-16487587617177600:ℤ)
    else
      (-807891793241702400:ℤ)))
    else
      (if j.val < 29 then
      (-39586697868843417600:ℤ)
    else
      (if j.val < 30 then
      (-1939748195573327462400:ℤ)
    else
      (-95047661583093045657600:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-4657335417571559237222400:ℤ)
    else
      (if j.val < 33 then
      (-228209435461006402623897600:ℤ)
    else
      (-11182262337589313728570982400:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-6866966937600:ℤ)
    else
      (-336481379942400:ℤ))
    else
      (if j.val < 37 then
      (-16487587617177600:ℤ)
    else
      (-807891793241702400:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-39586697868843417600:ℤ)
    else
      (if j.val < 40 then
      (962351733103908618240000:ℤ)
    else
      (47155234922091522293760000:ℤ)))
    else
      (if j.val < 42 then
      (2310606511182484592394240000:ℤ)
    else
      (if j.val < 43 then
      (113219719047941745027317760000:ℤ)
    else
      (5547766233349145506338570240000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (271840545434108129810589941760000:ℤ)
    else
      (if j.val < 46 then
      (13320186726271298360718907146240000:ℤ)
    else
      (652689149587293619675226450165760000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (31981768329777387364086096058122240000:ℤ)
    else
      (1567106648159091980840218706847989760000:ℤ))
    else
      (if j.val < 50 then
      (76788225759795507061170716635551498240000:ℤ)
    else
      (3762623062229979845997365115142023413760000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (184368530049269012453870890641959147274240000:ℤ)
    else
      (if j.val < 53 then
      (962351733103908618240000:ℤ)
    else
      (47155234922091522293760000:ℤ)))
    else
      (if j.val < 55 then
      (2310606511182484592394240000:ℤ)
    else
      (if j.val < 56 then
      (113219719047941745027317760000:ℤ)
    else
      (5547766233349145506338570240000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (271840545434108129810589941760000:ℤ)
    else
      (if j.val < 59 then
      (13320186726271298360718907146240000:ℤ)
    else
      (652689149587293619675226450165760000:ℤ)))
    else
      (if j.val < 61 then
      (962351733103908618240000:ℤ)
    else
      (if j.val < 62 then
      (47155234922091522293760000:ℤ)
    else
      (2310606511182484592394240000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-6608437533566599906785780301824000000:ℤ)
    else
      (if j.val < 65 then
      (-323813439144763395432503234789376000000:ℤ)
    else
      (-15866858518093406376192658504679424000000:ℤ)))
    else
      (if j.val < 67 then
      (-777476067386576912433440266729291776000000:ℤ)
    else
      (if j.val < 68 then
      (-38096327301942268709238573069735297024000000:ℤ)
    else
      (-1866720037795171166752690080417029554176000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-91469281851963387170881813940434448154624000000:ℤ)
    else
      (if j.val < 71 then
      (-4481994810746205971373208883081287959576576000000:ℤ)
    else
      (-219617745726564092597287235270983110019252224000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-10761269540601640537267074528278172390943358976000000:ℤ)
    else
      (-6608437533566599906785780301824000000:ℤ))
    else
      (if j.val < 75 then
      (-323813439144763395432503234789376000000:ℤ)
    else
      (-15866858518093406376192658504679424000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-777476067386576912433440266729291776000000:ℤ)
    else
      (if j.val < 78 then
      (-38096327301942268709238573069735297024000000:ℤ)
    else
      (926120858208096566684595820784546060697600000000:ℤ)))
    else
      (if j.val < 80 then
      (45379922052196731767545195218442756974182400000000:ℤ)
    else
      (if j.val < 81 then
      (2223616180557639856609714565703695091734937600000000:ℤ)
    else
      (108957192847324352973876013719481059495011942400000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (5338902449518893295719924672254571915255585177600000000:ℤ)
    else
      (if j.val < 84 then
      (261606220026425771490276308940474023847523673702400000000:ℤ)
    else
      (12818704781294862803023539138083227168528660011417600000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (628116534283448277348153417766078131257904340559462400000000:ℤ)
    else
      (30777710179888965590059517470537828431637312687413657600000000:ℤ))
    else
      (if j.val < 88 then
      (1508107798814559313912916356056353593150228321683269222400000000:ℤ)
    else
      (73897282141913406381732901446761326064361187762480191897600000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (3620966824953756912704912170891304977153698200361529402982400000000:ℤ)
    else
      (if j.val < 91 then
      (177427374422734088722540696373673943880531211817714940746137600000000:ℤ)
    else
      (926120858208096566684595820784546060697600000000:ℤ)))
    else
      (if j.val < 93 then
      (45379922052196731767545195218442756974182400000000:ℤ)
    else
      (if j.val < 94 then
      (2223616180557639856609714565703695091734937600000000:ℤ)
    else
      (108957192847324352973876013719481059495011942400000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (5338902449518893295719924672254571915255585177600000000:ℤ)
    else
      (if j.val < 97 then
      (261606220026425771490276308940474023847523673702400000000:ℤ)
    else
      (12818704781294862803023539138083227168528660011417600000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (628116534283448277348153417766078131257904340559462400000000:ℤ)
    else
      (926120858208096566684595820784546060697600000000:ℤ))
    else
      (if j.val < 101 then
      (45379922052196731767545195218442756974182400000000:ℤ)
    else
      (2223616180557639856609714565703695091734937600000000:ℤ))))))))
def rowRow40 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (2:ℤ)
    else
      (98:ℤ)))
    else
      (if j.val < 16 then
      (4802:ℤ)
    else
      (if j.val < 17 then
      (235298:ℤ)
    else
      (11529602:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (564950498:ℤ)
    else
      (if j.val < 20 then
      (27682574402:ℤ)
    else
      (1356446145698:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (4:ℤ)
    else
      (196:ℤ))
    else
      (if j.val < 24 then
      (9604:ℤ)
    else
      (-13733933875200:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-672962759884800:ℤ)
    else
      (if j.val < 27 then
      (-32975175234355200:ℤ)
    else
      (-1615783586483404800:ℤ)))
    else
      (if j.val < 29 then
      (-79173395737686835200:ℤ)
    else
      (if j.val < 30 then
      (-3879496391146654924800:ℤ)
    else
      (-190095323166186091315200:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-9314670835143118474444800:ℤ)
    else
      (if j.val < 33 then
      (-456418870922012805247795200:ℤ)
    else
      (-22364524675178627457141964800:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-41201801625600:ℤ)
    else
      (-2018888279654400:ℤ))
    else
      (if j.val < 37 then
      (-98925525703065600:ℤ)
    else
      (-4847350759450214400:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-237520187213060505600:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (if j.val < 43 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (if j.val < 53 then
      (7698813864831268945920000:ℤ)
    else
      (377241879376732178350080000:ℤ)))
    else
      (if j.val < 55 then
      (18484852089459876739153920000:ℤ)
    else
      (if j.val < 56 then
      (905757752383533960218542080000:ℤ)
    else
      (44382129866793164050708561920000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (2174724363472865038484719534080000:ℤ)
    else
      (if j.val < 59 then
      (106561493810170386885751257169920000:ℤ)
    else
      (5221513196698348957401811601326080000:ℤ)))
    else
      (if j.val < 61 then
      (15397627729662537891840000:ℤ)
    else
      (if j.val < 62 then
      (754483758753464356700160000:ℤ)
    else
      (36969704178919753478307840000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-52867500268532799254286242414592000000:ℤ)
    else
      (if j.val < 65 then
      (-2590507513158107163460025878315008000000:ℤ)
    else
      (-126934868144747251009541268037435392000000:ℤ)))
    else
      (if j.val < 67 then
      (-6219808539092615299467522133834334208000000:ℤ)
    else
      (if j.val < 68 then
      (-304770618415538149673908584557882376192000000:ℤ)
    else
      (-14933760302361369334021520643336236433408000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-731754254815707097367054511523475585236992000000:ℤ)
    else
      (if j.val < 71 then
      (-35855958485969647770985671064650303676612608000000:ℤ)
    else
      (-1756941965812512740778297882167864880154017792000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-86090156324813124298136596226225379127546871808000000:ℤ)
    else
      (-158602500805598397762858727243776000000:ℤ))
    else
      (if j.val < 75 then
      (-7771522539474321490380077634945024000000:ℤ)
    else
      (-380804604434241753028623804112306176000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-18659425617277845898402566401503002624000000:ℤ)
    else
      (if j.val < 78 then
      (-914311855246614449021725753673647128576000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (if j.val < 81 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (0:ℤ)
    else
      (if j.val < 84 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (0:ℤ)
    else
      (if j.val < 91 then
      (0:ℤ)
    else
      (29635867462659090133907066265105473942323200000000:ℤ)))
    else
      (if j.val < 93 then
      (1452157505670295416561446246990168223173836800000000:ℤ)
    else
      (if j.val < 94 then
      (71155717777844475411510866102518242935518003200000000:ℤ)
    else
      (3486630171114379295164032439023393903840382156800000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (170844878384604585463037589512146301288178725683200000000:ℤ)
    else
      (if j.val < 97 then
      (8371399040845624687688841886095168763120757558476800000000:ℤ)
    else
      (410198553001435609696753252418663269392917120365363200000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (20099729097070344875140909368514500200252938897902796800000000:ℤ)
    else
      (59271734925318180267814132530210947884646400000000:ℤ))
    else
      (if j.val < 101 then
      (2904315011340590833122892493980336446347673600000000:ℤ)
    else
      (142311435555688950823021732205036485871036006400000000:ℤ))))))))
def rowRow41 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (49:ℤ)
    else
      (2401:ℤ)))
    else
      (if j.val < 4 then
      (117649:ℤ)
    else
      (if j.val < 5 then
      (5764801:ℤ)
    else
      (282475249:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (13841287201:ℤ)
    else
      (if j.val < 8 then
      (678223072849:ℤ)
    else
      (33232930569601:ℤ)))
    else
      (if j.val < 10 then
      (1628413597910449:ℤ)
    else
      (if j.val < 11 then
      (79792266297612001:ℤ)
    else
      (3909821048582988049:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (191581231380566414401:ℤ)
    else
      (if j.val < 14 then
      (9:ℤ)
    else
      (441:ℤ)))
    else
      (if j.val < 16 then
      (21609:ℤ)
    else
      (if j.val < 17 then
      (1058841:ℤ)
    else
      (51883209:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (2542277241:ℤ)
    else
      (if j.val < 20 then
      (124571584809:ℤ)
    else
      (6104007655641:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (81:ℤ)
    else
      (3969:ℤ))
    else
      (if j.val < 24 then
      (194481:ℤ)
    else
      (13733933875200:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (672962759884800:ℤ)
    else
      (if j.val < 27 then
      (32975175234355200:ℤ)
    else
      (1615783586483404800:ℤ)))
    else
      (if j.val < 29 then
      (79173395737686835200:ℤ)
    else
      (if j.val < 30 then
      (3879496391146654924800:ℤ)
    else
      (190095323166186091315200:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (9314670835143118474444800:ℤ)
    else
      (if j.val < 33 then
      (456418870922012805247795200:ℤ)
    else
      (22364524675178627457141964800:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (123605404876800:ℤ)
    else
      (6056664838963200:ℤ))
    else
      (if j.val < 37 then
      (296776577109196800:ℤ)
    else
      (14542052278350643200:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (712560561639181516800:ℤ)
    else
      (if j.val < 40 then
      (427711881379514941440000:ℤ)
    else
      (20957882187596232130560000:ℤ)))
    else
      (if j.val < 42 then
      (1026936227192215374397440000:ℤ)
    else
      (if j.val < 43 then
      (50319875132418553345474560000:ℤ)
    else
      (2465673881488509113928253440000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (120818020192936946582484418560000:ℤ)
    else
      (if j.val < 46 then
      (5920082989453910382541736509440000:ℤ)
    else
      (290084066483241608744545088962560000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (14214119257678838828482709359165440000:ℤ)
    else
      (696491843626263102595652758599106560000:ℤ))
    else
      (if j.val < 50 then
      (34128100337686892027186985171356221440000:ℤ)
    else
      (1672276916546657709332162273396454850560000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (81941568910786227757275951396426287677440000:ℤ)
    else
      (if j.val < 53 then
      (3849406932415634472960000:ℤ)
    else
      (188620939688366089175040000:ℤ)))
    else
      (if j.val < 55 then
      (9242426044729938369576960000:ℤ)
    else
      (if j.val < 56 then
      (452878876191766980109271040000:ℤ)
    else
      (22191064933396582025354280960000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (1087362181736432519242359767040000:ℤ)
    else
      (if j.val < 59 then
      (53280746905085193442875628584960000:ℤ)
    else
      (2610756598349174478700905800663040000:ℤ)))
    else
      (if j.val < 61 then
      (34644662391740710256640000:ℤ)
    else
      (if j.val < 62 then
      (1697588457195294802575360000:ℤ)
    else
      (83181834402569445326192640000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (5874166696503644361587360268288000000:ℤ)
    else
      (if j.val < 65 then
      (287834168128678573717780653146112000000:ℤ)
    else
      (14103874238305250112171252004159488000000:ℤ)))
    else
      (if j.val < 67 then
      (691089837676957255496391348203814912000000:ℤ)
    else
      (if j.val < 68 then
      (33863402046170905519323176061986930688000000:ℤ)
    else
      (1659306700262374370446835627037359603712000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (81306028312856344151894945724830620581888000000:ℤ)
    else
      (if j.val < 71 then
      (3983995387329960863442852340516700408512512000000:ℤ)
    else
      (195215773979168082308699764685318320017113088000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (9565572924979236033126288469580597680838541312000000:ℤ)
    else
      (52867500268532799254286242414592000000:ℤ))
    else
      (if j.val < 75 then
      (2590507513158107163460025878315008000000:ℤ)
    else
      (126934868144747251009541268037435392000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (6219808539092615299467522133834334208000000:ℤ)
    else
      (if j.val < 78 then
      (304770618415538149673908584557882376192000000:ℤ)
    else
      (182937453473204260085846088056206629273600000000:ℤ)))
    else
      (if j.val < 80 then
      (8963935220187008744206458314754124834406400000000:ℤ)
    else
      (if j.val < 81 then
      (439232825789163428466116457422952116885913600000000:ℤ)
    else
      (21522408463669007994839706413724653727409766400000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (1054598014719781391747145614272508032643078553600000000:ℤ)
    else
      (if j.val < 84 then
      (51675302721269288195610135099352893599510849126400000000:ℤ)
    else
      (2532089833342195121584896619868291786376031607193600000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (124072401833767560957659934373546297532425548752486400000000:ℤ)
    else
      (6079547689854610486925336784303768579088851888871833600000000:ℤ))
    else
      (if j.val < 88 then
      (297897836802875913859341502430884660375353742554719846400000000:ℤ)
    else
      (14596994003340919779107733619113348358392333385181272473600000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (715252706163705069176278947336554069561224335873882351206400000000:ℤ)
    else
      (if j.val < 91 then
      (35047382602021548389637668419491149408499992457820235209113600000000:ℤ)
    else
      (1646437081258838340772614792505859663462400000000:ℤ)))
    else
      (if j.val < 93 then
      (80675416981683078697858124832787123509657600000000:ℤ)
    else
      (if j.val < 94 then
      (3953095432102470856195048116806569051973222400000000:ℤ)
    else
      (193701676173021071953557357723521883546687897600000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (9491382132478032525724310528452572293787706982400000000:ℤ)
    else
      (if j.val < 97 then
      (465077724491423593760491215894176042395597642137600000000:ℤ)
    else
      (22788808500079756094264069578814626077384284464742400000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (1116651616503908048618939409361916677791829938772377600000000:ℤ)
    else
      (14817933731329545066953533132552736971161600000000:ℤ))
    else
      (if j.val < 101 then
      (726078752835147708280723123495084111586918400000000:ℤ)
    else
      (35577858888922237705755433051259121467759001600000000:ℤ))))))))
def rowRow42 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (21:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (1029:ℤ)
    else
      (if j.val < 27 then
      (50421:ℤ)
    else
      (2470629:ℤ)))
    else
      (if j.val < 29 then
      (121060821:ℤ)
    else
      (if j.val < 30 then
      (5931980229:ℤ)
    else
      (290667031221:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (14242684529829:ℤ)
    else
      (if j.val < 33 then
      (697891541961621:ℤ)
    else
      (34196685556119429:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (189:ℤ)
    else
      (9261:ℤ))
    else
      (if j.val < 37 then
      (453789:ℤ)
    else
      (22235661:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (1089547389:ℤ)
    else
      (if j.val < 40 then
      (1307993702400:ℤ)
    else
      (64091691417600:ℤ)))
    else
      (if j.val < 42 then
      (3140492879462400:ℤ)
    else
      (if j.val < 43 then
      (153884151093657600:ℤ)
    else
      (7540323403589222400:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (369475846775871897600:ℤ)
    else
      (if j.val < 46 then
      (18104316492017722982400:ℤ)
    else
      (887111508108868426137600:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (43468463897334552880742400:ℤ)
    else
      (2129954730969393091156377600:ℤ))
    else
      (if j.val < 50 then
      (104367781817500261466662502400:ℤ)
    else
      (5114021309057512811866462617600:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (250587044143818127781456668262400:ℤ)
    else
      (if j.val < 53 then
      (11771943321600:ℤ)
    else
      (576825222758400:ℤ)))
    else
      (if j.val < 55 then
      (28264435915161600:ℤ)
    else
      (if j.val < 56 then
      (1384957359842918400:ℤ)
    else
      (67862910632303001600:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (3325282620982847078400:ℤ)
    else
      (if j.val < 59 then
      (162938848428159506841600:ℤ)
    else
      (7984003572979815835238400:ℤ)))
    else
      (if j.val < 61 then
      (105947489894400:ℤ)
    else
      (if j.val < 62 then
      (5191427004825600:ℤ)
    else
      (254379923236454400:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (26945848526909441310720000:ℤ)
    else
      (if j.val < 65 then
      (1320346577818562624225280000:ℤ)
    else
      (64696982313109568587038720000:ℤ)))
    else
      (if j.val < 67 then
      (3170152133342368860764897280000:ℤ)
    else
      (if j.val < 68 then
      (155337454533776074177479966720000:ℤ)
    else
      (7611535272155027634696518369280000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (372965228335596354100129400094720000:ℤ)
    else
      (if j.val < 71 then
      (18275296188444221350906340604641280000:ℤ)
    else
      (895489513233766846194410689627422720000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (43878986148454575463526123791743713280000:ℤ)
    else
      (242512636742184971796480000:ℤ))
    else
      (if j.val < 75 then
      (11883119200367063618027520000:ℤ)
    else
      (582272840817986117283348480000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (28531369200081319746884075520000:ℤ)
    else
      (if j.val < 78 then
      (1398037090803984667597319700480000:ℤ)
    else
      (1118888894572122735540449574912000000:ℤ)))
    else
      (if j.val < 80 then
      (54825555834034014041482029170688000000:ℤ)
    else
      (if j.val < 81 then
      (2686452235867666688032619429363712000000:ℤ)
    else
      (131636159557515667713598352038821888000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (6450171818318267717966319249902272512000000:ℤ)
    else
      (if j.val < 84 then
      (316058419097595118180349643245211353088000000:ℤ)
    else
      (15486862535782160790837132519015356301312000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (758856264253325878751019493431752458764288000000:ℤ)
    else
      (37183956948412968058799955178155870479450112000000:ℤ))
    else
      (if j.val < 88 then
      (1822013890472235434881197803729637653493055488000000:ℤ)
    else
      (89278680633139536309178692382752245021159718912000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (4374655351023837279149755926754860006036826226688000000:ℤ)
    else
      (if j.val < 91 then
      (214358112200168026678338040410988140295804485107712000000:ℤ)
    else
      (10070000051149104619864046174208000000:ℤ)))
    else
      (if j.val < 93 then
      (493430002506306126373338262536192000000:ℤ)
    else
      (if j.val < 94 then
      (24178070122809000192293574864273408000000:ℤ)
    else
      (1184725436017641009422385168349396992000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (58051546364864409461696873249120452608000000:ℤ)
    else
      (if j.val < 97 then
      (2844525771878356063623146789206902177792000000:ℤ)
    else
      (139381762822039447117534192671138206711808000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (6829706378279932908759175440885772128878592000000:ℤ)
    else
      (90630000460341941578776415567872000000:ℤ))
    else
      (if j.val < 101 then
      (4440870022556755137360044362825728000000:ℤ)
    else
      (217602631105281001730642173778460672000000:ℤ))))))))
def rowRow43 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (49:ℤ)
    else
      (2401:ℤ)))
    else
      (if j.val < 4 then
      (117649:ℤ)
    else
      (if j.val < 5 then
      (5764801:ℤ)
    else
      (282475249:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (13841287201:ℤ)
    else
      (if j.val < 8 then
      (678223072849:ℤ)
    else
      (33232930569601:ℤ)))
    else
      (if j.val < 10 then
      (1628413597910449:ℤ)
    else
      (if j.val < 11 then
      (79792266297612001:ℤ)
    else
      (3909821048582988049:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (191581231380566414401:ℤ)
    else
      (if j.val < 14 then
      (9:ℤ)
    else
      (441:ℤ)))
    else
      (if j.val < 16 then
      (21609:ℤ)
    else
      (if j.val < 17 then
      (1058841:ℤ)
    else
      (51883209:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (2542277241:ℤ)
    else
      (if j.val < 20 then
      (124571584809:ℤ)
    else
      (6104007655641:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (81:ℤ)
    else
      (3969:ℤ))
    else
      (if j.val < 24 then
      (194481:ℤ)
    else
      (27467867750400:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (1345925519769600:ℤ)
    else
      (if j.val < 27 then
      (65950350468710400:ℤ)
    else
      (3231567172966809600:ℤ)))
    else
      (if j.val < 29 then
      (158346791475373670400:ℤ)
    else
      (if j.val < 30 then
      (7758992782293309849600:ℤ)
    else
      (380190646332372182630400:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (18629341670286236948889600:ℤ)
    else
      (if j.val < 33 then
      (912837741844025610495590400:ℤ)
    else
      (44729049350357254914283929600:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (247210809753600:ℤ)
    else
      (12113329677926400:ℤ))
    else
      (if j.val < 37 then
      (593553154218393600:ℤ)
    else
      (29084104556701286400:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (1425121123278363033600:ℤ)
    else
      (if j.val < 40 then
      (1710847525518059765760000:ℤ)
    else
      (83831528750384928522240000:ℤ)))
    else
      (if j.val < 42 then
      (4107744908768861497589760000:ℤ)
    else
      (if j.val < 43 then
      (201279500529674213381898240000:ℤ)
    else
      (9862695525954036455713013760000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (483272080771747786329937674240000:ℤ)
    else
      (if j.val < 46 then
      (23680331957815641530166946037760000:ℤ)
    else
      (1160336265932966434978180355850240000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (56856477030715355313930837436661760000:ℤ)
    else
      (2785967374505052410382611034396426240000:ℤ))
    else
      (if j.val < 50 then
      (136512401350747568108747940685424885760000:ℤ)
    else
      (6689107666186630837328649093585819402240000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (327766275643144911029103805585705150709760000:ℤ)
    else
      (if j.val < 53 then
      (15397627729662537891840000:ℤ)
    else
      (754483758753464356700160000:ℤ)))
    else
      (if j.val < 55 then
      (36969704178919753478307840000:ℤ)
    else
      (if j.val < 56 then
      (1811515504767067920437084160000:ℤ)
    else
      (88764259733586328101417123840000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (4349448726945730076969439068160000:ℤ)
    else
      (if j.val < 59 then
      (213122987620340773771502514339840000:ℤ)
    else
      (10443026393396697914803623202652160000:ℤ)))
    else
      (if j.val < 61 then
      (138578649566962841026560000:ℤ)
    else
      (if j.val < 62 then
      (6790353828781179210301440000:ℤ)
    else
      (332727337610277781304770560000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (46993333572029154892698882146304000000:ℤ)
    else
      (if j.val < 65 then
      (2302673345029428589742245225168896000000:ℤ)
    else
      (112830993906442000897370016033275904000000:ℤ)))
    else
      (if j.val < 67 then
      (5528718701415658043971130785630519296000000:ℤ)
    else
      (if j.val < 68 then
      (270907216369367244154585408495895445504000000:ℤ)
    else
      (13274453602098994963574685016298876829696000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (650448226502850753215159565798644964655104000000:ℤ)
    else
      (if j.val < 71 then
      (31871963098639686907542818724133603268100096000000:ℤ)
    else
      (1561726191833344658469598117482546560136904704000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (76524583399833888265010307756644781446708330496000000:ℤ)
    else
      (422940002148262394034289939316736000000:ℤ))
    else
      (if j.val < 75 then
      (20724060105264857307680207026520064000000:ℤ)
    else
      (1015478945157978008076330144299483136000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (49758468312740922395740177070674673664000000:ℤ)
    else
      (if j.val < 78 then
      (2438164947324305197391268676463059009536000000:ℤ)
    else
      (2926999255571268161373537408899306068377600000000:ℤ)))
    else
      (if j.val < 80 then
      (143422963522992139907303333036065997350502400000000:ℤ)
    else
      (if j.val < 81 then
      (7027725212626614855457863318767233870174617600000000:ℤ)
    else
      (344358535418704127917435302619594459638556262400000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (16873568235516502267954329828360128522289256857600000000:ℤ)
    else
      (if j.val < 84 then
      (826804843540308611129762161589646297592173586022400000000:ℤ)
    else
      (40513437333475121945358345917892668582016505715097600000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (1985158429340280975322558949976740760518808780039782400000000:ℤ)
    else
      (97272763037673767790805388548860297265421630221949337600000000:ℤ))
    else
      (if j.val < 88 then
      (4766365388846014621749464038894154566005659880875517542400000000:ℤ)
    else
      (233551904053454716465723737905813573734277334162900359577600000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (11444043298619281106820463157384865112979589373982117619302400000000:ℤ)
    else
      (if j.val < 91 then
      (560758121632344774234202694711858390535999879325123763345817600000000:ℤ)
    else
      (26342993300141413452361836680093754615398400000000:ℤ)))
    else
      (if j.val < 93 then
      (1290806671706929259165729997324593976154521600000000:ℤ)
    else
      (if j.val < 94 then
      (63249526913639533699120769868905104831571558400000000:ℤ)
    else
      (3099226818768337151256917723576350136747006361600000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (151862114119648520411588968455241156700603311718400000000:ℤ)
    else
      (if j.val < 97 then
      (7441243591862777500167859454306816678329562274201600000000:ℤ)
    else
      (364620936001276097508225113261034017238148551435878400000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (17866425864062528777903030549790666844669279020358041600000000:ℤ)
    else
      (237086939701272721071256530120843791538585600000000:ℤ))
    else
      (if j.val < 101 then
      (11617260045362363332491569975921345785390694400000000:ℤ)
    else
      (569245742222755803292086928820145943484144025600000000:ℤ))))))))
def rowRow44 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (49:ℤ)
    else
      (2401:ℤ)))
    else
      (if j.val < 4 then
      (117649:ℤ)
    else
      (if j.val < 5 then
      (5764801:ℤ)
    else
      (282475249:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (13841287201:ℤ)
    else
      (if j.val < 8 then
      (678223072849:ℤ)
    else
      (33232930569601:ℤ)))
    else
      (if j.val < 10 then
      (1628413597910449:ℤ)
    else
      (if j.val < 11 then
      (79792266297612001:ℤ)
    else
      (3909821048582988049:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (191581231380566414401:ℤ)
    else
      (if j.val < 14 then
      (9:ℤ)
    else
      (441:ℤ)))
    else
      (if j.val < 16 then
      (21609:ℤ)
    else
      (if j.val < 17 then
      (1058841:ℤ)
    else
      (51883209:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (2542277241:ℤ)
    else
      (if j.val < 20 then
      (124571584809:ℤ)
    else
      (6104007655641:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (81:ℤ)
    else
      (3969:ℤ))
    else
      (if j.val < 24 then
      (194481:ℤ)
    else
      (6866966937600:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (336481379942400:ℤ)
    else
      (if j.val < 27 then
      (16487587617177600:ℤ)
    else
      (807891793241702400:ℤ)))
    else
      (if j.val < 29 then
      (39586697868843417600:ℤ)
    else
      (if j.val < 30 then
      (1939748195573327462400:ℤ)
    else
      (95047661583093045657600:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (4657335417571559237222400:ℤ)
    else
      (if j.val < 33 then
      (228209435461006402623897600:ℤ)
    else
      (11182262337589313728570982400:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (61802702438400:ℤ)
    else
      (3028332419481600:ℤ))
    else
      (if j.val < 37 then
      (148388288554598400:ℤ)
    else
      (7271026139175321600:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (356280280819590758400:ℤ)
    else
      (if j.val < 40 then
      (106927970344878735360000:ℤ)
    else
      (5239470546899058032640000:ℤ)))
    else
      (if j.val < 42 then
      (256734056798053843599360000:ℤ)
    else
      (if j.val < 43 then
      (12579968783104638336368640000:ℤ)
    else
      (616418470372127278482063360000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (30204505048234236645621104640000:ℤ)
    else
      (if j.val < 46 then
      (1480020747363477595635434127360000:ℤ)
    else
      (72521016620810402186136272240640000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (3553529814419709707120677339791360000:ℤ)
    else
      (174122960906565775648913189649776640000:ℤ))
    else
      (if j.val < 50 then
      (8532025084421723006796746292839055360000:ℤ)
    else
      (418069229136664427333040568349113712640000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (20485392227696556939318987849106571919360000:ℤ)
    else
      (if j.val < 53 then
      (962351733103908618240000:ℤ)
    else
      (47155234922091522293760000:ℤ)))
    else
      (if j.val < 55 then
      (2310606511182484592394240000:ℤ)
    else
      (if j.val < 56 then
      (113219719047941745027317760000:ℤ)
    else
      (5547766233349145506338570240000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (271840545434108129810589941760000:ℤ)
    else
      (if j.val < 59 then
      (13320186726271298360718907146240000:ℤ)
    else
      (652689149587293619675226450165760000:ℤ)))
    else
      (if j.val < 61 then
      (8661165597935177564160000:ℤ)
    else
      (if j.val < 62 then
      (424397114298823700643840000:ℤ)
    else
      (20795458600642361331548160000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (734270837062955545198420033536000000:ℤ)
    else
      (if j.val < 65 then
      (35979271016084821714722581643264000000:ℤ)
    else
      (1762984279788156264021406500519936000000:ℤ)))
    else
      (if j.val < 67 then
      (86386229709619656937048918525476864000000:ℤ)
    else
      (if j.val < 68 then
      (4232925255771363189915397007748366336000000:ℤ)
    else
      (207413337532796796305854453379669950464000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (10163253539107043018986868215603827572736000000:ℤ)
    else
      (if j.val < 71 then
      (497999423416245107930356542564587551064064000000:ℤ)
    else
      (24401971747396010288587470585664790002139136000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (1195696615622404504140786058697574710104817664000000:ℤ)
    else
      (6608437533566599906785780301824000000:ℤ))
    else
      (if j.val < 75 then
      (323813439144763395432503234789376000000:ℤ)
    else
      (15866858518093406376192658504679424000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (777476067386576912433440266729291776000000:ℤ)
    else
      (if j.val < 78 then
      (38096327301942268709238573069735297024000000:ℤ)
    else
      (11433590842075266255365380503512914329600000000:ℤ)))
    else
      (if j.val < 80 then
      (560245951261688046512903644672132802150400000000:ℤ)
    else
      (if j.val < 81 then
      (27452051611822714279132278588934507305369600000000:ℤ)
    else
      (1345150528979312999677481650857790857963110400000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (65912375919986336984196600892031752040192409600000000:ℤ)
    else
      (if j.val < 84 then
      (3229706420079330512225633443709555849969428070400000000:ℤ)
    else
      (158255614583887195099056038741768236648501975449600000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (7754525114610472559853745898346643595776596797030400000000:ℤ)
    else
      (379971730615913155432833549018985536193053243054489600000000:ℤ))
    else
      (if j.val < 88 then
      (18618614800179744616208843901930291273459608909669990400000000:ℤ)
    else
      (912312125208807486194233351194584272399520836573829529600000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (44703294135231566823517434208534629347576520992117646950400000000:ℤ)
    else
      (if j.val < 91 then
      (2190461412626346774352354276218196838031249528613764700569600000000:ℤ)
    else
      (102902317578677396298288424531616228966400000000:ℤ)))
    else
      (if j.val < 93 then
      (5042213561355192418616132802049195219353600000000:ℤ)
    else
      (if j.val < 94 then
      (247068464506404428512190507300410565748326400000000:ℤ)
    else
      (12106354760813816997097334857720117721667993600000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (593211383279877032857769408028285768361731686400000000:ℤ)
    else
      (if j.val < 97 then
      (29067357780713974610030700993386002649724852633600000000:ℤ)
    else
      (1424300531254984755891504348675914129836517779046400000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (69790726031494253038683713085119792361989371173273600000000:ℤ)
    else
      (926120858208096566684595820784546060697600000000:ℤ))
    else
      (if j.val < 101 then
      (45379922052196731767545195218442756974182400000000:ℤ)
    else
      (2223616180557639856609714565703695091734937600000000:ℤ))))))))
def rowRow45 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (6:ℤ)
    else
      (294:ℤ)))
    else
      (if j.val < 16 then
      (14406:ℤ)
    else
      (if j.val < 17 then
      (705894:ℤ)
    else
      (34588806:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (1694851494:ℤ)
    else
      (if j.val < 20 then
      (83047723206:ℤ)
    else
      (4069338437094:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (108:ℤ)
    else
      (5292:ℤ))
    else
      (if j.val < 24 then
      (259308:ℤ)
    else
      (4577977958400:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (224320919961600:ℤ)
    else
      (if j.val < 27 then
      (10991725078118400:ℤ)
    else
      (538594528827801600:ℤ)))
    else
      (if j.val < 29 then
      (26391131912562278400:ℤ)
    else
      (if j.val < 30 then
      (1293165463715551641600:ℤ)
    else
      (63365107722062030438400:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (3104890278381039491481600:ℤ)
    else
      (if j.val < 33 then
      (152139623640670935082598400:ℤ)
    else
      (7454841558392875819047321600:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (123605404876800:ℤ)
    else
      (6056664838963200:ℤ))
    else
      (if j.val < 37 then
      (296776577109196800:ℤ)
    else
      (14542052278350643200:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (712560561639181516800:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (if j.val < 43 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (0:ℤ)
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (0:ℤ)
    else
      (if j.val < 53 then
      (2566271288277089648640000:ℤ)
    else
      (125747293125577392783360000:ℤ)))
    else
      (if j.val < 55 then
      (6161617363153292246384640000:ℤ)
    else
      (if j.val < 56 then
      (301919250794511320072847360000:ℤ)
    else
      (14794043288931054683569520640000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (724908121157621679494906511360000:ℤ)
    else
      (if j.val < 59 then
      (35520497936723462295250419056640000:ℤ)
    else
      (1740504398899449652467270533775360000:ℤ)))
    else
      (if j.val < 61 then
      (46192883188987613675520000:ℤ)
    else
      (if j.val < 62 then
      (2263451276260393070100480000:ℤ)
    else
      (110909112536759260434923520000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (1958055565501214787195786756096000000:ℤ)
    else
      (if j.val < 65 then
      (95944722709559524572593551048704000000:ℤ)
    else
      (4701291412768416704057084001386496000000:ℤ)))
    else
      (if j.val < 67 then
      (230363279225652418498797116067938304000000:ℤ)
    else
      (if j.val < 68 then
      (11287800682056968506441058687328976896000000:ℤ)
    else
      (553102233420791456815611875679119867904000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (27102009437618781383964981908276873527296000000:ℤ)
    else
      (if j.val < 71 then
      (1327998462443320287814284113505566802837504000000:ℤ)
    else
      (65071924659722694102899921561772773339037696000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (3188524308326412011042096156526865893612847104000000:ℤ)
    else
      (52867500268532799254286242414592000000:ℤ))
    else
      (if j.val < 75 then
      (2590507513158107163460025878315008000000:ℤ)
    else
      (126934868144747251009541268037435392000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (6219808539092615299467522133834334208000000:ℤ)
    else
      (if j.val < 78 then
      (304770618415538149673908584557882376192000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 80 then
      (0:ℤ)
    else
      (if j.val < 81 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (0:ℤ)
    else
      (if j.val < 84 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 88 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (0:ℤ)
    else
      (if j.val < 91 then
      (0:ℤ)
    else
      (1097624720839225560515076528337239775641600000000:ℤ)))
    else
      (if j.val < 93 then
      (53783611321122052465238749888524749006438400000000:ℤ)
    else
      (if j.val < 94 then
      (2635396954734980570796698744537712701315481600000000:ℤ)
    else
      (129134450782014047969038238482347922364458598400000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (6327588088318688350482873685635048195858471321600000000:ℤ)
    else
      (if j.val < 97 then
      (310051816327615729173660810596117361597065094758400000000:ℤ)
    else
      (15192539000053170729509379719209750718256189643161600000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (744434411002605365745959606241277785194553292514918400000000:ℤ)
    else
      (19757244975106060089271377510070315961548800000000:ℤ))
    else
      (if j.val < 101 then
      (968105003780196944374297497993445482115891200000000:ℤ)
    else
      (47437145185229650274340577401678828623678668800000000:ℤ))))))))
def rowRow46 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (14:ℤ)
    else
      (1372:ℤ)))
    else
      (if j.val < 4 then
      (100842:ℤ)
    else
      (if j.val < 5 then
      (6588344:ℤ)
    else
      (403536070:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (23727920916:ℤ)
    else
      (if j.val < 8 then
      (1356446145698:ℤ)
    else
      (75960984159088:ℤ)))
    else
      (if j.val < 10 then
      (4187349251769726:ℤ)
    else
      (if j.val < 11 then
      (227977903707462860:ℤ)
    else
      (12288009009832248154:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (656849936161941992232:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (14:ℤ)))
    else
      (if j.val < 16 then
      (1372:ℤ)
    else
      (if j.val < 17 then
      (100842:ℤ)
    else
      (6588344:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (403536070:ℤ)
    else
      (if j.val < 20 then
      (23727920916:ℤ)
    else
      (1356446145698:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (14:ℤ))
    else
      (if j.val < 24 then
      (1372:ℤ)
    else
      (-1961990553600:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (-288412611379200:ℤ)
    else
      (if j.val < 27 then
      (-23553696595968000:ℤ)
    else
      (-1615783586483404800:ℤ)))
    else
      (if j.val < 29 then
      (-101794365948454502400:ℤ)
    else
      (if j.val < 30 then
      (-6096351471801886310400:ℤ)
    else
      (-353034171594345598156800:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (-19960008932449539588096000:ℤ)
    else
      (if j.val < 33 then
      (-1108445829382031098458931200:ℤ)
    else
      (-60703709832627703097956761600:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-1961990553600:ℤ)
    else
      (-288412611379200:ℤ))
    else
      (if j.val < 37 then
      (-23553696595968000:ℤ)
    else
      (-1615783586483404800:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (-101794365948454502400:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (53891697053818882621440000:ℤ)))
    else
      (if j.val < 42 then
      (5281386311274250496901120000:ℤ)
    else
      (if j.val < 43 then
      (388181893878657411522232320000:ℤ)
    else
      (25361217066738950886119178240000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (1553374545337760741774799667200000:ℤ)
    else
      (if j.val < 46 then
      (91338423265860331616358220431360000:ℤ)
    else
      (5221513196698348957401811601326080000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (292404739015107541614501449674260480000:ℤ)
    else
      (16118811238207803231499392413293608960000:ℤ))
    else
      (if j.val < 50 then
      (877579722969091509270522475834874265600000:ℤ)
    else
      (47301547068034032349681161447499722915840000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (2528482697818546456510229357375439734046720000:ℤ)
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (53891697053818882621440000:ℤ)))
    else
      (if j.val < 55 then
      (5281386311274250496901120000:ℤ)
    else
      (if j.val < 56 then
      (388181893878657411522232320000:ℤ)
    else
      (25361217066738950886119178240000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (1553374545337760741774799667200000:ℤ)
    else
      (if j.val < 59 then
      (91338423265860331616358220431360000:ℤ)
    else
      (5221513196698348957401811601326080000:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (53891697053818882621440000:ℤ)
    else
      (5281386311274250496901120000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (-7552500038361828464898034630656000000:ℤ)
    else
      (if j.val < 65 then
      (-1110217505639188784340011090706432000000:ℤ)
    else
      (-90667762960533750721100905741025280000000:ℤ)))
    else
      (if j.val < 67 then
      (-6219808539092615299467522133834334208000000:ℤ)
    else
      (if j.val < 68 then
      (-391847937962834763866453894431563055104000000:ℤ)
    else
      (-23467337617996437524890961010956942966784000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (-1358972187514884609395958378543597515440128000000:ℤ)
    else
      (if j.val < 71 then
      (-76834196755649245223540723709964936449884160000000:ℤ)
    else
      (-4266859059830388084747294856693386137516900352000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (-233673281453064194523513618328326029060484366336000000:ℤ)
    else
      (-7552500038361828464898034630656000000:ℤ))
    else
      (if j.val < 75 then
      (-1110217505639188784340011090706432000000:ℤ)
    else
      (-90667762960533750721100905741025280000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (-6219808539092615299467522133834334208000000:ℤ)
    else
      (if j.val < 78 then
      (-391847937962834763866453894431563055104000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 80 then
      (207451072238613630937349463855738317596262400000000:ℤ)
    else
      (if j.val < 81 then
      (20330205079384135831860247457862355124433715200000000:ℤ)
    else
      (1494270073334733983641728188152883101645878067200000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (97625644791202620264592908292655029307530700390400000000:ℤ)
    else
      (if j.val < 84 then
      (5979570743461160491206315632925120545086255398912000000000:ℤ)
    else
      (351598759715516236882931359215997088051071817456025600000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (20099729097070344875140909368514500200252938897902796800000000:ℤ)
    else
      (1125584829435939313007890924636812011214164578282556620800000000:ℤ))
    else
      (if j.val < 88 then
      (62047863722656154629559987220604262118180822377825933721600000000:ℤ)
    else
      (3378161469344612863164932637566232048656511440570523058176000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (182082903197674633324589869164819907422585966646751192835686400000000:ℤ)
    else
      (if j.val < 91 then
      (9733158825475698581350803915355827778589140762571791035216691200000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 93 then
      (207451072238613630937349463855738317596262400000000:ℤ)
    else
      (if j.val < 94 then
      (20330205079384135831860247457862355124433715200000000:ℤ)
    else
      (1494270073334733983641728188152883101645878067200000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (97625644791202620264592908292655029307530700390400000000:ℤ)
    else
      (if j.val < 97 then
      (5979570743461160491206315632925120545086255398912000000000:ℤ)
    else
      (351598759715516236882931359215997088051071817456025600000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (20099729097070344875140909368514500200252938897902796800000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 101 then
      (207451072238613630937349463855738317596262400000000:ℤ)
    else
      (20330205079384135831860247457862355124433715200000000:ℤ))))))))
def rowRow47 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (14:ℤ)
    else
      (1372:ℤ)))
    else
      (if j.val < 4 then
      (100842:ℤ)
    else
      (if j.val < 5 then
      (6588344:ℤ)
    else
      (403536070:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (23727920916:ℤ)
    else
      (if j.val < 8 then
      (1356446145698:ℤ)
    else
      (75960984159088:ℤ)))
    else
      (if j.val < 10 then
      (4187349251769726:ℤ)
    else
      (if j.val < 11 then
      (227977903707462860:ℤ)
    else
      (12288009009832248154:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (656849936161941992232:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (126:ℤ)))
    else
      (if j.val < 16 then
      (12348:ℤ)
    else
      (if j.val < 17 then
      (907578:ℤ)
    else
      (59295096:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (3631824630:ℤ)
    else
      (if j.val < 20 then
      (213551288244:ℤ)
    else
      (12208015311282:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (1134:ℤ))
    else
      (if j.val < 24 then
      (111132:ℤ)
    else
      (1961990553600:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (288412611379200:ℤ)
    else
      (if j.val < 27 then
      (23553696595968000:ℤ)
    else
      (1615783586483404800:ℤ)))
    else
      (if j.val < 29 then
      (101794365948454502400:ℤ)
    else
      (if j.val < 30 then
      (6096351471801886310400:ℤ)
    else
      (353034171594345598156800:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (19960008932449539588096000:ℤ)
    else
      (if j.val < 33 then
      (1108445829382031098458931200:ℤ)
    else
      (60703709832627703097956761600:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (17657914982400:ℤ)
    else
      (2595713502412800:ℤ))
    else
      (if j.val < 37 then
      (211983269363712000:ℤ)
    else
      (14542052278350643200:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (916149293536090521600:ℤ)
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (5987966339313209180160000:ℤ)))
    else
      (if j.val < 42 then
      (586820701252694499655680000:ℤ)
    else
      (if j.val < 43 then
      (43131321542073045724692480000:ℤ)
    else
      (2817913007415438987346575360000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (172597171704195637974977740800000:ℤ)
    else
      (if j.val < 46 then
      (10148713696206703512928691159040000:ℤ)
    else
      (580168132966483217489090177925120000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (32489415446123060179389049963806720000:ℤ)
    else
      (1790979026467533692388821379254845440000:ℤ))
    else
      (if j.val < 50 then
      (97508858107676834363391386203874918400000:ℤ)
    else
      (5255727452003781372186795716388858101760000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (280942521979838495167803261930604414894080000:ℤ)
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (53891697053818882621440000:ℤ)))
    else
      (if j.val < 55 then
      (5281386311274250496901120000:ℤ)
    else
      (if j.val < 56 then
      (388181893878657411522232320000:ℤ)
    else
      (25361217066738950886119178240000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (1553374545337760741774799667200000:ℤ)
    else
      (if j.val < 59 then
      (91338423265860331616358220431360000:ℤ)
    else
      (5221513196698348957401811601326080000:ℤ)))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (485025273484369943592960000:ℤ)
    else
      (47532476801468254472110080000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (839166670929092051655337181184000000:ℤ)
    else
      (if j.val < 65 then
      (123357500626576531593334565634048000000:ℤ)
    else
      (10074195884503750080122322860113920000000:ℤ)))
    else
      (if j.val < 67 then
      (691089837676957255496391348203814912000000:ℤ)
    else
      (if j.val < 68 then
      (43538659773648307096272654936840339456000000:ℤ)
    else
      (2607481957555159724987884556772993662976000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (150996909723876067710662042060399723937792000000:ℤ)
    else
      (if j.val < 71 then
      (8537132972849916135948969301107215161098240000000:ℤ)
    else
      (474095451092265342749699428521487348612988928000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (25963697939229354947057068703147336562276040704000000:ℤ)
    else
      (7552500038361828464898034630656000000:ℤ))
    else
      (if j.val < 75 then
      (1110217505639188784340011090706432000000:ℤ)
    else
      (90667762960533750721100905741025280000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (6219808539092615299467522133834334208000000:ℤ)
    else
      (if j.val < 78 then
      (391847937962834763866453894431563055104000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 80 then
      (2561124348624859641201845232786892809830400000000:ℤ)
    else
      (if j.val < 81 then
      (250990186165236244837780832813115495363379200000000:ℤ)
    else
      (18447778683144863995576891211763988909208371200000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (1205254873965464447711023559168580608734946918400000000:ℤ)
    else
      (if j.val < 84 then
      (73821861030384697422300192999075562285015498752000000000:ℤ)
    else
      (4340725428586620208431251348345643062358911326617600000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (248144803667535121915319868747092595064851097504972800000000:ℤ)
    else
      (13896109005381966827257912649837185323631661460278476800000000:ℤ))
    else
      (if j.val < 88 then
      (766023008921680921352592434822274840965195337997851033600000000:ℤ)
    else
      (41705697152402627940307810340323852452549523957660778496000000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (2247937076514501645982590977343455647192419341317915960934400000000:ℤ)
    else
      (if j.val < 91 then
      (120162454635502451621614863152541083686285688426812235002675200000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 93 then
      (23050119137623736770816607095082035288473600000000:ℤ)
    else
      (if j.val < 94 then
      (2258911675487126203540027495318039458270412800000000:ℤ)
    else
      (166030008148303775960192020905875900182875340800000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (10847293865689180029399212032517225478614522265600000000:ℤ)
    else
      (if j.val < 97 then
      (664396749273462276800701736991680060565139488768000000000:ℤ)
    else
      (39066528857279581875881262135110787561230201939558400000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (2233303233007816097237878818723833355583659877544755200000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 101 then
      (207451072238613630937349463855738317596262400000000:ℤ)
    else
      (20330205079384135831860247457862355124433715200000000:ℤ))))))))
def rowRow48 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (81:ℤ)
    else
      (6561:ℤ)))
    else
      (if j.val < 4 then
      (531441:ℤ)
    else
      (if j.val < 5 then
      (43046721:ℤ)
    else
      (3486784401:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (282429536481:ℤ)
    else
      (if j.val < 8 then
      (22876792454961:ℤ)
    else
      (1853020188851841:ℤ)))
    else
      (if j.val < 10 then
      (150094635296999121:ℤ)
    else
      (if j.val < 11 then
      (12157665459056928801:ℤ)
    else
      (984770902183611232881:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (79766443076872509863361:ℤ)
    else
      (if j.val < 14 then
      (1:ℤ)
    else
      (81:ℤ)))
    else
      (if j.val < 16 then
      (6561:ℤ)
    else
      (if j.val < 17 then
      (531441:ℤ)
    else
      (43046721:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (3486784401:ℤ)
    else
      (if j.val < 20 then
      (282429536481:ℤ)
    else
      (22876792454961:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (1:ℤ)
    else
      (81:ℤ))
    else
      (if j.val < 24 then
      (6561:ℤ)
    else
      (52973744947200:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (4290873340723200:ℤ)
    else
      (if j.val < 27 then
      (347560740598579200:ℤ)
    else
      (28152419988484915200:ℤ)))
    else
      (if j.val < 29 then
      (2280346019067278131200:ℤ)
    else
      (if j.val < 30 then
      (184708027544449528627200:ℤ)
    else
      (14961350231100411818803200:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (1211869368719133357323059200:ℤ)
    else
      (if j.val < 33 then
      (98161418866249801943167795200:ℤ)
    else
      (7951074928166233957396591411200:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (52973744947200:ℤ)
    else
      (4290873340723200:ℤ))
    else
      (if j.val < 37 then
      (347560740598579200:ℤ)
    else
      (28152419988484915200:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (2280346019067278131200:ℤ)
    else
      (if j.val < 40 then
      (34644662391740710256640000:ℤ)
    else
      (2806217653730997530787840000:ℤ)))
    else
      (if j.val < 42 then
      (227303629952210799993815040000:ℤ)
    else
      (if j.val < 43 then
      (18411594026129074799499018240000:ℤ)
    else
      (1491339116116455058759420477440000:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (120798468405432859759513058672640000:ℤ)
    else
      (if j.val < 46 then
      (9784675940840061640520557752483840000:ℤ)
    else
      (792558751208044992882165177951191040000:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (64197258847851644423455379414046474240000:ℤ)
    else
      (5199977966675983198299885732537764413440000:ℤ))
    else
      (if j.val < 50 then
      (421198215300754639062290744335558917488640000:ℤ)
    else
      (34117055439361125764045550291180272316579840000:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (2763481490588251186887689573585602057642967040000:ℤ)
    else
      (if j.val < 53 then
      (34644662391740710256640000:ℤ)
    else
      (2806217653730997530787840000:ℤ)))
    else
      (if j.val < 55 then
      (227303629952210799993815040000:ℤ)
    else
      (if j.val < 56 then
      (18411594026129074799499018240000:ℤ)
    else
      (1491339116116455058759420477440000:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (120798468405432859759513058672640000:ℤ)
    else
      (if j.val < 59 then
      (9784675940840061640520557752483840000:ℤ)
    else
      (792558751208044992882165177951191040000:ℤ)))
    else
      (if j.val < 61 then
      (34644662391740710256640000:ℤ)
    else
      (if j.val < 62 then
      (2806217653730997530787840000:ℤ)
    else
      (227303629952210799993815040000:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (1835257509321924316970222415249408000000:ℤ)
    else
      (if j.val < 65 then
      (148655858255075869674588015635202048000000:ℤ)
    else
      (12041124518661145443641629266451365888000000:ℤ)))
    else
      (if j.val < 67 then
      (975331086011552780934971970582560636928000000:ℤ)
    else
      (if j.val < 68 then
      (79001817966935775255732729617187411591168000000:ℤ)
    else
      (6399147255321797795714351098992180338884608000000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (518330927681065621452862439018366607449653248000000:ℤ)
    else
      (if j.val < 71 then
      (41984805142166315337681857560487695203421913088000000:ℤ)
    else
      (3400769216515471542352230462399503311477174960128000000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (275462306537753194930530667454359768229651171770368000000:ℤ)
    else
      (1835257509321924316970222415249408000000:ℤ))
    else
      (if j.val < 75 then
      (148655858255075869674588015635202048000000:ℤ)
    else
      (12041124518661145443641629266451365888000000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (975331086011552780934971970582560636928000000:ℤ)
    else
      (if j.val < 78 then
      (79001817966935775255732729617187411591168000000:ℤ)
    else
      (1200252632237693150423236183736771694664089600000000:ℤ)))
    else
      (if j.val < 80 then
      (97220463211253145184282130882678507267791257600000000:ℤ)
    else
      (if j.val < 81 then
      (7874857520111504759926852601496959088691091865600000000:ℤ)
    else
      (637863459129031885554075060721253686183978441113600000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (51666940189451582729880079918421548580902253730201600000000:ℤ)
    else
      (if j.val < 84 then
      (4185022155345578201120286473392145435053082552146329600000000:ℤ)
    else
      (338986794582991834290743204344763780239299686723852697600000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (27457930361222338577550199551925866199383274624632068505600000000:ℤ)
    else
      (2224092359259009424781566163705995162150045244595197548953600000000:ℤ))
    else
      (if j.val < 88 then
      (180151481099979763407306859260185608134153664812211001465241600000000:ℤ)
    else
      (14592269969098360835991855600075034258866446849789091118684569600000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (1181973867496967227715340303606077774968182194832916380613450137600000000:ℤ)
    else
      (if j.val < 91 then
      (95739883267254345444942564592092299772422757781466226829689461145600000000:ℤ)
    else
      (1200252632237693150423236183736771694664089600000000:ℤ)))
    else
      (if j.val < 93 then
      (97220463211253145184282130882678507267791257600000000:ℤ)
    else
      (if j.val < 94 then
      (7874857520111504759926852601496959088691091865600000000:ℤ)
    else
      (637863459129031885554075060721253686183978441113600000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (51666940189451582729880079918421548580902253730201600000000:ℤ)
    else
      (if j.val < 97 then
      (4185022155345578201120286473392145435053082552146329600000000:ℤ)
    else
      (338986794582991834290743204344763780239299686723852697600000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (27457930361222338577550199551925866199383274624632068505600000000:ℤ)
    else
      (1200252632237693150423236183736771694664089600000000:ℤ))
    else
      (if j.val < 101 then
      (97220463211253145184282130882678507267791257600000000:ℤ)
    else
      (7874857520111504759926852601496959088691091865600000000:ℤ))))))))
def rowRow49 (j : Fin 102) : ℤ :=
  (if j.val < 51 then
      (if j.val < 25 then
      (if j.val < 12 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 4 then
      (0:ℤ)
    else
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 18 then
      (if j.val < 15 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 21 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (if j.val < 20 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 23 then
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 24 then
      (0:ℤ)
    else
      (9:ℤ))))))
    else
      (if j.val < 38 then
      (if j.val < 31 then
      (if j.val < 28 then
      (if j.val < 26 then
      (729:ℤ)
    else
      (if j.val < 27 then
      (59049:ℤ)
    else
      (4782969:ℤ)))
    else
      (if j.val < 29 then
      (387420489:ℤ)
    else
      (if j.val < 30 then
      (31381059609:ℤ)
    else
      (2541865828329:ℤ))))
    else
      (if j.val < 34 then
      (if j.val < 32 then
      (205891132094649:ℤ)
    else
      (if j.val < 33 then
      (16677181699666569:ℤ)
    else
      (1350851717672992089:ℤ)))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (9:ℤ)
    else
      (729:ℤ))
    else
      (if j.val < 37 then
      (59049:ℤ)
    else
      (4782969:ℤ)))))
    else
      (if j.val < 44 then
      (if j.val < 41 then
      (if j.val < 39 then
      (387420489:ℤ)
    else
      (if j.val < 40 then
      (11771943321600:ℤ)
    else
      (953527409049600:ℤ)))
    else
      (if j.val < 42 then
      (77235720133017600:ℤ)
    else
      (if j.val < 43 then
      (6256093330774425600:ℤ)
    else
      (506743559792728473600:ℤ))))
    else
      (if j.val < 47 then
      (if j.val < 45 then
      (41046228343211006361600:ℤ)
    else
      (if j.val < 46 then
      (3324744495800091515289600:ℤ)
    else
      (269304304159807412738457600:ℤ)))
    else
      (if j.val < 49 then
      (if j.val < 48 then
      (21813648636944400431815065600:ℤ)
    else
      (1766905539592496434977020313600:ℤ))
    else
      (if j.val < 50 then
      (143119348706992211233138645401600:ℤ)
    else
      (11592667245266369109884230277529600:ℤ)))))))
    else
      (if j.val < 76 then
      (if j.val < 63 then
      (if j.val < 57 then
      (if j.val < 54 then
      (if j.val < 52 then
      (939006046866575897900622652479897600:ℤ)
    else
      (if j.val < 53 then
      (11771943321600:ℤ)
    else
      (953527409049600:ℤ)))
    else
      (if j.val < 55 then
      (77235720133017600:ℤ)
    else
      (if j.val < 56 then
      (6256093330774425600:ℤ)
    else
      (506743559792728473600:ℤ))))
    else
      (if j.val < 60 then
      (if j.val < 58 then
      (41046228343211006361600:ℤ)
    else
      (if j.val < 59 then
      (3324744495800091515289600:ℤ)
    else
      (269304304159807412738457600:ℤ)))
    else
      (if j.val < 61 then
      (11771943321600:ℤ)
    else
      (if j.val < 62 then
      (953527409049600:ℤ)
    else
      (77235720133017600:ℤ)))))
    else
      (if j.val < 69 then
      (if j.val < 66 then
      (if j.val < 64 then
      (935405884576999176929280000:ℤ)
    else
      (if j.val < 65 then
      (75767876650736933331271680000:ℤ)
    else
      (6137198008709691599833006080000:ℤ)))
    else
      (if j.val < 67 then
      (497113038705485019586473492480000:ℤ)
    else
      (if j.val < 68 then
      (40266156135144286586504352890880000:ℤ)
    else
      (3261558646946687213506852584161280000:ℤ))))
    else
      (if j.val < 72 then
      (if j.val < 70 then
      (264186250402681664294055059317063680000:ℤ)
    else
      (if j.val < 71 then
      (21399086282617214807818459804682158080000:ℤ)
    else
      (1733325988891994399433295244179254804480000:ℤ)))
    else
      (if j.val < 74 then
      (if j.val < 73 then
      (140399405100251546354096914778519639162880000:ℤ)
    else
      (935405884576999176929280000:ℤ))
    else
      (if j.val < 75 then
      (75767876650736933331271680000:ℤ)
    else
      (6137198008709691599833006080000:ℤ))))))
    else
      (if j.val < 89 then
      (if j.val < 82 then
      (if j.val < 79 then
      (if j.val < 77 then
      (497113038705485019586473492480000:ℤ)
    else
      (if j.val < 78 then
      (40266156135144286586504352890880000:ℤ)
    else
      (815670004143077474208987740110848000000:ℤ)))
    else
      (if j.val < 80 then
      (66069270335589275410928006948978688000000:ℤ)
    else
      (if j.val < 81 then
      (5351610897182731308285168562867273728000000:ℤ)
    else
      (433480482671801235971098653592249171968000000:ℤ))))
    else
      (if j.val < 85 then
      (if j.val < 83 then
      (35111919096415900113658990940972182929408000000:ℤ)
    else
      (if j.val < 84 then
      (2844065446809687909206378266218746817282048000000:ℤ)
    else
      (230369301191584720645716639563718492199845888000000:ℤ)))
    else
      (if j.val < 87 then
      (if j.val < 86 then
      (18659913396518362372303047804661197868187516928000000:ℤ)
    else
      (1511452985117987352156546872177557027323188871168000000:ℤ))
    else
      (if j.val < 88 then
      (122427691794556975524680296646382119213178298564608000000:ℤ)
    else
      (9916643035359115017499104028356951656267442183733248000000:ℤ)))))
    else
      (if j.val < 95 then
      (if j.val < 92 then
      (if j.val < 90 then
      (803248085864088316417427426296913084157662816882393088000000:ℤ)
    else
      (if j.val < 91 then
      (65063094954991153629811621530049959816770688167473840128000000:ℤ)
    else
      (815670004143077474208987740110848000000:ℤ)))
    else
      (if j.val < 93 then
      (66069270335589275410928006948978688000000:ℤ)
    else
      (if j.val < 94 then
      (5351610897182731308285168562867273728000000:ℤ)
    else
      (433480482671801235971098653592249171968000000:ℤ))))
    else
      (if j.val < 98 then
      (if j.val < 96 then
      (35111919096415900113658990940972182929408000000:ℤ)
    else
      (if j.val < 97 then
      (2844065446809687909206378266218746817282048000000:ℤ)
    else
      (230369301191584720645716639563718492199845888000000:ℤ)))
    else
      (if j.val < 100 then
      (if j.val < 99 then
      (18659913396518362372303047804661197868187516928000000:ℤ)
    else
      (815670004143077474208987740110848000000:ℤ))
    else
      (if j.val < 101 then
      (66069270335589275410928006948978688000000:ℤ)
    else
      (5351610897182731308285168562867273728000000:ℤ))))))))
end
end Conjectures.Erdos.P931.IntegerK16L4D5
