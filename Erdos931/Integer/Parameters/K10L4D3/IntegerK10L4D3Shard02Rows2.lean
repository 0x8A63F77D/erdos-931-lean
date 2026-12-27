module
public import Erdos931.Integer.Parameters.K10L4D3.IntegerK10L4D3Shard01Rows1

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK10L4D3
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def rowRow50 (j : Fin 63) : ℤ :=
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
      (-209018880:ℤ)
    else
      (-16930529280:ℤ))
    else
      (if j.val < 18 then
      (-1371372871680:ℤ)
    else
      (-111081202606080:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-8997577411092480:ℤ)
    else
      (-728803770298490880:ℤ))
    else
      (if j.val < 22 then
      (-209018880:ℤ)
    else
      (-16930529280:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-1371372871680:ℤ)
    else
      (539369039462400:ℤ))
    else
      (if j.val < 26 then
      (43688892196454400:ℤ)
    else
      (3538800267912806400:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (286642821700937318400:ℤ)
    else
      (23218068557775922790400:ℤ))
    else
      (if j.val < 30 then
      (1880663553179849746022400:ℤ)
    else
      (152333747807567829427814400:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (12339033572412994183652966400:ℤ)
    else
      (539369039462400:ℤ))
    else
      (if j.val < 34 then
      (43688892196454400:ℤ)
    else
      (3538800267912806400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (286642821700937318400:ℤ)
    else
      (23218068557775922790400:ℤ))
    else
      (if j.val < 38 then
      (539369039462400:ℤ)
    else
      (43688892196454400:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-112738312535106650112000:ℤ)
    else
      (-9131803315343638659072000:ℤ))
    else
      (if j.val < 42 then
      (-739676068542834731384832000:ℤ)
    else
      (-59913761551969613242171392000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-4853014685709538672615882752000:ℤ)
    else
      (-393094189542472632481886502912000:ℤ))
    else
      (if j.val < 46 then
      (-112738312535106650112000:ℤ)
    else
      (-9131803315343638659072000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-739676068542834731384832000:ℤ)
    else
      (290918960730592008481013760000:ℤ))
    else
      (if j.val < 50 then
      (23564435819177952686962114560000:ℤ)
    else
      (1908719301353414167643931279360000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (154606263409626547579158433628160000:ℤ)
    else
      (12523107336179750353911833123880960000:ℤ))
    else
      (if j.val < 54 then
      (1014371694230559778666858483034357760000:ℤ)
    else
      (82164107232675342072015537125782978560000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (6655292685846702707833258507188421263360000:ℤ)
    else
      (290918960730592008481013760000:ℤ))
    else
      (if j.val < 58 then
      (23564435819177952686962114560000:ℤ)
    else
      (1908719301353414167643931279360000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (154606263409626547579158433628160000:ℤ)
    else
      (12523107336179750353911833123880960000:ℤ))
    else
      (if j.val < 62 then
      (290918960730592008481013760000:ℤ)
    else
      (23564435819177952686962114560000:ℤ)))))))
def rowRow51 (j : Fin 63) : ℤ :=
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
      (-52254720:ℤ)
    else
      (-4232632320:ℤ))
    else
      (if j.val < 18 then
      (-342843217920:ℤ)
    else
      (-27770300651520:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-2249394352773120:ℤ)
    else
      (-182200942574622720:ℤ))
    else
      (if j.val < 22 then
      (-52254720:ℤ)
    else
      (-4232632320:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-342843217920:ℤ)
    else
      (33710564966400:ℤ))
    else
      (if j.val < 26 then
      (2730555762278400:ℤ)
    else
      (221175016744550400:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (17915176356308582400:ℤ)
    else
      (1451129284860995174400:ℤ))
    else
      (if j.val < 30 then
      (117541472073740609126400:ℤ)
    else
      (9520859237972989339238400:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (771189598275812136478310400:ℤ)
    else
      (33710564966400:ℤ))
    else
      (if j.val < 34 then
      (2730555762278400:ℤ)
    else
      (221175016744550400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (17915176356308582400:ℤ)
    else
      (1451129284860995174400:ℤ))
    else
      (if j.val < 38 then
      (33710564966400:ℤ)
    else
      (2730555762278400:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-1761536133361041408000:ℤ)
    else
      (-142684426802244354048000:ℤ))
    else
      (if j.val < 42 then
      (-11557438570981792677888000:ℤ)
    else
      (-936152524249525206908928000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-75828354464211541759623168000:ℤ)
    else
      (-6142096711601134882529476608000:ℤ))
    else
      (if j.val < 46 then
      (-1761536133361041408000:ℤ)
    else
      (-142684426802244354048000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-11557438570981792677888000:ℤ)
    else
      (1136402190353875033128960000:ℤ))
    else
      (if j.val < 50 then
      (92048577418663877683445760000:ℤ)
    else
      (7455934770911774092359106560000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (603930716443853701481087631360000:ℤ)
    else
      (48918388031952149819968098140160000:ℤ))
    else
      (if j.val < 54 then
      (3962389430588124135417415949352960000:ℤ)
    else
      (320953543877638054968810691897589760000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (25997237054088682452473666043704770560000:ℤ)
    else
      (1136402190353875033128960000:ℤ))
    else
      (if j.val < 58 then
      (92048577418663877683445760000:ℤ)
    else
      (7455934770911774092359106560000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (603930716443853701481087631360000:ℤ)
    else
      (48918388031952149819968098140160000:ℤ))
    else
      (if j.val < 62 then
      (1136402190353875033128960000:ℤ)
    else
      (92048577418663877683445760000:ℤ)))))))
def rowRow52 (j : Fin 63) : ℤ :=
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
      (162:ℤ)
    else
      (13122:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (1062882:ℤ)
    else
      (86093442:ℤ))
    else
      (if j.val < 14 then
      (4:ℤ)
    else
      (324:ℤ)))))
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
      (-313528320:ℤ)
    else
      (-25395793920:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-2057059307520:ℤ)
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
      (269684519731200:ℤ))
    else
      (if j.val < 34 then
      (21844446098227200:ℤ)
    else
      (1769400133956403200:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (143321410850468659200:ℤ)
    else
      (11609034278887961395200:ℤ))
    else
      (if j.val < 38 then
      (539369039462400:ℤ)
    else
      (43688892196454400:ℤ))))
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
      (-42276867200664993792000:ℤ)
    else
      (-3424426243253864497152000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-277378525703563024269312000:ℤ)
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
      (36364870091324001060126720000:ℤ))
    else
      (if j.val < 58 then
      (2945554477397244085870264320000:ℤ)
    else
      (238589912669176770955491409920000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (19325782926203318447394804203520000:ℤ)
    else
      (1565388417022468794238979140485120000:ℤ))
    else
      (if j.val < 62 then
      (72729740182648002120253440000:ℤ)
    else
      (5891108954794488171740528640000:ℤ)))))))
def rowRow53 (j : Fin 63) : ℤ :=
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
      (9:ℤ))
    else
      (if j.val < 10 then
      (729:ℤ)
    else
      (59049:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (4782969:ℤ)
    else
      (387420489:ℤ))
    else
      (if j.val < 14 then
      (81:ℤ)
    else
      (6561:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (104509440:ℤ)
    else
      (8465264640:ℤ))
    else
      (if j.val < 18 then
      (685686435840:ℤ)
    else
      (55540601303040:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (4498788705546240:ℤ)
    else
      (364401885149245440:ℤ))
    else
      (if j.val < 22 then
      (940584960:ℤ)
    else
      (76187381760:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (6171177922560:ℤ)
    else
      (14982473318400:ℤ))
    else
      (if j.val < 26 then
      (1213580338790400:ℤ)
    else
      (98300007442022400:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (7962300602803814400:ℤ)
    else
      (644946348827108966400:ℤ))
    else
      (if j.val < 30 then
      (52240654254995826278400:ℤ)
    else
      (4231492994654661928550400:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (342750932567027616212582400:ℤ)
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
      (1213580338790400:ℤ)
    else
      (98300007442022400:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (1565809896320925696000:ℤ)
    else
      (126830601601994981376000:ℤ))
    else
      (if j.val < 42 then
      (10273278729761593491456000:ℤ)
    else
      (832135577110689072807936000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (67402981745965814897442816000:ℤ)
    else
      (5459641521423231006692868096000:ℤ))
    else
      (if j.val < 46 then
      (14092289066888331264000:ℤ)
    else
      (1141475414417954832384000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (92459508567854341423104000:ℤ)
    else
      (224474506736567907778560000:ℤ))
    else
      (if j.val < 50 then
      (18182435045662000530063360000:ℤ)
    else
      (1472777238698622042935132160000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (119294956334588385477745704960000:ℤ)
    else
      (9662891463101659223697402101760000:ℤ))
    else
      (if j.val < 54 then
      (782694208511234397119489570242560000:ℤ)
    else
      (63398230889409986166678655189647360000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (5135256702042208879500971070361436160000:ℤ)
    else
      (2020270560629111170007040000:ℤ))
    else
      (if j.val < 58 then
      (163641915410958004770570240000:ℤ)
    else
      (13254995148287598386416189440000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (1073654607011295469299711344640000:ℤ)
    else
      (86966023167914933013276618915840000:ℤ))
    else
      (if j.val < 62 then
      (18182435045662000530063360000:ℤ)
    else
      (1472777238698622042935132160000:ℤ)))))))
def rowRow54 (j : Fin 63) : ℤ :=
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
      (27:ℤ)
    else
      (2187:ℤ))
    else
      (if j.val < 18 then
      (177147:ℤ)
    else
      (14348907:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (1162261467:ℤ)
    else
      (94143178827:ℤ))
    else
      (if j.val < 22 then
      (243:ℤ)
    else
      (19683:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (1594323:ℤ)
    else
      (7741440:ℤ))
    else
      (if j.val < 26 then
      (627056640:ℤ)
    else
      (50791587840:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (4114118615040:ℤ)
    else
      (333243607818240:ℤ))
    else
      (if j.val < 30 then
      (26992732233277440:ℤ)
    else
      (2186411310895472640:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (177099316182533283840:ℤ)
    else
      (69672960:ℤ))
    else
      (if j.val < 34 then
      (5643509760:ℤ)
    else
      (457124290560:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (37027067535360:ℤ)
    else
      (2999192470364160:ℤ))
    else
      (if j.val < 38 then
      (627056640:ℤ)
    else
      (50791587840:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (1213580338790400:ℤ)
    else
      (98300007442022400:ℤ))
    else
      (if j.val < 42 then
      (7962300602803814400:ℤ)
    else
      (644946348827108966400:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (52240654254995826278400:ℤ)
    else
      (4231492994654661928550400:ℤ))
    else
      (if j.val < 46 then
      (10922223049113600:ℤ)
    else
      (884700066978201600:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (71660705425234329600:ℤ)
    else
      (231971836491988992000:ℤ))
    else
      (if j.val < 50 then
      (18789718755851108352000:ℤ)
    else
      (1521967219223939776512000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (123279344757139121897472000:ℤ)
    else
      (9985626925328268873695232000:ℤ))
    else
      (if j.val < 54 then
      (808835780951589778769313792000:ℤ)
    else
      (65515698257078772080314417152000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (5306771558823380538505467789312000:ℤ)
    else
      (2087746528427900928000:ℤ))
    else
      (if j.val < 58 then
      (169107468802659975168000:ℤ)
    else
      (13697704973015457988608000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (1109514102814252097077248000:ℤ)
    else
      (89870642327954419863257088000:ℤ))
    else
      (if j.val < 62 then
      (18789718755851108352000:ℤ)
    else
      (1521967219223939776512000:ℤ)))))))
def rowRow55 (j : Fin 63) : ℤ :=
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
      (9:ℤ))
    else
      (if j.val < 10 then
      (729:ℤ)
    else
      (59049:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (4782969:ℤ)
    else
      (387420489:ℤ))
    else
      (if j.val < 14 then
      (81:ℤ)
    else
      (6561:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (209018880:ℤ)
    else
      (16930529280:ℤ))
    else
      (if j.val < 18 then
      (1371372871680:ℤ)
    else
      (111081202606080:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (8997577411092480:ℤ)
    else
      (728803770298490880:ℤ))
    else
      (if j.val < 22 then
      (1881169920:ℤ)
    else
      (152374763520:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (12342355845120:ℤ)
    else
      (59929893273600:ℤ))
    else
      (if j.val < 26 then
      (4854321355161600:ℤ)
    else
      (393200029768089600:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (31849202411215257600:ℤ)
    else
      (2579785395308435865600:ℤ))
    else
      (if j.val < 30 then
      (208962617019983305113600:ℤ)
    else
      (16925971978618647714201600:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (1371003730268110464850329600:ℤ)
    else
      (539369039462400:ℤ))
    else
      (if j.val < 34 then
      (43688892196454400:ℤ)
    else
      (3538800267912806400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (286642821700937318400:ℤ)
    else
      (23218068557775922790400:ℤ))
    else
      (if j.val < 38 then
      (4854321355161600:ℤ)
    else
      (393200029768089600:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (12526479170567405568000:ℤ)
    else
      (1014644812815959851008000:ℤ))
    else
      (if j.val < 42 then
      (82186229838092747931648000:ℤ)
    else
      (6657084616885512582463488000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (539223853967726519179542528000:ℤ)
    else
      (43677132171385848053542944768000:ℤ))
    else
      (if j.val < 46 then
      (112738312535106650112000:ℤ)
    else
      (9131803315343638659072000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (739676068542834731384832000:ℤ)
    else
      (3591592107785086524456960000:ℤ))
    else
      (if j.val < 50 then
      (290918960730592008481013760000:ℤ)
    else
      (23564435819177952686962114560000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (1908719301353414167643931279360000:ℤ)
    else
      (154606263409626547579158433628160000:ℤ))
    else
      (if j.val < 54 then
      (12523107336179750353911833123880960000:ℤ)
    else
      (1014371694230559778666858483034357760000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (82164107232675342072015537125782978560000:ℤ)
    else
      (32324328970065778720112640000:ℤ))
    else
      (if j.val < 58 then
      (2618270646575328076329123840000:ℤ)
    else
      (212079922372601574182659031040000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (17178473712180727508795381514240000:ℤ)
    else
      (1391456370686638928212425902653440000:ℤ))
    else
      (if j.val < 62 then
      (290918960730592008481013760000:ℤ)
    else
      (23564435819177952686962114560000:ℤ)))))))
def rowRow56 (j : Fin 63) : ℤ :=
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
      (9:ℤ))
    else
      (if j.val < 10 then
      (729:ℤ)
    else
      (59049:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (4782969:ℤ)
    else
      (387420489:ℤ))
    else
      (if j.val < 14 then
      (81:ℤ)
    else
      (6561:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (52254720:ℤ)
    else
      (4232632320:ℤ))
    else
      (if j.val < 18 then
      (342843217920:ℤ)
    else
      (27770300651520:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (2249394352773120:ℤ)
    else
      (182200942574622720:ℤ))
    else
      (if j.val < 22 then
      (470292480:ℤ)
    else
      (38093690880:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (3085588961280:ℤ)
    else
      (3745618329600:ℤ))
    else
      (if j.val < 26 then
      (303395084697600:ℤ)
    else
      (24575001860505600:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (1990575150700953600:ℤ)
    else
      (161236587206777241600:ℤ))
    else
      (if j.val < 30 then
      (13060163563748956569600:ℤ)
    else
      (1057873248663665482137600:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (85687733141756904053145600:ℤ)
    else
      (33710564966400:ℤ))
    else
      (if j.val < 34 then
      (2730555762278400:ℤ)
    else
      (221175016744550400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (17915176356308582400:ℤ)
    else
      (1451129284860995174400:ℤ))
    else
      (if j.val < 38 then
      (303395084697600:ℤ)
    else
      (24575001860505600:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (195726237040115712000:ℤ)
    else
      (15853825200249372672000:ℤ))
    else
      (if j.val < 42 then
      (1284159841220199186432000:ℤ)
    else
      (104016947138836134100992000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (8425372718245726862180352000:ℤ)
    else
      (682455190177903875836608512000:ℤ))
    else
      (if j.val < 46 then
      (1761536133361041408000:ℤ)
    else
      (142684426802244354048000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (11557438570981792677888000:ℤ)
    else
      (14029656671035494236160000:ℤ))
    else
      (if j.val < 50 then
      (1136402190353875033128960000:ℤ)
    else
      (92048577418663877683445760000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (7455934770911774092359106560000:ℤ)
    else
      (603930716443853701481087631360000:ℤ))
    else
      (if j.val < 54 then
      (48918388031952149819968098140160000:ℤ)
    else
      (3962389430588124135417415949352960000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (320953543877638054968810691897589760000:ℤ)
    else
      (126266910039319448125440000:ℤ))
    else
      (if j.val < 58 then
      (10227619713184875298160640000:ℤ)
    else
      (828437196767974899151011840000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (67103412938205966831231959040000:ℤ)
    else
      (5435376447994683313329788682240000:ℤ))
    else
      (if j.val < 62 then
      (1136402190353875033128960000:ℤ)
    else
      (92048577418663877683445760000:ℤ)))))))
def rowRow57 (j : Fin 63) : ℤ :=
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
      (486:ℤ)
    else
      (39366:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (3188646:ℤ)
    else
      (258280326:ℤ))
    else
      (if j.val < 14 then
      (108:ℤ)
    else
      (8748:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (34836480:ℤ)
    else
      (2821754880:ℤ))
    else
      (if j.val < 18 then
      (228562145280:ℤ)
    else
      (18513533767680:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (1499596235182080:ℤ)
    else
      (121467295049748480:ℤ))
    else
      (if j.val < 22 then
      (940584960:ℤ)
    else
      (76187381760:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (6171177922560:ℤ)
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
      (89894839910400:ℤ))
    else
      (if j.val < 34 then
      (7281482032742400:ℤ)
    else
      (589800044652134400:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (47773803616822886400:ℤ)
    else
      (3869678092962653798400:ℤ))
    else
      (if j.val < 38 then
      (1618107118387200:ℤ)
    else
      (131066676589363200:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (521936632106975232000:ℤ)
    else
      (42276867200664993792000:ℤ))
    else
      (if j.val < 42 then
      (3424426243253864497152000:ℤ)
    else
      (277378525703563024269312000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (22467660581988604965814272000:ℤ)
    else
      (1819880507141077002230956032000:ℤ))
    else
      (if j.val < 46 then
      (14092289066888331264000:ℤ)
    else
      (1141475414417954832384000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (92459508567854341423104000:ℤ)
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
      (1346847040419407446671360000:ℤ))
    else
      (if j.val < 58 then
      (109094610273972003180380160000:ℤ)
    else
      (8836663432191732257610792960000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (715769738007530312866474229760000:ℤ)
    else
      (57977348778609955342184412610560000:ℤ))
    else
      (if j.val < 62 then
      (24243246727549334040084480000:ℤ)
    else
      (1963702984931496057246842880000:ℤ)))))))
def rowRow58 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (18:ℤ)
    else
      (2916:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (354294:ℤ)
    else
      (38263752:ℤ))
    else
      (if j.val < 6 then
      (3874204890:ℤ)
    else
      (376572715308:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (35586121596606:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (18:ℤ)
    else
      (2916:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (354294:ℤ)
    else
      (38263752:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (18:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (-11612160:ℤ)
    else
      (-2821754880:ℤ))
    else
      (if j.val < 18 then
      (-380936908800:ℤ)
    else
      (-43198245457920:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (-4498788705546240:ℤ)
    else
      (-445380081849077760:ℤ))
    else
      (if j.val < 22 then
      (-11612160:ℤ)
    else
      (-2821754880:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (-380936908800:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (2427160677580800:ℤ)
    else
      (393200029768089600:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (47773803616822886400:ℤ)
    else
      (5159570790616871731200:ℤ))
    else
      (if j.val < 30 then
      (522406542549958262784000:ℤ)
    else
      (50777915935855943142604800:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (4798513055938386626976153600:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (2427160677580800:ℤ)
    else
      (393200029768089600:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (47773803616822886400:ℤ)
    else
      (5159570790616871731200:ℤ))
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (2427160677580800:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-1565809896320925696000:ℤ)
    else
      (-380491804805984944128000:ℤ))
    else
      (if j.val < 42 then
      (-51366393648807967457280000:ℤ)
    else
      (-5824949039774823509655552000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-606626835713692334076985344000:ℤ)
    else
      (-60056056735655541073621549056000:ℤ))
    else
      (if j.val < 46 then
      (-1565809896320925696000:ℤ)
    else
      (-380491804805984944128000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (-51366393648807967457280000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (327283830821916009541140480000:ℤ)
    else
      (53019980593150393545664757760000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (6441927642067772815798268067840000:ℤ)
    else
      (695728185343319464106212951326720000:ℤ))
    else
      (if j.val < 54 then
      (70442478766011095740754061321830400000:ℤ)
    else
      (6847008936056278506001294760481914880000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (647042344457318318817122354865540956160000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 58 then
      (327283830821916009541140480000:ℤ)
    else
      (53019980593150393545664757760000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (6441927642067772815798268067840000:ℤ)
    else
      (695728185343319464106212951326720000:ℤ))
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (327283830821916009541140480000:ℤ)))))))
def rowRow59 (j : Fin 63) : ℤ :=
  (if j.val < 31 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (18:ℤ)
    else
      (2916:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (354294:ℤ)
    else
      (38263752:ℤ))
    else
      (if j.val < 6 then
      (3874204890:ℤ)
    else
      (376572715308:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (35586121596606:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 10 then
      (162:ℤ)
    else
      (26244:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (3188646:ℤ)
    else
      (344373768:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (1458:ℤ)))))
    else
      (if j.val < 23 then
      (if j.val < 19 then
      (if j.val < 17 then
      (if j.val < 16 then
      (11612160:ℤ)
    else
      (2821754880:ℤ))
    else
      (if j.val < 18 then
      (380936908800:ℤ)
    else
      (43198245457920:ℤ)))
    else
      (if j.val < 21 then
      (if j.val < 20 then
      (4498788705546240:ℤ)
    else
      (445380081849077760:ℤ))
    else
      (if j.val < 22 then
      (104509440:ℤ)
    else
      (25395793920:ℤ))))
    else
      (if j.val < 27 then
      (if j.val < 25 then
      (if j.val < 24 then
      (3428432179200:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (269684519731200:ℤ)
    else
      (43688892196454400:ℤ)))
    else
      (if j.val < 29 then
      (if j.val < 28 then
      (5308200401869209600:ℤ)
    else
      (573285643401874636800:ℤ))
    else
      (if j.val < 30 then
      (58045171394439806976000:ℤ)
    else
      (5641990659539549238067200:ℤ))))))
    else
      (if j.val < 47 then
      (if j.val < 39 then
      (if j.val < 35 then
      (if j.val < 33 then
      (if j.val < 32 then
      (533168117326487402997350400:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 34 then
      (2427160677580800:ℤ)
    else
      (393200029768089600:ℤ)))
    else
      (if j.val < 37 then
      (if j.val < 36 then
      (47773803616822886400:ℤ)
    else
      (5159570790616871731200:ℤ))
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (21844446098227200:ℤ))))
    else
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (173978877368991744000:ℤ)
    else
      (42276867200664993792000:ℤ))
    else
      (if j.val < 42 then
      (5707377072089774161920000:ℤ)
    else
      (647216559974980389961728000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (67402981745965814897442816000:ℤ)
    else
      (6672895192850615674846838784000:ℤ))
    else
      (if j.val < 46 then
      (1565809896320925696000:ℤ)
    else
      (380491804805984944128000:ℤ)))))
    else
      (if j.val < 55 then
      (if j.val < 51 then
      (if j.val < 49 then
      (if j.val < 48 then
      (51366393648807967457280000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 50 then
      (4040541121258222340014080000:ℤ)
    else
      (654567661643832019082280960000:ℤ)))
    else
      (if j.val < 53 then
      (if j.val < 52 then
      (79529970889725590318497136640000:ℤ)
    else
      (8589236856090363754397690757120000:ℤ))
    else
      (if j.val < 54 then
      (869660231679149330132766189158400000:ℤ)
    else
      (84530974519213314888904873586196480000:ℤ))))
    else
      (if j.val < 59 then
      (if j.val < 57 then
      (if j.val < 56 then
      (7988177092065658257001510553895567360000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 58 then
      (36364870091324001060126720000:ℤ)
    else
      (5891108954794488171740528640000:ℤ)))
    else
      (if j.val < 61 then
      (if j.val < 60 then
      (715769738007530312866474229760000:ℤ)
    else
      (77303131704813273789579216814080000:ℤ))
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (327283830821916009541140480000:ℤ)))))))
end
end Conjectures.Erdos.P931.IntegerK10L4D3
