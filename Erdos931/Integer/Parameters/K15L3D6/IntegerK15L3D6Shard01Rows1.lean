module
public import Erdos931.Integer.Parameters.K15L3D6.IntegerK15L3D6Shard00Rows0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK15L3D6
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def rowRow25 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (36:ℤ))
    else
      (if j.val < 3 then
      (1296:ℤ)
    else
      (46656:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (1679616:ℤ)
    else
      (60466176:ℤ))
    else
      (if j.val < 7 then
      (2176782336:ℤ)
    else
      (if j.val < 8 then
      (78364164096:ℤ)
    else
      (2821109907456:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (101559956668416:ℤ)
    else
      (3656158440062976:ℤ))
    else
      (if j.val < 12 then
      (131621703842267136:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (-356725555200:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-12842119987200:ℤ)
    else
      (-462316319539200:ℤ))
    else
      (if j.val < 22 then
      (-16643387503411200:ℤ)
    else
      (if j.val < 23 then
      (-599161950122803200:ℤ)
    else
      (-21569830204420915200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-776513887359152947200:ℤ)
    else
      (-27954499944929506099200:ℤ))
    else
      (if j.val < 27 then
      (-1006361998017462219571200:ℤ)
    else
      (if j.val < 28 then
      (-36229031928628639904563200:ℤ)
    else
      (-1304245149430631036564275200:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (127253121732748247040000:ℤ)
    else
      (4581112382378936893440000:ℤ))
    else
      (if j.val < 37 then
      (164920045765641728163840000:ℤ)
    else
      (if j.val < 38 then
      (5937121647563102213898240000:ℤ)
    else
      (213736379312271679700336640000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (7694509655241780469212119040000:ℤ)
    else
      (277002347588704096891636285440000:ℤ))
    else
      (if j.val < 42 then
      (9972084513193347488098906275840000:ℤ)
    else
      (358995042474960509571560625930240000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (12923821529098578344576182533488640000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-45394440501047804447170756608000000:ℤ)
    else
      (-1634199858037720960098147237888000000:ℤ))
    else
      (if j.val < 51 then
      (-58831194889357954563533300563968000000:ℤ)
    else
      (if j.val < 52 then
      (-2117923016016886364287198820302848000000:ℤ)
    else
      (-76245228576607909114339157530902528000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-2744828228757884728116209671112491008000000:ℤ)
    else
      (-98813816235283850212183548160049676288000000:ℤ))
    else
      (if j.val < 56 then
      (-3557297384470218607638607733761788346368000000:ℤ)
    else
      (if j.val < 57 then
      (-128062705840927869874989878415424380469248000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 61 then
      (16193356990729644223158017220192868761600000000:ℤ)
    else
      (if j.val < 62 then
      (582960851666267192033688619926943275417600000000:ℤ)
    else
      (20986590659985618913212790317369957915033600000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (755517263759482280875660451425318484941209600000000:ℤ)
    else
      (27198621495341362111523776251311465457883545600000000:ℤ))
    else
      (if j.val < 66 then
      (979150373832289036014855945047212756483807641600000000:ℤ)
    else
      (if j.val < 67 then
      (35249413457962405296534814021699659233417075097600000000:ℤ)
    else
      (1268978884486646590675253304781187732403014703513600000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (-5776584263069833588604516390204461760062496440320000000000:ℤ)
    else
      (if j.val < 72 then
      (-207957033470514009189762590047360623362249871851520000000000:ℤ)
    else
      (-7486453204938504330831453241704982441040995386654720000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (-269512315377786155909932316701379367877475833919569920000000000:ℤ)
    else
      (-9702443353600301612757563401249657243589130021104517120000000000:ℤ))
    else
      (if j.val < 76 then
      (-349287960729610858059272282444987660769208680759762616320000000000:ℤ)
    else
      (if j.val < 77 then
      (-12574366586265990890133802168019555787691512507351454187520000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow26 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (1:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (36:ℤ)
    else
      (1296:ℤ))
    else
      (if j.val < 22 then
      (46656:ℤ)
    else
      (if j.val < 23 then
      (1679616:ℤ)
    else
      (60466176:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (2176782336:ℤ)
    else
      (78364164096:ℤ))
    else
      (if j.val < 27 then
      (2821109907456:ℤ)
    else
      (if j.val < 28 then
      (101559956668416:ℤ)
    else
      (3656158440062976:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-713451110400:ℤ)
    else
      (-25684239974400:ℤ))
    else
      (if j.val < 37 then
      (-924632639078400:ℤ)
    else
      (if j.val < 38 then
      (-33286775006822400:ℤ)
    else
      (-1198323900245606400:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-43139660408841830400:ℤ)
    else
      (-1553027774718305894400:ℤ))
    else
      (if j.val < 42 then
      (-55908999889859012198400:ℤ)
    else
      (-2012723996034924439142400:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-72458063857257279809126400:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (381759365198244741120000:ℤ)
    else
      (13743337147136810680320000:ℤ))
    else
      (if j.val < 51 then
      (494760137296925184491520000:ℤ)
    else
      (if j.val < 52 then
      (17811364942689306641694720000:ℤ)
    else
      (641209137936815039101009920000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (23083528965725341407636357120000:ℤ)
    else
      (831007042766112290674908856320000:ℤ))
    else
      (if j.val < 56 then
      (29916253539580042464296718827520000:ℤ)
    else
      (if j.val < 57 then
      (1076985127424881528714681877790720000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 61 then
      (-181577762004191217788683026432000000:ℤ)
    else
      (if j.val < 62 then
      (-6536799432150883840392588951552000000:ℤ)
    else
      (-235324779557431818254133202255872000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (-8471692064067545457148795281211392000000:ℤ)
    else
      (-304980914306431636457356630123610112000000:ℤ))
    else
      (if j.val < 66 then
      (-10979312915031538912464838684449964032000000:ℤ)
    else
      (if j.val < 67 then
      (-395255264941135400848734192640198705152000000:ℤ)
    else
      (-14229189537880874430554430935047153385472000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (80966784953648221115790086100964343808000000000:ℤ)
    else
      (if j.val < 72 then
      (2914804258331335960168443099634716377088000000000:ℤ)
    else
      (104932953299928094566063951586849789575168000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (3777586318797411404378302257126592424706048000000000:ℤ)
    else
      (135993107476706810557618881256557327289417728000000000:ℤ))
    else
      (if j.val < 76 then
      (4895751869161445180074279725236063782419038208000000000:ℤ)
    else
      (if j.val < 77 then
      (176247067289812026482674070108498296167085375488000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow27 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (36:ℤ))
    else
      (if j.val < 3 then
      (1296:ℤ)
    else
      (46656:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (1679616:ℤ)
    else
      (60466176:ℤ))
    else
      (if j.val < 7 then
      (2176782336:ℤ)
    else
      (if j.val < 8 then
      (78364164096:ℤ)
    else
      (2821109907456:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (101559956668416:ℤ)
    else
      (3656158440062976:ℤ))
    else
      (if j.val < 12 then
      (131621703842267136:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (-713451110400:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-25684239974400:ℤ)
    else
      (-924632639078400:ℤ))
    else
      (if j.val < 22 then
      (-33286775006822400:ℤ)
    else
      (if j.val < 23 then
      (-1198323900245606400:ℤ)
    else
      (-43139660408841830400:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-1553027774718305894400:ℤ)
    else
      (-55908999889859012198400:ℤ))
    else
      (if j.val < 27 then
      (-2012723996034924439142400:ℤ)
    else
      (if j.val < 28 then
      (-72458063857257279809126400:ℤ)
    else
      (-2608490298861262073128550400:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (509012486930992988160000:ℤ)
    else
      (18324449529515747573760000:ℤ))
    else
      (if j.val < 37 then
      (659680183062566912655360000:ℤ)
    else
      (if j.val < 38 then
      (23748486590252408855592960000:ℤ)
    else
      (854945517249086718801346560000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (30778038620967121876848476160000:ℤ)
    else
      (1108009390354816387566545141760000:ℤ))
    else
      (if j.val < 42 then
      (39888338052773389952395625103360000:ℤ)
    else
      (1435980169899842038286242503720960000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (51695286116394313378304730133954560000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-363155524008382435577366052864000000:ℤ)
    else
      (-13073598864301767680785177903104000000:ℤ))
    else
      (if j.val < 51 then
      (-470649559114863636508266404511744000000:ℤ)
    else
      (if j.val < 52 then
      (-16943384128135090914297590562422784000000:ℤ)
    else
      (-609961828612863272914713260247220224000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-21958625830063077824929677368899928064000000:ℤ)
    else
      (-790510529882270801697468385280397410304000000:ℤ))
    else
      (if j.val < 56 then
      (-28458379075761748861108861870094306770944000000:ℤ)
    else
      (if j.val < 57 then
      (-1024501646727422958999919027323395043753984000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 61 then
      (259093711851674307570528275523085900185600000000:ℤ)
    else
      (if j.val < 62 then
      (9327373626660275072539017918831092406681600000000:ℤ)
    else
      (335785450559769902611404645077919326640537600000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (12088276220151716494010567222805095759059353600000000:ℤ)
    else
      (435177943925461793784380420020983447326136729600000000:ℤ))
    else
      (if j.val < 66 then
      (15666405981316624576237695120755404103740922265600000000:ℤ)
    else
      (if j.val < 67 then
      (563990615327398484744557024347194547734673201561600000000:ℤ)
    else
      (20303662151786345450804052876499003718448235256217600000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (-184850696418234674835344524486542776321999886090240000000000:ℤ)
    else
      (if j.val < 72 then
      (-6654625071056448294072402881515539947591995899248640000000000:ℤ)
    else
      (-239566502558032138586606503734559438113311852372951040000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (-8624394092089156989117834134444139772079226685426237440000000000:ℤ)
    else
      (-310478187315209651608242028839989031794852160675344547840000000000:ℤ))
    else
      (if j.val < 76 then
      (-11177214743347547457896713038239605144614677784312403722240000000000:ℤ)
    else
      (if j.val < 77 then
      (-402379730760511708484281669376625785206128400235246534000640000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow28 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (36:ℤ))
    else
      (if j.val < 3 then
      (1296:ℤ)
    else
      (46656:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (1679616:ℤ)
    else
      (60466176:ℤ))
    else
      (if j.val < 7 then
      (2176782336:ℤ)
    else
      (if j.val < 8 then
      (78364164096:ℤ)
    else
      (2821109907456:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (101559956668416:ℤ)
    else
      (3656158440062976:ℤ))
    else
      (if j.val < 12 then
      (131621703842267136:ℤ)
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (144:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (5184:ℤ)
    else
      (186624:ℤ))
    else
      (if j.val < 17 then
      (6718464:ℤ)
    else
      (if j.val < 18 then
      (241864704:ℤ)
    else
      (178362777600:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (6421059993600:ℤ)
    else
      (231158159769600:ℤ))
    else
      (if j.val < 22 then
      (8321693751705600:ℤ)
    else
      (if j.val < 23 then
      (299580975061401600:ℤ)
    else
      (10784915102210457600:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (388256943679576473600:ℤ)
    else
      (13977249972464753049600:ℤ))
    else
      (if j.val < 27 then
      (503180999008731109785600:ℤ)
    else
      (if j.val < 28 then
      (18114515964314319952281600:ℤ)
    else
      (652122574715315518282137600:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (713451110400:ℤ)
    else
      (25684239974400:ℤ))
    else
      (if j.val < 32 then
      (924632639078400:ℤ)
    else
      (if j.val < 33 then
      (33286775006822400:ℤ)
    else
      (1198323900245606400:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (31813280433187061760000:ℤ)
    else
      (1145278095594734223360000:ℤ))
    else
      (if j.val < 37 then
      (41230011441410432040960000:ℤ)
    else
      (if j.val < 38 then
      (1484280411890775553474560000:ℤ)
    else
      (53434094828067919925084160000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (1923627413810445117303029760000:ℤ)
    else
      (69250586897176024222909071360000:ℤ))
    else
      (if j.val < 42 then
      (2493021128298336872024726568960000:ℤ)
    else
      (89748760618740127392890156482560000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (3230955382274644586144045633372160000:ℤ)
    else
      (127253121732748247040000:ℤ))
    else
      (if j.val < 46 then
      (4581112382378936893440000:ℤ)
    else
      (if j.val < 47 then
      (164920045765641728163840000:ℤ)
    else
      (5937121647563102213898240000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (5674305062630975555896344576000000:ℤ)
    else
      (204274982254715120012268404736000000:ℤ))
    else
      (if j.val < 51 then
      (7353899361169744320441662570496000000:ℤ)
    else
      (if j.val < 52 then
      (264740377002110795535899852537856000000:ℤ)
    else
      (9530653572075988639292394691362816000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (343103528594735591014526208889061376000000:ℤ)
    else
      (12351727029410481276522943520006209536000000:ℤ))
    else
      (if j.val < 56 then
      (444662173058777325954825966720223543296000000:ℤ)
    else
      (if j.val < 57 then
      (16007838230115983734373734801928047558656000000:ℤ)
    else
      (22697220250523902223585378304000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (817099929018860480049073618944000000:ℤ)
    else
      (29415597444678977281766650281984000000:ℤ))
    else
      (if j.val < 61 then
      (1012084811920602763947376076262054297600000000:ℤ)
    else
      (if j.val < 62 then
      (36435053229141699502105538745433954713600000000:ℤ)
    else
      (1311661916249101182075799394835622369689600000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (47219828984967642554728778214082405308825600000000:ℤ)
    else
      (1699913843458835131970236015706966591117721600000000:ℤ))
    else
      (if j.val < 66 then
      (61196898364518064750928496565450797280237977600000000:ℤ)
    else
      (if j.val < 67 then
      (2203088341122650331033425876356228702088567193600000000:ℤ)
    else
      (79311180280415411917203331548824233275188418969600000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (4048339247682411055789504305048217190400000000:ℤ)
    else
      (145740212916566798008422154981735818854400000000:ℤ))
    else
      (if j.val < 71 then
      (180518258220932299643891137193889430001953013760000000000:ℤ)
    else
      (if j.val < 72 then
      (6498657295953562787180080938980019480070308495360000000000:ℤ)
    else
      (233951662654328260338482913803280701282531105832960000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (8422259855555817372185384896918105246171119809986560000000000:ℤ)
    else
      (303201354800009425398673856289051788862160313159516160000000000:ℤ))
    else
      (if j.val < 76 then
      (10915248772800339314352258826405864399037771273742581760000000000:ℤ)
    else
      (if j.val < 77 then
      (392948955820812215316681317750611118365359765854732943360000000000:ℤ)
    else
      (722073032883729198575564548775557720007812055040000000000:ℤ))))))))
def rowRow29 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (1:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (36:ℤ)
    else
      (1296:ℤ))
    else
      (if j.val < 22 then
      (46656:ℤ)
    else
      (if j.val < 23 then
      (1679616:ℤ)
    else
      (60466176:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (2176782336:ℤ)
    else
      (78364164096:ℤ))
    else
      (if j.val < 27 then
      (2821109907456:ℤ)
    else
      (if j.val < 28 then
      (101559956668416:ℤ)
    else
      (3656158440062976:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (4:ℤ)
    else
      (144:ℤ))
    else
      (if j.val < 32 then
      (5184:ℤ)
    else
      (if j.val < 33 then
      (186624:ℤ)
    else
      (6718464:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (356725555200:ℤ)
    else
      (12842119987200:ℤ))
    else
      (if j.val < 37 then
      (462316319539200:ℤ)
    else
      (if j.val < 38 then
      (16643387503411200:ℤ)
    else
      (599161950122803200:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (21569830204420915200:ℤ)
    else
      (776513887359152947200:ℤ))
    else
      (if j.val < 42 then
      (27954499944929506099200:ℤ)
    else
      (1006361998017462219571200:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (36229031928628639904563200:ℤ)
    else
      (1426902220800:ℤ))
    else
      (if j.val < 46 then
      (51368479948800:ℤ)
    else
      (if j.val < 47 then
      (1849265278156800:ℤ)
    else
      (66573550013644800:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (95439841299561185280000:ℤ)
    else
      (3435834286784202670080000:ℤ))
    else
      (if j.val < 51 then
      (123690034324231296122880000:ℤ)
    else
      (if j.val < 52 then
      (4452841235672326660423680000:ℤ)
    else
      (160302284484203759775252480000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (5770882241431335351909089280000:ℤ)
    else
      (207751760691528072668727214080000:ℤ))
    else
      (if j.val < 56 then
      (7479063384895010616074179706880000:ℤ)
    else
      (if j.val < 57 then
      (269246281856220382178670469447680000:ℤ)
    else
      (381759365198244741120000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (13743337147136810680320000:ℤ)
    else
      (494760137296925184491520000:ℤ))
    else
      (if j.val < 61 then
      (22697220250523902223585378304000000:ℤ)
    else
      (if j.val < 62 then
      (817099929018860480049073618944000000:ℤ)
    else
      (29415597444678977281766650281984000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (1058961508008443182143599410151424000000:ℤ)
    else
      (38122614288303954557169578765451264000000:ℤ))
    else
      (if j.val < 66 then
      (1372414114378942364058104835556245504000000:ℤ)
    else
      (if j.val < 67 then
      (49406908117641925106091774080024838144000000:ℤ)
    else
      (1778648692235109303819303866880894173184000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (90788881002095608894341513216000000:ℤ)
    else
      (3268399716075441920196294475776000000:ℤ))
    else
      (if j.val < 71 then
      (5060424059603013819736880381310271488000000000:ℤ)
    else
      (if j.val < 72 then
      (182175266145708497510527693727169773568000000000:ℤ)
    else
      (6558309581245505910378996974178111848448000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (236099144924838212773643891070412026544128000000000:ℤ)
    else
      (8499569217294175659851180078534832955588608000000000:ℤ))
    else
      (if j.val < 76 then
      (305984491822590323754642482827253986401189888000000000:ℤ)
    else
      (if j.val < 77 then
      (11015441705613251655167129381781143510442835968000000000:ℤ)
    else
      (20241696238412055278947521525241085952000000000:ℤ))))))))
def rowRow30 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (36:ℤ))
    else
      (if j.val < 3 then
      (1296:ℤ)
    else
      (46656:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (1679616:ℤ)
    else
      (60466176:ℤ))
    else
      (if j.val < 7 then
      (2176782336:ℤ)
    else
      (if j.val < 8 then
      (78364164096:ℤ)
    else
      (2821109907456:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (101559956668416:ℤ)
    else
      (3656158440062976:ℤ))
    else
      (if j.val < 12 then
      (131621703842267136:ℤ)
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (144:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (5184:ℤ)
    else
      (186624:ℤ))
    else
      (if j.val < 17 then
      (6718464:ℤ)
    else
      (if j.val < 18 then
      (241864704:ℤ)
    else
      (356725555200:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (12842119987200:ℤ)
    else
      (462316319539200:ℤ))
    else
      (if j.val < 22 then
      (16643387503411200:ℤ)
    else
      (if j.val < 23 then
      (599161950122803200:ℤ)
    else
      (21569830204420915200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (776513887359152947200:ℤ)
    else
      (27954499944929506099200:ℤ))
    else
      (if j.val < 27 then
      (1006361998017462219571200:ℤ)
    else
      (if j.val < 28 then
      (36229031928628639904563200:ℤ)
    else
      (1304245149430631036564275200:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (1426902220800:ℤ)
    else
      (51368479948800:ℤ))
    else
      (if j.val < 32 then
      (1849265278156800:ℤ)
    else
      (if j.val < 33 then
      (66573550013644800:ℤ)
    else
      (2396647800491212800:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (127253121732748247040000:ℤ)
    else
      (4581112382378936893440000:ℤ))
    else
      (if j.val < 37 then
      (164920045765641728163840000:ℤ)
    else
      (if j.val < 38 then
      (5937121647563102213898240000:ℤ)
    else
      (213736379312271679700336640000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (7694509655241780469212119040000:ℤ)
    else
      (277002347588704096891636285440000:ℤ))
    else
      (if j.val < 42 then
      (9972084513193347488098906275840000:ℤ)
    else
      (358995042474960509571560625930240000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (12923821529098578344576182533488640000:ℤ)
    else
      (509012486930992988160000:ℤ))
    else
      (if j.val < 46 then
      (18324449529515747573760000:ℤ)
    else
      (if j.val < 47 then
      (659680183062566912655360000:ℤ)
    else
      (23748486590252408855592960000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (45394440501047804447170756608000000:ℤ)
    else
      (1634199858037720960098147237888000000:ℤ))
    else
      (if j.val < 51 then
      (58831194889357954563533300563968000000:ℤ)
    else
      (if j.val < 52 then
      (2117923016016886364287198820302848000000:ℤ)
    else
      (76245228576607909114339157530902528000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (2744828228757884728116209671112491008000000:ℤ)
    else
      (98813816235283850212183548160049676288000000:ℤ))
    else
      (if j.val < 56 then
      (3557297384470218607638607733761788346368000000:ℤ)
    else
      (if j.val < 57 then
      (128062705840927869874989878415424380469248000000:ℤ)
    else
      (181577762004191217788683026432000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (6536799432150883840392588951552000000:ℤ)
    else
      (235324779557431818254133202255872000000:ℤ))
    else
      (if j.val < 61 then
      (16193356990729644223158017220192868761600000000:ℤ)
    else
      (if j.val < 62 then
      (582960851666267192033688619926943275417600000000:ℤ)
    else
      (20986590659985618913212790317369957915033600000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (755517263759482280875660451425318484941209600000000:ℤ)
    else
      (27198621495341362111523776251311465457883545600000000:ℤ))
    else
      (if j.val < 66 then
      (979150373832289036014855945047212756483807641600000000:ℤ)
    else
      (if j.val < 67 then
      (35249413457962405296534814021699659233417075097600000000:ℤ)
    else
      (1268978884486646590675253304781187732403014703513600000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (64773427962918576892632068880771475046400000000:ℤ)
    else
      (2331843406665068768134754479707773101670400000000:ℤ))
    else
      (if j.val < 71 then
      (5776584263069833588604516390204461760062496440320000000000:ℤ)
    else
      (if j.val < 72 then
      (207957033470514009189762590047360623362249871851520000000000:ℤ)
    else
      (7486453204938504330831453241704982441040995386654720000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (269512315377786155909932316701379367877475833919569920000000000:ℤ)
    else
      (9702443353600301612757563401249657243589130021104517120000000000:ℤ))
    else
      (if j.val < 76 then
      (349287960729610858059272282444987660769208680759762616320000000000:ℤ)
    else
      (if j.val < 77 then
      (12574366586265990890133802168019555787691512507351454187520000000000:ℤ)
    else
      (23106337052279334354418065560817847040249985761280000000000:ℤ))))))))
def rowRow31 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (144:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (5184:ℤ)
    else
      (186624:ℤ))
    else
      (if j.val < 17 then
      (6718464:ℤ)
    else
      (if j.val < 18 then
      (241864704:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (713451110400:ℤ)
    else
      (25684239974400:ℤ))
    else
      (if j.val < 32 then
      (924632639078400:ℤ)
    else
      (if j.val < 33 then
      (33286775006822400:ℤ)
    else
      (1198323900245606400:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (127253121732748247040000:ℤ))
    else
      (if j.val < 46 then
      (4581112382378936893440000:ℤ)
    else
      (if j.val < 47 then
      (164920045765641728163840000:ℤ)
    else
      (5937121647563102213898240000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (if j.val < 52 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (if j.val < 57 then
      (0:ℤ)
    else
      (22697220250523902223585378304000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (817099929018860480049073618944000000:ℤ)
    else
      (29415597444678977281766650281984000000:ℤ))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (4048339247682411055789504305048217190400000000:ℤ)
    else
      (145740212916566798008422154981735818854400000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (if j.val < 77 then
      (0:ℤ)
    else
      (722073032883729198575564548775557720007812055040000000000:ℤ))))))))
def rowRow32 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (12:ℤ))
    else
      (if j.val < 3 then
      (864:ℤ)
    else
      (46656:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (2239488:ℤ)
    else
      (100776960:ℤ))
    else
      (if j.val < 7 then
      (4353564672:ℤ)
    else
      (if j.val < 8 then
      (182849716224:ℤ)
    else
      (7522959753216:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (304679870005248:ℤ)
    else
      (12187194800209920:ℤ))
    else
      (if j.val < 12 then
      (482612914088312832:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-4280706662400:ℤ)
    else
      (-308210879692800:ℤ))
    else
      (if j.val < 22 then
      (-16643387503411200:ℤ)
    else
      (if j.val < 23 then
      (-798882600163737600:ℤ)
    else
      (-35949717007368192000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-1553027774718305894400:ℤ)
    else
      (-65227166538168847564800:ℤ))
    else
      (if j.val < 27 then
      (-2683631994713232585523200:ℤ)
    else
      (if j.val < 28 then
      (-108687095785885919713689600:ℤ)
    else
      (-4347483831435436788547584000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (1527037460792978964480000:ℤ))
    else
      (if j.val < 37 then
      (109946697177094485442560000:ℤ)
    else
      (if j.val < 38 then
      (5937121647563102213898240000:ℤ)
    else
      (284981839083028906267115520000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (12824182758736300782020198400000:ℤ)
    else
      (554004695177408193783272570880000:ℤ))
    else
      (if j.val < 42 then
      (23268197197451144138897447976960000:ℤ)
    else
      (957320113266561358857495002480640000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (38771464587295735033728547600465920000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (0:ℤ)
    else
      (-544733286012573653366049079296000000:ℤ))
    else
      (if j.val < 51 then
      (-39220796592905303042355533709312000000:ℤ)
    else
      (if j.val < 52 then
      (-2117923016016886364287198820302848000000:ℤ)
    else
      (-101660304768810545485785543374536704000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-4574713714596474546860349451854151680000000:ℤ)
    else
      (-197627632470567700424367096320099352576000000:ℤ))
    else
      (if j.val < 56 then
      (-8300360563763843417823418045444172808192000000:ℤ)
    else
      (if j.val < 57 then
      (-341500548909140986333306342441131681251328000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (194320283888755730677896206642314425139200000000:ℤ)
    else
      (13991060439990412608808526878246638610022400000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (755517263759482280875660451425318484941209600000000:ℤ)
    else
      (36264828660455149482031701668415287277178060800000000:ℤ))
    else
      (if j.val < 66 then
      (1631917289720481726691426575078687927473012736000000000:ℤ)
    else
      (if j.val < 67 then
      (70498826915924810593069628043399318466834150195200000000:ℤ)
    else
      (2960950730468842044908924377822771375607034308198400000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (-69319011156838003063254196682453541120749957283840000000000:ℤ)
    else
      (-4990968803292336220554302161136654960693996924436480000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (-269512315377786155909932316701379367877475833919569920000000000:ℤ)
    else
      (-12936591138133735483676751201666209658118840028139356160000000000:ℤ))
    else
      (if j.val < 76 then
      (-582146601216018096765453804074979434615347801266271027200000000000:ℤ)
    else
      (if j.val < 77 then
      (-25148733172531981780267604336039111575383025014702908375040000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow33 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (12:ℤ))
    else
      (if j.val < 3 then
      (864:ℤ)
    else
      (46656:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (2239488:ℤ)
    else
      (100776960:ℤ))
    else
      (if j.val < 7 then
      (4353564672:ℤ)
    else
      (if j.val < 8 then
      (182849716224:ℤ)
    else
      (7522959753216:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (304679870005248:ℤ)
    else
      (12187194800209920:ℤ))
    else
      (if j.val < 12 then
      (482612914088312832:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (48:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (3456:ℤ)
    else
      (186624:ℤ))
    else
      (if j.val < 17 then
      (8957952:ℤ)
    else
      (if j.val < 18 then
      (403107840:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (2140353331200:ℤ)
    else
      (154105439846400:ℤ))
    else
      (if j.val < 22 then
      (8321693751705600:ℤ)
    else
      (if j.val < 23 then
      (399441300081868800:ℤ)
    else
      (17974858503684096000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (776513887359152947200:ℤ)
    else
      (32613583269084423782400:ℤ))
    else
      (if j.val < 27 then
      (1341815997356616292761600:ℤ)
    else
      (if j.val < 28 then
      (54343547892942959856844800:ℤ)
    else
      (2173741915717718394273792000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
    else
      (8561413324800:ℤ))
    else
      (if j.val < 32 then
      (616421759385600:ℤ)
    else
      (if j.val < 33 then
      (33286775006822400:ℤ)
    else
      (1597765200327475200:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (381759365198244741120000:ℤ))
    else
      (if j.val < 37 then
      (27486674294273621360640000:ℤ)
    else
      (if j.val < 38 then
      (1484280411890775553474560000:ℤ)
    else
      (71245459770757226566778880000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (3206045689684075195505049600000:ℤ)
    else
      (138501173794352048445818142720000:ℤ))
    else
      (if j.val < 42 then
      (5817049299362786034724361994240000:ℤ)
    else
      (239330028316640339714373750620160000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (9692866146823933758432136900116480000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (1527037460792978964480000:ℤ)
    else
      (if j.val < 47 then
      (109946697177094485442560000:ℤ)
    else
      (5937121647563102213898240000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (0:ℤ)
    else
      (68091660751571706670756134912000000:ℤ))
    else
      (if j.val < 51 then
      (4902599574113162880294441713664000000:ℤ)
    else
      (if j.val < 52 then
      (264740377002110795535899852537856000000:ℤ)
    else
      (12707538096101318185723192921817088000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (571839214324559318357543681481768960000000:ℤ)
    else
      (24703454058820962553045887040012419072000000:ℤ))
    else
      (if j.val < 56 then
      (1037545070470480427227927255680521601024000000:ℤ)
    else
      (if j.val < 57 then
      (42687568613642623291663292805141460156416000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (272366643006286826683024539648000000:ℤ)
    else
      (19610398296452651521177766854656000000:ℤ))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (12145017743047233167368512915144651571200000000:ℤ)
    else
      (874441277499400788050532929890414913126400000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (47219828984967642554728778214082405308825600000000:ℤ)
    else
      (2266551791278446842626981354275955454823628800000000:ℤ))
    else
      (if j.val < 66 then
      (101994830607530107918214160942417995467063296000000000:ℤ)
    else
      (if j.val < 67 then
      (4406176682245300662066851752712457404177134387200000000:ℤ)
    else
      (185059420654302627806807773613923210975439644262400000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (48580070972188932669474051660578606284800000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (2166219098651187595726693646326673160023436165120000000000:ℤ)
    else
      (155967775102885506892321942535520467521687403888640000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (8422259855555817372185384896918105246171119809986560000000000:ℤ)
    else
      (404268473066679233864898475052069051816213750879354880000000000:ℤ))
    else
      (if j.val < 76 then
      (18192081288000565523920431377343107331729618789570969600000000000:ℤ)
    else
      (if j.val < 77 then
      (785897911641624430633362635501222236730719531709465886720000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow34 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (64:ℤ))
    else
      (if j.val < 3 then
      (4096:ℤ)
    else
      (262144:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (16777216:ℤ)
    else
      (1073741824:ℤ))
    else
      (if j.val < 7 then
      (68719476736:ℤ)
    else
      (if j.val < 8 then
      (4398046511104:ℤ)
    else
      (281474976710656:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (18014398509481984:ℤ)
    else
      (1152921504606846976:ℤ))
    else
      (if j.val < 12 then
      (73786976294838206464:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (980995276800:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (62783697715200:ℤ)
    else
      (4018156653772800:ℤ))
    else
      (if j.val < 22 then
      (257162025841459200:ℤ)
    else
      (if j.val < 23 then
      (16458369653853388800:ℤ)
    else
      (1053335657846616883200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (67413482102183480524800:ℤ)
    else
      (4314462854539742753587200:ℤ))
    else
      (if j.val < 27 then
      (276125622690543536229580800:ℤ)
    else
      (if j.val < 28 then
      (17672039852194786318693171200:ℤ)
    else
      (1131010550540466324396362956800:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (962351733103908618240000:ℤ)
    else
      (61590510918650151567360000:ℤ))
    else
      (if j.val < 37 then
      (3941792698793609700311040000:ℤ)
    else
      (if j.val < 38 then
      (252274732722791020819906560000:ℤ)
    else
      (16145582894258625332474019840000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (1033317305232552021278337269760000:ℤ)
    else
      (66132307534883329361813585264640000:ℤ))
    else
      (if j.val < 42 then
      (4232467682232533079156069456936960000:ℤ)
    else
      (270877931662882117065988445243965440000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (17336187626424455492223260495613788160000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (944062504795228558112254328832000000:ℤ)
    else
      (60420000306894627719184277045248000000:ℤ))
    else
      (if j.val < 51 then
      (3866880019641256174027793730895872000000:ℤ)
    else
      (if j.val < 52 then
      (247480321257040395137778798777335808000000:ℤ)
    else
      (15838740560450585288817843121749491712000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (1013679395868837458484341959791967469568000000:ℤ)
    else
      (64875481335605597342997885426685918052352000000:ℤ))
    else
      (if j.val < 56 then
      (4152030805478758229951864667307898755350528000000:ℤ)
    else
      (if j.val < 57 then
      (265729971550640526716919338707705520342433792000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 61 then
      (926120858208096566684595820784546060697600000000:ℤ)
    else
      (if j.val < 62 then
      (59271734925318180267814132530210947884646400000000:ℤ)
    else
      (3793391035220363537140104481933500664617369600000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (242777026254103266376966686843744042535511654400000000:ℤ)
    else
      (15537729680262609048125867957999618722272745881600000000:ℤ))
    else
      (if j.val < 66 then
      (994414699536806979080055549311975598225455736422400000000:ℤ)
    else
      (if j.val < 67 then
      (63642540770355646661123555155966438286429167131033600000000:ℤ)
    else
      (4073122609302761386311907529981852050331466696386150400000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (908520187648105243435884735506658955976391713095680000000000:ℤ)
    else
      (if j.val < 72 then
      (58145292009478735579896623072426173182489069638123520000000000:ℤ)
    else
      (3721298688606639077113383876635275083679300456839905280000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (238163116070824900935256568104657605355475229237753937920000000000:ℤ)
    else
      (15242439428532793659856420358698086742750414671216252026880000000000:ℤ))
    else
      (if j.val < 76 then
      (975516123426098794230810902956677551536026538957840129720320000000000:ℤ)
    else
      (if j.val < 77 then
      (62433031899270322830771897789227363298305698493301768302100480000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow35 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (1:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (64:ℤ)
    else
      (4096:ℤ))
    else
      (if j.val < 22 then
      (262144:ℤ)
    else
      (if j.val < 23 then
      (16777216:ℤ)
    else
      (1073741824:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (68719476736:ℤ)
    else
      (4398046511104:ℤ))
    else
      (if j.val < 27 then
      (281474976710656:ℤ)
    else
      (if j.val < 28 then
      (18014398509481984:ℤ)
    else
      (1152921504606846976:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (1961990553600:ℤ)
    else
      (125567395430400:ℤ))
    else
      (if j.val < 37 then
      (8036313307545600:ℤ)
    else
      (if j.val < 38 then
      (514324051682918400:ℤ)
    else
      (32916739307706777600:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (2106671315693233766400:ℤ)
    else
      (134826964204366961049600:ℤ))
    else
      (if j.val < 42 then
      (8628925709079485507174400:ℤ)
    else
      (552251245381087072459161600:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (35344079704389572637386342400:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (2887055199311725854720000:ℤ)
    else
      (184771532755950454702080000:ℤ))
    else
      (if j.val < 51 then
      (11825378096380829100933120000:ℤ)
    else
      (if j.val < 52 then
      (756824198168373062459719680000:ℤ)
    else
      (48436748682775875997422059520000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (3099951915697656063835011809280000:ℤ)
    else
      (198396922604649988085440755793920000:ℤ))
    else
      (if j.val < 56 then
      (12697403046697599237468208370810880000:ℤ)
    else
      (if j.val < 57 then
      (812633794988646351197965335731896320000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 61 then
      (3776250019180914232449017315328000000:ℤ)
    else
      (if j.val < 62 then
      (241680001227578510876737108180992000000:ℤ)
    else
      (15467520078565024696111174923583488000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (989921285028161580551115195109343232000000:ℤ)
    else
      (63354962241802341155271372486997966848000000:ℤ))
    else
      (if j.val < 66 then
      (4054717583475349833937367839167869878272000000:ℤ)
    else
      (if j.val < 67 then
      (259501925342422389371991541706743672209408000000:ℤ)
    else
      (16608123221915032919807458669231595021402112000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (4630604291040482833422979103922730303488000000000:ℤ)
    else
      (if j.val < 72 then
      (296358674626590901339070662651054739423232000000000:ℤ)
    else
      (18966955176101817685700522409667503323086848000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (1213885131270516331884833434218720212677558272000000000:ℤ)
    else
      (77688648401313045240629339789998093611363729408000000000:ℤ))
    else
      (if j.val < 76 then
      (4972073497684034895400277746559877991127278682112000000000:ℤ)
    else
      (if j.val < 77 then
      (318212703851778233305617775779832191432145835655168000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow36 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (64:ℤ))
    else
      (if j.val < 3 then
      (4096:ℤ)
    else
      (262144:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (16777216:ℤ)
    else
      (1073741824:ℤ))
    else
      (if j.val < 7 then
      (68719476736:ℤ)
    else
      (if j.val < 8 then
      (4398046511104:ℤ)
    else
      (281474976710656:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (18014398509481984:ℤ)
    else
      (1152921504606846976:ℤ))
    else
      (if j.val < 12 then
      (73786976294838206464:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (1961990553600:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (125567395430400:ℤ)
    else
      (8036313307545600:ℤ))
    else
      (if j.val < 22 then
      (514324051682918400:ℤ)
    else
      (if j.val < 23 then
      (32916739307706777600:ℤ)
    else
      (2106671315693233766400:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (134826964204366961049600:ℤ)
    else
      (8628925709079485507174400:ℤ))
    else
      (if j.val < 27 then
      (552251245381087072459161600:ℤ)
    else
      (if j.val < 28 then
      (35344079704389572637386342400:ℤ)
    else
      (2262021101080932648792725913600:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (3849406932415634472960000:ℤ)
    else
      (246362043674600606269440000:ℤ))
    else
      (if j.val < 37 then
      (15767170795174438801244160000:ℤ)
    else
      (if j.val < 38 then
      (1009098930891164083279626240000:ℤ)
    else
      (64582331577034501329896079360000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (4133269220930208085113349079040000:ℤ)
    else
      (264529230139533317447254341058560000:ℤ))
    else
      (if j.val < 42 then
      (16929870728930132316624277827747840000:ℤ)
    else
      (1083511726651528468263953780975861760000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (69344750505697821968893041982455152640000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (7552500038361828464898034630656000000:ℤ)
    else
      (483360002455157021753474216361984000000:ℤ))
    else
      (if j.val < 51 then
      (30935040157130049392222349847166976000000:ℤ)
    else
      (if j.val < 52 then
      (1979842570056323161102230390218686464000000:ℤ)
    else
      (126709924483604682310542744973995933696000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (8109435166950699667874735678335739756544000000:ℤ)
    else
      (519003850684844778743983083413487344418816000000:ℤ))
    else
      (if j.val < 56 then
      (33216246443830065839614917338463190042804224000000:ℤ)
    else
      (if j.val < 57 then
      (2125839772405124213735354709661644162739470336000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 61 then
      (14817933731329545066953533132552736971161600000000:ℤ)
    else
      (if j.val < 62 then
      (948347758805090884285026120483375166154342400000000:ℤ)
    else
      (60694256563525816594241671710936010633877913600000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (3884432420065652262031466989499904680568186470400000000:ℤ)
    else
      (248603674884201744770013887327993899556363934105600000000:ℤ))
    else
      (if j.val < 66 then
      (15910635192588911665280888788991609571607291782758400000000:ℤ)
    else
      (if j.val < 67 then
      (1018280652325690346577976882495463012582866674096537600000000:ℤ)
    else
      (65169961748844182180990520479709632805303467142178406400000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (29072646004739367789948311536213086591244534819061760000000000:ℤ)
    else
      (if j.val < 72 then
      (1860649344303319538556691938317637541839650228419952640000000000:ℤ)
    else
      (119081558035412450467628284052328802677737614618876968960000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (7621219714266396829928210179349043371375207335608126013440000000000:ℤ)
    else
      (487758061713049397115405451478338775768013269478920064860160000000000:ℤ))
    else
      (if j.val < 76 then
      (31216515949635161415385948894613681649152849246650884151050240000000000:ℤ)
    else
      (if j.val < 77 then
      (1997857020776650330584700729255275625545782351785656585667215360000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow37 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (64:ℤ))
    else
      (if j.val < 3 then
      (4096:ℤ)
    else
      (262144:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (16777216:ℤ)
    else
      (1073741824:ℤ))
    else
      (if j.val < 7 then
      (68719476736:ℤ)
    else
      (if j.val < 8 then
      (4398046511104:ℤ)
    else
      (281474976710656:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (18014398509481984:ℤ)
    else
      (1152921504606846976:ℤ))
    else
      (if j.val < 12 then
      (73786976294838206464:ℤ)
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (256:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (16384:ℤ)
    else
      (1048576:ℤ))
    else
      (if j.val < 17 then
      (67108864:ℤ)
    else
      (if j.val < 18 then
      (4294967296:ℤ)
    else
      (-490497638400:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-31391848857600:ℤ)
    else
      (-2009078326886400:ℤ))
    else
      (if j.val < 22 then
      (-128581012920729600:ℤ)
    else
      (if j.val < 23 then
      (-8229184826926694400:ℤ)
    else
      (-526667828923308441600:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-33706741051091740262400:ℤ)
    else
      (-2157231427269871376793600:ℤ))
    else
      (if j.val < 27 then
      (-138062811345271768114790400:ℤ)
    else
      (if j.val < 28 then
      (-8836019926097393159346585600:ℤ)
    else
      (-565505275270233162198181478400:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-1961990553600:ℤ)
    else
      (-125567395430400:ℤ))
    else
      (if j.val < 32 then
      (-8036313307545600:ℤ)
    else
      (if j.val < 33 then
      (-514324051682918400:ℤ)
    else
      (-32916739307706777600:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (240587933275977154560000:ℤ)
    else
      (15397627729662537891840000:ℤ))
    else
      (if j.val < 37 then
      (985448174698402425077760000:ℤ)
    else
      (if j.val < 38 then
      (63068683180697755204976640000:ℤ)
    else
      (4036395723564656333118504960000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (258329326308138005319584317440000:ℤ)
    else
      (16533076883720832340453396316160000:ℤ))
    else
      (if j.val < 42 then
      (1058116920558133269789017364234240000:ℤ)
    else
      (67719482915720529266497111310991360000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (4334046906606113873055815123903447040000:ℤ)
    else
      (962351733103908618240000:ℤ))
    else
      (if j.val < 46 then
      (61590510918650151567360000:ℤ)
    else
      (if j.val < 47 then
      (3941792698793609700311040000:ℤ)
    else
      (252274732722791020819906560000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-118007813099403569764031791104000000:ℤ)
    else
      (-7552500038361828464898034630656000000:ℤ))
    else
      (if j.val < 51 then
      (-483360002455157021753474216361984000000:ℤ)
    else
      (if j.val < 52 then
      (-30935040157130049392222349847166976000000:ℤ)
    else
      (-1979842570056323161102230390218686464000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-126709924483604682310542744973995933696000000:ℤ)
    else
      (-8109435166950699667874735678335739756544000000:ℤ))
    else
      (if j.val < 56 then
      (-519003850684844778743983083413487344418816000000:ℤ)
    else
      (if j.val < 57 then
      (-33216246443830065839614917338463190042804224000000:ℤ)
    else
      (-472031252397614279056127164416000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-30210000153447313859592138522624000000:ℤ)
    else
      (-1933440009820628087013896865447936000000:ℤ))
    else
      (if j.val < 61 then
      (57882553638006035417787238799034128793600000000:ℤ)
    else
      (if j.val < 62 then
      (3704483432832386266738383283138184242790400000000:ℤ)
    else
      (237086939701272721071256530120843791538585600000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (15173564140881454148560417927734002658469478400000000:ℤ)
    else
      (971108105016413065507866747374976170142046617600000000:ℤ))
    else
      (if j.val < 66 then
      (62150918721050436192503471831998474889090983526400000000:ℤ)
    else
      (if j.val < 67 then
      (3977658798147227916320222197247902392901822945689600000000:ℤ)
    else
      (254570163081422586644494220623865753145716668524134400000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (231530214552024141671148955196136515174400000000:ℤ)
    else
      (14817933731329545066953533132552736971161600000000:ℤ))
    else
      (if j.val < 71 then
      (-28391255864003288857371397984583092374262241034240000000000:ℤ)
    else
      (if j.val < 72 then
      (-1817040375296210486871769471013317911952783426191360000000000:ℤ)
    else
      (-116290584018957471159793246144852346364978139276247040000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (-7442597377213278154226767753270550167358600913679810560000000000:ℤ)
    else
      (-476326232141649801870513136209315210710950458475507875840000000000:ℤ))
    else
      (if j.val < 76 then
      (-30484878857065587319712840717396173485500829342432504053760000000000:ℤ)
    else
      (if j.val < 77 then
      (-1951032246852197588461621805913355103072053077915680259440640000000000:ℤ)
    else
      (-113565023456013155429485591938332369497048964136960000000000:ℤ))))))))
def rowRow38 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (1:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (64:ℤ)
    else
      (4096:ℤ))
    else
      (if j.val < 22 then
      (262144:ℤ)
    else
      (if j.val < 23 then
      (16777216:ℤ)
    else
      (1073741824:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (68719476736:ℤ)
    else
      (4398046511104:ℤ))
    else
      (if j.val < 27 then
      (281474976710656:ℤ)
    else
      (if j.val < 28 then
      (18014398509481984:ℤ)
    else
      (1152921504606846976:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (4:ℤ)
    else
      (256:ℤ))
    else
      (if j.val < 32 then
      (16384:ℤ)
    else
      (if j.val < 33 then
      (1048576:ℤ)
    else
      (67108864:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-980995276800:ℤ)
    else
      (-62783697715200:ℤ))
    else
      (if j.val < 37 then
      (-4018156653772800:ℤ)
    else
      (if j.val < 38 then
      (-257162025841459200:ℤ)
    else
      (-16458369653853388800:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-1053335657846616883200:ℤ)
    else
      (-67413482102183480524800:ℤ))
    else
      (if j.val < 42 then
      (-4314462854539742753587200:ℤ)
    else
      (-276125622690543536229580800:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-17672039852194786318693171200:ℤ)
    else
      (-3923981107200:ℤ))
    else
      (if j.val < 46 then
      (-251134790860800:ℤ)
    else
      (if j.val < 47 then
      (-16072626615091200:ℤ)
    else
      (-1028648103365836800:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (721763799827931463680000:ℤ)
    else
      (46192883188987613675520000:ℤ))
    else
      (if j.val < 51 then
      (2956344524095207275233280000:ℤ)
    else
      (if j.val < 52 then
      (189206049542093265614929920000:ℤ)
    else
      (12109187170693968999355514880000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (774987978924414015958752952320000:ℤ)
    else
      (49599230651162497021360188948480000:ℤ))
    else
      (if j.val < 56 then
      (3174350761674399809367052092702720000:ℤ)
    else
      (if j.val < 57 then
      (203158448747161587799491333932974080000:ℤ)
    else
      (2887055199311725854720000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (184771532755950454702080000:ℤ)
    else
      (11825378096380829100933120000:ℤ))
    else
      (if j.val < 61 then
      (-472031252397614279056127164416000000:ℤ)
    else
      (if j.val < 62 then
      (-30210000153447313859592138522624000000:ℤ)
    else
      (-1933440009820628087013896865447936000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (-123740160628520197568889399388667904000000:ℤ)
    else
      (-7919370280225292644408921560874745856000000:ℤ))
    else
      (if j.val < 66 then
      (-506839697934418729242170979895983734784000000:ℤ)
    else
      (if j.val < 67 then
      (-32437740667802798671498942713342959026176000000:ℤ)
    else
      (-2076015402739379114975932333653949377675264000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (-1888125009590457116224508657664000000:ℤ)
    else
      (-120840000613789255438368554090496000000:ℤ))
    else
      (if j.val < 71 then
      (289412768190030177088936193995170643968000000000:ℤ)
    else
      (if j.val < 72 then
      (18522417164161931333691916415690921213952000000000:ℤ)
    else
      (1185434698506363605356282650604218957692928000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (75867820704407270742802089638670013292347392000000000:ℤ)
    else
      (4855540525082065327539333736874880850710233088000000000:ℤ))
    else
      (if j.val < 76 then
      (310754593605252180962517359159992374445454917632000000000:ℤ)
    else
      (if j.val < 77 then
      (19888293990736139581601110986239511964509114728448000000000:ℤ)
    else
      (1157651072760120708355744775980682575872000000000:ℤ))))))))
def rowRow39 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (64:ℤ))
    else
      (if j.val < 3 then
      (4096:ℤ)
    else
      (262144:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (16777216:ℤ)
    else
      (1073741824:ℤ))
    else
      (if j.val < 7 then
      (68719476736:ℤ)
    else
      (if j.val < 8 then
      (4398046511104:ℤ)
    else
      (281474976710656:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (18014398509481984:ℤ)
    else
      (1152921504606846976:ℤ))
    else
      (if j.val < 12 then
      (73786976294838206464:ℤ)
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (256:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (16384:ℤ)
    else
      (1048576:ℤ))
    else
      (if j.val < 17 then
      (67108864:ℤ)
    else
      (if j.val < 18 then
      (4294967296:ℤ)
    else
      (-980995276800:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-62783697715200:ℤ)
    else
      (-4018156653772800:ℤ))
    else
      (if j.val < 22 then
      (-257162025841459200:ℤ)
    else
      (if j.val < 23 then
      (-16458369653853388800:ℤ)
    else
      (-1053335657846616883200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-67413482102183480524800:ℤ)
    else
      (-4314462854539742753587200:ℤ))
    else
      (if j.val < 27 then
      (-276125622690543536229580800:ℤ)
    else
      (if j.val < 28 then
      (-17672039852194786318693171200:ℤ)
    else
      (-1131010550540466324396362956800:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-3923981107200:ℤ)
    else
      (-251134790860800:ℤ))
    else
      (if j.val < 32 then
      (-16072626615091200:ℤ)
    else
      (if j.val < 33 then
      (-1028648103365836800:ℤ)
    else
      (-65833478615413555200:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (962351733103908618240000:ℤ)
    else
      (61590510918650151567360000:ℤ))
    else
      (if j.val < 37 then
      (3941792698793609700311040000:ℤ)
    else
      (if j.val < 38 then
      (252274732722791020819906560000:ℤ)
    else
      (16145582894258625332474019840000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (1033317305232552021278337269760000:ℤ)
    else
      (66132307534883329361813585264640000:ℤ))
    else
      (if j.val < 42 then
      (4232467682232533079156069456936960000:ℤ)
    else
      (270877931662882117065988445243965440000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (17336187626424455492223260495613788160000:ℤ)
    else
      (3849406932415634472960000:ℤ))
    else
      (if j.val < 46 then
      (246362043674600606269440000:ℤ)
    else
      (if j.val < 47 then
      (15767170795174438801244160000:ℤ)
    else
      (1009098930891164083279626240000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-944062504795228558112254328832000000:ℤ)
    else
      (-60420000306894627719184277045248000000:ℤ))
    else
      (if j.val < 51 then
      (-3866880019641256174027793730895872000000:ℤ)
    else
      (if j.val < 52 then
      (-247480321257040395137778798777335808000000:ℤ)
    else
      (-15838740560450585288817843121749491712000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-1013679395868837458484341959791967469568000000:ℤ)
    else
      (-64875481335605597342997885426685918052352000000:ℤ))
    else
      (if j.val < 56 then
      (-4152030805478758229951864667307898755350528000000:ℤ)
    else
      (if j.val < 57 then
      (-265729971550640526716919338707705520342433792000000:ℤ)
    else
      (-3776250019180914232449017315328000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-241680001227578510876737108180992000000:ℤ)
    else
      (-15467520078565024696111174923583488000000:ℤ))
    else
      (if j.val < 61 then
      (926120858208096566684595820784546060697600000000:ℤ)
    else
      (if j.val < 62 then
      (59271734925318180267814132530210947884646400000000:ℤ)
    else
      (3793391035220363537140104481933500664617369600000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (242777026254103266376966686843744042535511654400000000:ℤ)
    else
      (15537729680262609048125867957999618722272745881600000000:ℤ))
    else
      (if j.val < 66 then
      (994414699536806979080055549311975598225455736422400000000:ℤ)
    else
      (if j.val < 67 then
      (63642540770355646661123555155966438286429167131033600000000:ℤ)
    else
      (4073122609302761386311907529981852050331466696386150400000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (3704483432832386266738383283138184242790400000000:ℤ)
    else
      (237086939701272721071256530120843791538585600000000:ℤ))
    else
      (if j.val < 71 then
      (-908520187648105243435884735506658955976391713095680000000000:ℤ)
    else
      (if j.val < 72 then
      (-58145292009478735579896623072426173182489069638123520000000000:ℤ)
    else
      (-3721298688606639077113383876635275083679300456839905280000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (-238163116070824900935256568104657605355475229237753937920000000000:ℤ)
    else
      (-15242439428532793659856420358698086742750414671216252026880000000000:ℤ))
    else
      (if j.val < 76 then
      (-975516123426098794230810902956677551536026538957840129720320000000000:ℤ)
    else
      (if j.val < 77 then
      (-62433031899270322830771897789227363298305698493301768302100480000000000:ℤ)
    else
      (-3634080750592420973743538942026635823905566852382720000000000:ℤ))))))))
def rowRow40 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (256:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (16384:ℤ)
    else
      (1048576:ℤ))
    else
      (if j.val < 17 then
      (67108864:ℤ)
    else
      (if j.val < 18 then
      (4294967296:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-1961990553600:ℤ)
    else
      (-125567395430400:ℤ))
    else
      (if j.val < 32 then
      (-8036313307545600:ℤ)
    else
      (if j.val < 33 then
      (-514324051682918400:ℤ)
    else
      (-32916739307706777600:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (962351733103908618240000:ℤ))
    else
      (if j.val < 46 then
      (61590510918650151567360000:ℤ)
    else
      (if j.val < 47 then
      (3941792698793609700311040000:ℤ)
    else
      (252274732722791020819906560000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (if j.val < 52 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (if j.val < 57 then
      (0:ℤ)
    else
      (-472031252397614279056127164416000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-30210000153447313859592138522624000000:ℤ)
    else
      (-1933440009820628087013896865447936000000:ℤ))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (231530214552024141671148955196136515174400000000:ℤ)
    else
      (14817933731329545066953533132552736971161600000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (if j.val < 77 then
      (0:ℤ)
    else
      (-113565023456013155429485591938332369497048964136960000000000:ℤ))))))))
def rowRow41 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 3 then
      (2048:ℤ)
    else
      (196608:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (16777216:ℤ)
    else
      (1342177280:ℤ))
    else
      (if j.val < 7 then
      (103079215104:ℤ)
    else
      (if j.val < 8 then
      (7696581394432:ℤ)
    else
      (562949953421312:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (40532396646334464:ℤ)
    else
      (2882303761517117440:ℤ))
    else
      (if j.val < 12 then
      (202914184810805067776:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (15695924428800:ℤ)
    else
      (2009078326886400:ℤ))
    else
      (if j.val < 22 then
      (192871519381094400:ℤ)
    else
      (if j.val < 23 then
      (16458369653853388800:ℤ)
    else
      (1316669572308271104000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (101120223153275220787200:ℤ)
    else
      (7550309995444549818777600:ℤ))
    else
      (if j.val < 27 then
      (552251245381087072459161600:ℤ)
    else
      (if j.val < 28 then
      (39762089667438269217059635200:ℤ)
    else
      (2827526376351165810990907392000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (15397627729662537891840000:ℤ))
    else
      (if j.val < 37 then
      (1970896349396804850155520000:ℤ)
    else
      (if j.val < 38 then
      (189206049542093265614929920000:ℤ)
    else
      (16145582894258625332474019840000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (1291646631540690026597921587200000:ℤ)
    else
      (99198461302324994042720377896960000:ℤ))
    else
      (if j.val < 42 then
      (7406818443906932888523121549639680000:ℤ)
    else
      (541755863325764234131976890487930880000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (39006422159455024857502336115131023360000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (0:ℤ)
    else
      (15105000076723656929796069261312000000:ℤ))
    else
      (if j.val < 51 then
      (1933440009820628087013896865447936000000:ℤ)
    else
      (if j.val < 52 then
      (185610240942780296353334099083001856000000:ℤ)
    else
      (15838740560450585288817843121749491712000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (1267099244836046823105427449739959336960000000:ℤ)
    else
      (97313222003408396014496828140028877078528000000:ℤ))
    else
      (if j.val < 56 then
      (7266053909587826902415763167788822821863424000000:ℤ)
    else
      (if j.val < 57 then
      (531459943101281053433838677415411040684867584000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (14817933731329545066953533132552736971161600000000:ℤ)
    else
      (1896695517610181768570052240966750332308684800000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (182082769690577449782725015132808031901633740800000000:ℤ)
    else
      (15537729680262609048125867957999618722272745881600000000:ℤ))
    else
      (if j.val < 66 then
      (1243018374421008723850069436639969497781819670528000000000:ℤ)
    else
      (if j.val < 67 then
      (95463811155533469991685332733949657429643750696550400000000:ℤ)
    else
      (7127964566279832426045838177468241088080066718675763200000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (14536323002369683894974155768106543295622267409530880000000000:ℤ)
    else
      (1860649344303319538556691938317637541839650228419952640000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (178622337053118675701442426078493204016606421928315453440000000000:ℤ)
    else
      (15242439428532793659856420358698086742750414671216252026880000000000:ℤ))
    else
      (if j.val < 76 then
      (1219395154282623492788513628695846939420033173697300162150400000000000:ℤ)
    else
      (if j.val < 77 then
      (93649547848905484246157846683841044947458547739952652453150720000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow42 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (16:ℤ))
    else
      (if j.val < 3 then
      (2048:ℤ)
    else
      (196608:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (16777216:ℤ)
    else
      (1342177280:ℤ))
    else
      (if j.val < 7 then
      (103079215104:ℤ)
    else
      (if j.val < 8 then
      (7696581394432:ℤ)
    else
      (562949953421312:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (40532396646334464:ℤ)
    else
      (2882303761517117440:ℤ))
    else
      (if j.val < 12 then
      (202914184810805067776:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (64:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (8192:ℤ)
    else
      (786432:ℤ))
    else
      (if j.val < 17 then
      (67108864:ℤ)
    else
      (if j.val < 18 then
      (5368709120:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-7847962214400:ℤ)
    else
      (-1004539163443200:ℤ))
    else
      (if j.val < 22 then
      (-96435759690547200:ℤ)
    else
      (if j.val < 23 then
      (-8229184826926694400:ℤ)
    else
      (-658334786154135552000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-50560111576637610393600:ℤ)
    else
      (-3775154997722274909388800:ℤ))
    else
      (if j.val < 27 then
      (-276125622690543536229580800:ℤ)
    else
      (if j.val < 28 then
      (-19881044833719134608529817600:ℤ)
    else
      (-1413763188175582905495453696000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
    else
      (-31391848857600:ℤ))
    else
      (if j.val < 32 then
      (-4018156653772800:ℤ)
    else
      (if j.val < 33 then
      (-385743038762188800:ℤ)
    else
      (-32916739307706777600:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (3849406932415634472960000:ℤ))
    else
      (if j.val < 37 then
      (492724087349201212538880000:ℤ)
    else
      (if j.val < 38 then
      (47301512385523316403732480000:ℤ)
    else
      (4036395723564656333118504960000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (322911657885172506649480396800000:ℤ)
    else
      (24799615325581248510680094474240000:ℤ))
    else
      (if j.val < 42 then
      (1851704610976733222130780387409920000:ℤ)
    else
      (135438965831441058532994222621982720000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (9751605539863756214375584028782755840000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (15397627729662537891840000:ℤ)
    else
      (if j.val < 47 then
      (1970896349396804850155520000:ℤ)
    else
      (189206049542093265614929920000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (0:ℤ)
    else
      (-1888125009590457116224508657664000000:ℤ))
    else
      (if j.val < 51 then
      (-241680001227578510876737108180992000000:ℤ)
    else
      (if j.val < 52 then
      (-23201280117847537044166762385375232000000:ℤ)
    else
      (-1979842570056323161102230390218686464000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-158387405604505852888178431217494917120000000:ℤ)
    else
      (-12164152750426049501812103517503609634816000000:ℤ))
    else
      (if j.val < 56 then
      (-908256738698478362801970395973602852732928000000:ℤ)
    else
      (if j.val < 57 then
      (-66432492887660131679229834676926380085608448000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-7552500038361828464898034630656000000:ℤ)
    else
      (-966720004910314043506948432723968000000:ℤ))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (926120858208096566684595820784546060697600000000:ℤ)
    else
      (118543469850636360535628265060421895769292800000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (11380173105661090611420313445800501993852108800000000:ℤ)
    else
      (971108105016413065507866747374976170142046617600000000:ℤ))
    else
      (if j.val < 66 then
      (77688648401313045240629339789998093611363729408000000000:ℤ)
    else
      (if j.val < 67 then
      (5966488197220841874480333295871853589352734418534400000000:ℤ)
    else
      (445497785392489526627864886091765068005004169917235200000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (3704483432832386266738383283138184242790400000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (-454260093824052621717942367753329477988195856547840000000000:ℤ)
    else
      (-58145292009478735579896623072426173182489069638123520000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (-5581948032909958615670075814952912625518950685259857920000000000:ℤ)
    else
      (-476326232141649801870513136209315210710950458475507875840000000000:ℤ))
    else
      (if j.val < 76 then
      (-38106098571331984149641050896745216856876036678040630067200000000000:ℤ)
    else
      (if j.val < 77 then
      (-2926548370278296382692432708870032654608079616873520389160960000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow43 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (100:ℤ))
    else
      (if j.val < 3 then
      (10000:ℤ)
    else
      (1000000:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (100000000:ℤ)
    else
      (10000000000:ℤ))
    else
      (if j.val < 7 then
      (1000000000000:ℤ)
    else
      (if j.val < 8 then
      (100000000000000:ℤ)
    else
      (10000000000000000:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (1000000000000000000:ℤ)
    else
      (100000000000000000000:ℤ))
    else
      (if j.val < 12 then
      (10000000000000000000000:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (-3923981107200:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-392398110720000:ℤ)
    else
      (-39239811072000000:ℤ))
    else
      (if j.val < 22 then
      (-3923981107200000000:ℤ)
    else
      (if j.val < 23 then
      (-392398110720000000000:ℤ)
    else
      (-39239811072000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-3923981107200000000000000:ℤ)
    else
      (-392398110720000000000000000:ℤ))
    else
      (if j.val < 27 then
      (-39239811072000000000000000000:ℤ)
    else
      (if j.val < 28 then
      (-3923981107200000000000000000000:ℤ)
    else
      (-392398110720000000000000000000000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (15397627729662537891840000:ℤ)
    else
      (1539762772966253789184000000:ℤ))
    else
      (if j.val < 37 then
      (153976277296625378918400000000:ℤ)
    else
      (if j.val < 38 then
      (15397627729662537891840000000000:ℤ)
    else
      (1539762772966253789184000000000000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (153976277296625378918400000000000000:ℤ)
    else
      (15397627729662537891840000000000000000:ℤ))
    else
      (if j.val < 42 then
      (1539762772966253789184000000000000000000:ℤ)
    else
      (153976277296625378918400000000000000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (15397627729662537891840000000000000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-60420000306894627719184277045248000000:ℤ)
    else
      (-6042000030689462771918427704524800000000:ℤ))
    else
      (if j.val < 51 then
      (-604200003068946277191842770452480000000000:ℤ)
    else
      (if j.val < 52 then
      (-60420000306894627719184277045248000000000000:ℤ)
    else
      (-6042000030689462771918427704524800000000000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-604200003068946277191842770452480000000000000000:ℤ)
    else
      (-60420000306894627719184277045248000000000000000000:ℤ))
    else
      (if j.val < 56 then
      (-6042000030689462771918427704524800000000000000000000:ℤ)
    else
      (if j.val < 57 then
      (-604200003068946277191842770452480000000000000000000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 61 then
      (237086939701272721071256530120843791538585600000000:ℤ)
    else
      (if j.val < 62 then
      (23708693970127272107125653012084379153858560000000000:ℤ)
    else
      (2370869397012727210712565301208437915385856000000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (237086939701272721071256530120843791538585600000000000000:ℤ)
    else
      (23708693970127272107125653012084379153858560000000000000000:ℤ))
    else
      (if j.val < 66 then
      (2370869397012727210712565301208437915385856000000000000000000:ℤ)
    else
      (if j.val < 67 then
      (237086939701272721071256530120843791538585600000000000000000000:ℤ)
    else
      (23708693970127272107125653012084379153858560000000000000000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (-930324672151659769278345969158818770919825114209976320000000000:ℤ)
    else
      (if j.val < 72 then
      (-93032467215165976927834596915881877091982511420997632000000000000:ℤ)
    else
      (-9303246721516597692783459691588187709198251142099763200000000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (-930324672151659769278345969158818770919825114209976320000000000000000:ℤ)
    else
      (-93032467215165976927834596915881877091982511420997632000000000000000000:ℤ))
    else
      (if j.val < 76 then
      (-9303246721516597692783459691588187709198251142099763200000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (-930324672151659769278345969158818770919825114209976320000000000000000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow44 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (1:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (100:ℤ)
    else
      (10000:ℤ))
    else
      (if j.val < 22 then
      (1000000:ℤ)
    else
      (if j.val < 23 then
      (100000000:ℤ)
    else
      (10000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (1000000000000:ℤ)
    else
      (100000000000000:ℤ))
    else
      (if j.val < 27 then
      (10000000000000000:ℤ)
    else
      (if j.val < 28 then
      (1000000000000000000:ℤ)
    else
      (100000000000000000000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-7847962214400:ℤ)
    else
      (-784796221440000:ℤ))
    else
      (if j.val < 37 then
      (-78479622144000000:ℤ)
    else
      (if j.val < 38 then
      (-7847962214400000000:ℤ)
    else
      (-784796221440000000000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-78479622144000000000000:ℤ)
    else
      (-7847962214400000000000000:ℤ))
    else
      (if j.val < 42 then
      (-784796221440000000000000000:ℤ)
    else
      (-78479622144000000000000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-7847962214400000000000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (46192883188987613675520000:ℤ)
    else
      (4619288318898761367552000000:ℤ))
    else
      (if j.val < 51 then
      (461928831889876136755200000000:ℤ)
    else
      (if j.val < 52 then
      (46192883188987613675520000000000:ℤ)
    else
      (4619288318898761367552000000000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (461928831889876136755200000000000000:ℤ)
    else
      (46192883188987613675520000000000000000:ℤ))
    else
      (if j.val < 56 then
      (4619288318898761367552000000000000000000:ℤ)
    else
      (if j.val < 57 then
      (461928831889876136755200000000000000000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 61 then
      (-241680001227578510876737108180992000000:ℤ)
    else
      (if j.val < 62 then
      (-24168000122757851087673710818099200000000:ℤ)
    else
      (-2416800012275785108767371081809920000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (-241680001227578510876737108180992000000000000:ℤ)
    else
      (-24168000122757851087673710818099200000000000000:ℤ))
    else
      (if j.val < 66 then
      (-2416800012275785108767371081809920000000000000000:ℤ)
    else
      (if j.val < 67 then
      (-241680001227578510876737108180992000000000000000000:ℤ)
    else
      (-24168000122757851087673710818099200000000000000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (1185434698506363605356282650604218957692928000000000:ℤ)
    else
      (if j.val < 72 then
      (118543469850636360535628265060421895769292800000000000:ℤ)
    else
      (11854346985063636053562826506042189576929280000000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (1185434698506363605356282650604218957692928000000000000000:ℤ)
    else
      (118543469850636360535628265060421895769292800000000000000000:ℤ))
    else
      (if j.val < 76 then
      (11854346985063636053562826506042189576929280000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (1185434698506363605356282650604218957692928000000000000000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow45 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (100:ℤ))
    else
      (if j.val < 3 then
      (10000:ℤ)
    else
      (1000000:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (100000000:ℤ)
    else
      (10000000000:ℤ))
    else
      (if j.val < 7 then
      (1000000000000:ℤ)
    else
      (if j.val < 8 then
      (100000000000000:ℤ)
    else
      (10000000000000000:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (1000000000000000000:ℤ)
    else
      (100000000000000000000:ℤ))
    else
      (if j.val < 12 then
      (10000000000000000000000:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (-7847962214400:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-784796221440000:ℤ)
    else
      (-78479622144000000:ℤ))
    else
      (if j.val < 22 then
      (-7847962214400000000:ℤ)
    else
      (if j.val < 23 then
      (-784796221440000000000:ℤ)
    else
      (-78479622144000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-7847962214400000000000000:ℤ)
    else
      (-784796221440000000000000000:ℤ))
    else
      (if j.val < 27 then
      (-78479622144000000000000000000:ℤ)
    else
      (if j.val < 28 then
      (-7847962214400000000000000000000:ℤ)
    else
      (-784796221440000000000000000000000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (if j.val < 33 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (61590510918650151567360000:ℤ)
    else
      (6159051091865015156736000000:ℤ))
    else
      (if j.val < 37 then
      (615905109186501515673600000000:ℤ)
    else
      (if j.val < 38 then
      (61590510918650151567360000000000:ℤ)
    else
      (6159051091865015156736000000000000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (615905109186501515673600000000000000:ℤ)
    else
      (61590510918650151567360000000000000000:ℤ))
    else
      (if j.val < 42 then
      (6159051091865015156736000000000000000000:ℤ)
    else
      (615905109186501515673600000000000000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (61590510918650151567360000000000000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-483360002455157021753474216361984000000:ℤ)
    else
      (-48336000245515702175347421636198400000000:ℤ))
    else
      (if j.val < 51 then
      (-4833600024551570217534742163619840000000000:ℤ)
    else
      (if j.val < 52 then
      (-483360002455157021753474216361984000000000000:ℤ)
    else
      (-48336000245515702175347421636198400000000000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-4833600024551570217534742163619840000000000000000:ℤ)
    else
      (-483360002455157021753474216361984000000000000000000:ℤ))
    else
      (if j.val < 56 then
      (-48336000245515702175347421636198400000000000000000000:ℤ)
    else
      (if j.val < 57 then
      (-4833600024551570217534742163619840000000000000000000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 61 then
      (3793391035220363537140104481933500664617369600000000:ℤ)
    else
      (if j.val < 62 then
      (379339103522036353714010448193350066461736960000000000:ℤ)
    else
      (37933910352203635371401044819335006646173696000000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (3793391035220363537140104481933500664617369600000000000000:ℤ)
    else
      (379339103522036353714010448193350066461736960000000000000000:ℤ))
    else
      (if j.val < 66 then
      (37933910352203635371401044819335006646173696000000000000000000:ℤ)
    else
      (if j.val < 67 then
      (3793391035220363537140104481933500664617369600000000000000000000:ℤ)
    else
      (379339103522036353714010448193350066461736960000000000000000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (-29770389508853112616907071013082200669434403654719242240000000000:ℤ)
    else
      (if j.val < 72 then
      (-2977038950885311261690707101308220066943440365471924224000000000000:ℤ)
    else
      (-297703895088531126169070710130822006694344036547192422400000000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (-29770389508853112616907071013082200669434403654719242240000000000000000:ℤ)
    else
      (-2977038950885311261690707101308220066943440365471924224000000000000000000:ℤ))
    else
      (if j.val < 76 then
      (-297703895088531126169070710130822006694344036547192422400000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (-29770389508853112616907071013082200669434403654719242240000000000000000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow46 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (100:ℤ))
    else
      (if j.val < 3 then
      (10000:ℤ)
    else
      (1000000:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (100000000:ℤ)
    else
      (10000000000:ℤ))
    else
      (if j.val < 7 then
      (1000000000000:ℤ)
    else
      (if j.val < 8 then
      (100000000000000:ℤ)
    else
      (10000000000000000:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (1000000000000000000:ℤ)
    else
      (100000000000000000000:ℤ))
    else
      (if j.val < 12 then
      (10000000000000000000000:ℤ)
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (400:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (40000:ℤ)
    else
      (4000000:ℤ))
    else
      (if j.val < 17 then
      (400000000:ℤ)
    else
      (if j.val < 18 then
      (40000000000:ℤ)
    else
      (1961990553600:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (196199055360000:ℤ)
    else
      (19619905536000000:ℤ))
    else
      (if j.val < 22 then
      (1961990553600000000:ℤ)
    else
      (if j.val < 23 then
      (196199055360000000000:ℤ)
    else
      (19619905536000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (1961990553600000000000000:ℤ)
    else
      (196199055360000000000000000:ℤ))
    else
      (if j.val < 27 then
      (19619905536000000000000000000:ℤ)
    else
      (if j.val < 28 then
      (1961990553600000000000000000000:ℤ)
    else
      (196199055360000000000000000000000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (7847962214400:ℤ)
    else
      (784796221440000:ℤ))
    else
      (if j.val < 32 then
      (78479622144000000:ℤ)
    else
      (if j.val < 33 then
      (7847962214400000000:ℤ)
    else
      (784796221440000000000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (3849406932415634472960000:ℤ)
    else
      (384940693241563447296000000:ℤ))
    else
      (if j.val < 37 then
      (38494069324156344729600000000:ℤ)
    else
      (if j.val < 38 then
      (3849406932415634472960000000000:ℤ)
    else
      (384940693241563447296000000000000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (38494069324156344729600000000000000:ℤ)
    else
      (3849406932415634472960000000000000000:ℤ))
    else
      (if j.val < 42 then
      (384940693241563447296000000000000000000:ℤ)
    else
      (38494069324156344729600000000000000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (3849406932415634472960000000000000000000000:ℤ)
    else
      (15397627729662537891840000:ℤ))
    else
      (if j.val < 46 then
      (1539762772966253789184000000:ℤ)
    else
      (if j.val < 47 then
      (153976277296625378918400000000:ℤ)
    else
      (15397627729662537891840000000000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (7552500038361828464898034630656000000:ℤ)
    else
      (755250003836182846489803463065600000000:ℤ))
    else
      (if j.val < 51 then
      (75525000383618284648980346306560000000000:ℤ)
    else
      (if j.val < 52 then
      (7552500038361828464898034630656000000000000:ℤ)
    else
      (755250003836182846489803463065600000000000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (75525000383618284648980346306560000000000000000:ℤ)
    else
      (7552500038361828464898034630656000000000000000000:ℤ))
    else
      (if j.val < 56 then
      (755250003836182846489803463065600000000000000000000:ℤ)
    else
      (if j.val < 57 then
      (75525000383618284648980346306560000000000000000000000:ℤ)
    else
      (30210000153447313859592138522624000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (3021000015344731385959213852262400000000:ℤ)
    else
      (302100001534473138595921385226240000000000:ℤ))
    else
      (if j.val < 61 then
      (14817933731329545066953533132552736971161600000000:ℤ)
    else
      (if j.val < 62 then
      (1481793373132954506695353313255273697116160000000000:ℤ)
    else
      (148179337313295450669535331325527369711616000000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (14817933731329545066953533132552736971161600000000000000:ℤ)
    else
      (1481793373132954506695353313255273697116160000000000000000:ℤ))
    else
      (if j.val < 66 then
      (148179337313295450669535331325527369711616000000000000000000:ℤ)
    else
      (if j.val < 67 then
      (14817933731329545066953533132552736971161600000000000000000000:ℤ)
    else
      (1481793373132954506695353313255273697116160000000000000000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (59271734925318180267814132530210947884646400000000:ℤ)
    else
      (5927173492531818026781413253021094788464640000000000:ℤ))
    else
      (if j.val < 71 then
      (29072646004739367789948311536213086591244534819061760000000000:ℤ)
    else
      (if j.val < 72 then
      (2907264600473936778994831153621308659124453481906176000000000000:ℤ)
    else
      (290726460047393677899483115362130865912445348190617600000000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (29072646004739367789948311536213086591244534819061760000000000000000:ℤ)
    else
      (2907264600473936778994831153621308659124453481906176000000000000000000:ℤ))
    else
      (if j.val < 76 then
      (290726460047393677899483115362130865912445348190617600000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (29072646004739367789948311536213086591244534819061760000000000000000000000:ℤ)
    else
      (116290584018957471159793246144852346364978139276247040000000000:ℤ))))))))
def rowRow47 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (if j.val < 18 then
      (0:ℤ)
    else
      (1:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (100:ℤ)
    else
      (10000:ℤ))
    else
      (if j.val < 22 then
      (1000000:ℤ)
    else
      (if j.val < 23 then
      (100000000:ℤ)
    else
      (10000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (1000000000000:ℤ)
    else
      (100000000000000:ℤ))
    else
      (if j.val < 27 then
      (10000000000000000:ℤ)
    else
      (if j.val < 28 then
      (1000000000000000000:ℤ)
    else
      (100000000000000000000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (4:ℤ)
    else
      (400:ℤ))
    else
      (if j.val < 32 then
      (40000:ℤ)
    else
      (if j.val < 33 then
      (4000000:ℤ)
    else
      (400000000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (3923981107200:ℤ)
    else
      (392398110720000:ℤ))
    else
      (if j.val < 37 then
      (39239811072000000:ℤ)
    else
      (if j.val < 38 then
      (3923981107200000000:ℤ)
    else
      (392398110720000000000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (39239811072000000000000:ℤ)
    else
      (3923981107200000000000000:ℤ))
    else
      (if j.val < 42 then
      (392398110720000000000000000:ℤ)
    else
      (39239811072000000000000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (3923981107200000000000000000000:ℤ)
    else
      (15695924428800:ℤ))
    else
      (if j.val < 46 then
      (1569592442880000:ℤ)
    else
      (if j.val < 47 then
      (156959244288000000:ℤ)
    else
      (15695924428800000000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (11548220797246903418880000:ℤ)
    else
      (1154822079724690341888000000:ℤ))
    else
      (if j.val < 51 then
      (115482207972469034188800000000:ℤ)
    else
      (if j.val < 52 then
      (11548220797246903418880000000000:ℤ)
    else
      (1154822079724690341888000000000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (115482207972469034188800000000000000:ℤ)
    else
      (11548220797246903418880000000000000000:ℤ))
    else
      (if j.val < 56 then
      (1154822079724690341888000000000000000000:ℤ)
    else
      (if j.val < 57 then
      (115482207972469034188800000000000000000000:ℤ)
    else
      (46192883188987613675520000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (4619288318898761367552000000:ℤ)
    else
      (461928831889876136755200000000:ℤ))
    else
      (if j.val < 61 then
      (30210000153447313859592138522624000000:ℤ)
    else
      (if j.val < 62 then
      (3021000015344731385959213852262400000000:ℤ)
    else
      (302100001534473138595921385226240000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (30210000153447313859592138522624000000000000:ℤ)
    else
      (3021000015344731385959213852262400000000000000:ℤ))
    else
      (if j.val < 66 then
      (302100001534473138595921385226240000000000000000:ℤ)
    else
      (if j.val < 67 then
      (30210000153447313859592138522624000000000000000000:ℤ)
    else
      (3021000015344731385959213852262400000000000000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (120840000613789255438368554090496000000:ℤ)
    else
      (12084000061378925543836855409049600000000:ℤ))
    else
      (if j.val < 71 then
      (74089668656647725334767665662763684855808000000000:ℤ)
    else
      (if j.val < 72 then
      (7408966865664772533476766566276368485580800000000000:ℤ)
    else
      (740896686566477253347676656627636848558080000000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (74089668656647725334767665662763684855808000000000000000:ℤ)
    else
      (7408966865664772533476766566276368485580800000000000000000:ℤ))
    else
      (if j.val < 76 then
      (740896686566477253347676656627636848558080000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (74089668656647725334767665662763684855808000000000000000000000:ℤ)
    else
      (296358674626590901339070662651054739423232000000000:ℤ))))))))
def rowRow48 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (100:ℤ))
    else
      (if j.val < 3 then
      (10000:ℤ)
    else
      (1000000:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (100000000:ℤ)
    else
      (10000000000:ℤ))
    else
      (if j.val < 7 then
      (1000000000000:ℤ)
    else
      (if j.val < 8 then
      (100000000000000:ℤ)
    else
      (10000000000000000:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (1000000000000000000:ℤ)
    else
      (100000000000000000000:ℤ))
    else
      (if j.val < 12 then
      (10000000000000000000000:ℤ)
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (400:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (40000:ℤ)
    else
      (4000000:ℤ))
    else
      (if j.val < 17 then
      (400000000:ℤ)
    else
      (if j.val < 18 then
      (40000000000:ℤ)
    else
      (3923981107200:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (392398110720000:ℤ)
    else
      (39239811072000000:ℤ))
    else
      (if j.val < 22 then
      (3923981107200000000:ℤ)
    else
      (if j.val < 23 then
      (392398110720000000000:ℤ)
    else
      (39239811072000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (3923981107200000000000000:ℤ)
    else
      (392398110720000000000000000:ℤ))
    else
      (if j.val < 27 then
      (39239811072000000000000000000:ℤ)
    else
      (if j.val < 28 then
      (3923981107200000000000000000000:ℤ)
    else
      (392398110720000000000000000000000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (15695924428800:ℤ)
    else
      (1569592442880000:ℤ))
    else
      (if j.val < 32 then
      (156959244288000000:ℤ)
    else
      (if j.val < 33 then
      (15695924428800000000:ℤ)
    else
      (1569592442880000000000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (15397627729662537891840000:ℤ)
    else
      (1539762772966253789184000000:ℤ))
    else
      (if j.val < 37 then
      (153976277296625378918400000000:ℤ)
    else
      (if j.val < 38 then
      (15397627729662537891840000000000:ℤ)
    else
      (1539762772966253789184000000000000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (153976277296625378918400000000000000:ℤ)
    else
      (15397627729662537891840000000000000000:ℤ))
    else
      (if j.val < 42 then
      (1539762772966253789184000000000000000000:ℤ)
    else
      (153976277296625378918400000000000000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (15397627729662537891840000000000000000000000:ℤ)
    else
      (61590510918650151567360000:ℤ))
    else
      (if j.val < 46 then
      (6159051091865015156736000000:ℤ)
    else
      (if j.val < 47 then
      (615905109186501515673600000000:ℤ)
    else
      (61590510918650151567360000000000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (60420000306894627719184277045248000000:ℤ)
    else
      (6042000030689462771918427704524800000000:ℤ))
    else
      (if j.val < 51 then
      (604200003068946277191842770452480000000000:ℤ)
    else
      (if j.val < 52 then
      (60420000306894627719184277045248000000000000:ℤ)
    else
      (6042000030689462771918427704524800000000000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (604200003068946277191842770452480000000000000000:ℤ)
    else
      (60420000306894627719184277045248000000000000000000:ℤ))
    else
      (if j.val < 56 then
      (6042000030689462771918427704524800000000000000000000:ℤ)
    else
      (if j.val < 57 then
      (604200003068946277191842770452480000000000000000000000:ℤ)
    else
      (241680001227578510876737108180992000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (24168000122757851087673710818099200000000:ℤ)
    else
      (2416800012275785108767371081809920000000000:ℤ))
    else
      (if j.val < 61 then
      (237086939701272721071256530120843791538585600000000:ℤ)
    else
      (if j.val < 62 then
      (23708693970127272107125653012084379153858560000000000:ℤ)
    else
      (2370869397012727210712565301208437915385856000000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (237086939701272721071256530120843791538585600000000000000:ℤ)
    else
      (23708693970127272107125653012084379153858560000000000000000:ℤ))
    else
      (if j.val < 66 then
      (2370869397012727210712565301208437915385856000000000000000000:ℤ)
    else
      (if j.val < 67 then
      (237086939701272721071256530120843791538585600000000000000000000:ℤ)
    else
      (23708693970127272107125653012084379153858560000000000000000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (948347758805090884285026120483375166154342400000000:ℤ)
    else
      (94834775880509088428502612048337516615434240000000000:ℤ))
    else
      (if j.val < 71 then
      (930324672151659769278345969158818770919825114209976320000000000:ℤ)
    else
      (if j.val < 72 then
      (93032467215165976927834596915881877091982511420997632000000000000:ℤ)
    else
      (9303246721516597692783459691588187709198251142099763200000000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (930324672151659769278345969158818770919825114209976320000000000000000:ℤ)
    else
      (93032467215165976927834596915881877091982511420997632000000000000000000:ℤ))
    else
      (if j.val < 76 then
      (9303246721516597692783459691588187709198251142099763200000000000000000000:ℤ)
    else
      (if j.val < 77 then
      (930324672151659769278345969158818770919825114209976320000000000000000000000:ℤ)
    else
      (3721298688606639077113383876635275083679300456839905280000000000:ℤ))))))))
def rowRow49 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 3 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 7 then
      (0:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (if j.val < 13 then
      (4:ℤ)
    else
      (400:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (40000:ℤ)
    else
      (4000000:ℤ))
    else
      (if j.val < 17 then
      (400000000:ℤ)
    else
      (if j.val < 18 then
      (40000000000:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (if j.val < 28 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (7847962214400:ℤ)
    else
      (784796221440000:ℤ))
    else
      (if j.val < 32 then
      (78479622144000000:ℤ)
    else
      (if j.val < 33 then
      (7847962214400000000:ℤ)
    else
      (784796221440000000000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 37 then
      (0:ℤ)
    else
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (15397627729662537891840000:ℤ))
    else
      (if j.val < 46 then
      (1539762772966253789184000000:ℤ)
    else
      (if j.val < 47 then
      (153976277296625378918400000000:ℤ)
    else
      (15397627729662537891840000000000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (if j.val < 52 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 56 then
      (0:ℤ)
    else
      (if j.val < 57 then
      (0:ℤ)
    else
      (30210000153447313859592138522624000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (3021000015344731385959213852262400000000:ℤ)
    else
      (302100001534473138595921385226240000000000:ℤ))
    else
      (if j.val < 61 then
      (0:ℤ)
    else
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 66 then
      (0:ℤ)
    else
      (if j.val < 67 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (59271734925318180267814132530210947884646400000000:ℤ)
    else
      (5927173492531818026781413253021094788464640000000000:ℤ))
    else
      (if j.val < 71 then
      (0:ℤ)
    else
      (if j.val < 72 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 76 then
      (0:ℤ)
    else
      (if j.val < 77 then
      (0:ℤ)
    else
      (116290584018957471159793246144852346364978139276247040000000000:ℤ))))))))
end
end Conjectures.Erdos.P931.IntegerK15L3D6
