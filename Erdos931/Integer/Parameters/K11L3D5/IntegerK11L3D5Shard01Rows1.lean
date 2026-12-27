module
public import Erdos931.Integer.Parameters.K11L3D5.IntegerK11L3D5Shard00Rows0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK11L3D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def rowRow25 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (36:ℤ)
    else
      (1296:ℤ)))
    else
      (if j.val < 4 then
      (46656:ℤ)
    else
      (if j.val < 5 then
      (1679616:ℤ)
    else
      (60466176:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (2176782336:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (-20643840:ℤ)
    else
      (-743178240:ℤ))
    else
      (if j.val < 12 then
      (-26754416640:ℤ)
    else
      (-963158999040:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (-34673723965440:ℤ)
    else
      (if j.val < 15 then
      (-1248254062755840:ℤ)
    else
      (-44937146259210240:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (426168129945600:ℤ)
    else
      (15342052678041600:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (552313896409497600:ℤ)
    else
      (if j.val < 22 then
      (19883300270741913600:ℤ)
    else
      (715798809746708889600:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (25768757150881520025600:ℤ)
    else
      (927675257431734720921600:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (-8797746687696175104000:ℤ)
    else
      (if j.val < 29 then
      (-316718880757062303744000:ℤ)
    else
      (-11401879707254242934784000:ℤ)))
    else
      (if j.val < 31 then
      (-410467669461152745652224000:ℤ)
    else
      (if j.val < 32 then
      (-14776836100601498843480064000:ℤ)
    else
      (-531966099621653958365282304000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (-19150779586379542501150162944000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (181619274981329807458959360000:ℤ)
    else
      (6538293899327873068522536960000:ℤ))
    else
      (if j.val < 39 then
      (235378580375803430466811330560000:ℤ)
    else
      (8473628893528923496805207900160000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (305050640167041245884987484405760000:ℤ)
    else
      (if j.val < 42 then
      (10981823046013484851859549438607360000:ℤ)
    else
      (395345629656485454666943779789864960000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (-3749319253630575532413563594342400000:ℤ)
    else
      (-134975493130700719166888289396326400000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (-4859117752705225890007978418267750400000:ℤ)
    else
      (if j.val < 49 then
      (-174928239097388132040287223057639014400000:ℤ)
    else
      (-6297416607505972753450340030075004518400000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (-226706997870215019124212241082700162662400000:ℤ)
    else
      (-8161451923327740688471640678977205855846400000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow26 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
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
      (if j.val < 11 then
      (if j.val < 10 then
      (1:ℤ)
    else
      (36:ℤ))
    else
      (if j.val < 12 then
      (1296:ℤ)
    else
      (46656:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (1679616:ℤ)
    else
      (if j.val < 15 then
      (60466176:ℤ)
    else
      (2176782336:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (-41287680:ℤ)
    else
      (-1486356480:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (-53508833280:ℤ)
    else
      (if j.val < 22 then
      (-1926317998080:ℤ)
    else
      (-69347447930880:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (-2496508125511680:ℤ)
    else
      (-89874292518420480:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (1278504389836800:ℤ)
    else
      (if j.val < 29 then
      (46026158034124800:ℤ)
    else
      (1656941689228492800:ℤ)))
    else
      (if j.val < 31 then
      (59649900812225740800:ℤ)
    else
      (if j.val < 32 then
      (2147396429240126668800:ℤ)
    else
      (77306271452644560076800:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (2783025772295204162764800:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (-35190986750784700416000:ℤ)
    else
      (-1266875523028249214976000:ℤ))
    else
      (if j.val < 39 then
      (-45607518829016971739136000:ℤ)
    else
      (-1641870677844610982608896000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (-59107344402405995373920256000:ℤ)
    else
      (if j.val < 42 then
      (-2127864398486615833461129216000:ℤ)
    else
      (-76603118345518170004600651776000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (908096374906649037294796800000:ℤ)
    else
      (32691469496639365342612684800000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (1176892901879017152334056652800000:ℤ)
    else
      (if j.val < 49 then
      (42368144467644617484026039500800000:ℤ)
    else
      (1525253200835206229424937422028800000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (54909115230067424259297747193036800000:ℤ)
    else
      (1976728148282427273334718898949324800000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow27 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (36:ℤ)
    else
      (1296:ℤ)))
    else
      (if j.val < 4 then
      (46656:ℤ)
    else
      (if j.val < 5 then
      (1679616:ℤ)
    else
      (60466176:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (2176782336:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (-41287680:ℤ)
    else
      (-1486356480:ℤ))
    else
      (if j.val < 12 then
      (-53508833280:ℤ)
    else
      (-1926317998080:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (-69347447930880:ℤ)
    else
      (if j.val < 15 then
      (-2496508125511680:ℤ)
    else
      (-89874292518420480:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (1704672519782400:ℤ)
    else
      (61368210712166400:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (2209255585637990400:ℤ)
    else
      (if j.val < 22 then
      (79533201082967654400:ℤ)
    else
      (2863195238986835558400:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (103075028603526080102400:ℤ)
    else
      (3710701029726938883686400:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (-70381973501569400832000:ℤ)
    else
      (if j.val < 29 then
      (-2533751046056498429952000:ℤ)
    else
      (-91215037658033943478272000:ℤ)))
    else
      (if j.val < 31 then
      (-3283741355689221965217792000:ℤ)
    else
      (if j.val < 32 then
      (-118214688804811990747840512000:ℤ)
    else
      (-4255728796973231666922258432000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (-153206236691036340009201303552000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (2905908399701276919343349760000:ℤ)
    else
      (104612702389245969096360591360000:ℤ))
    else
      (if j.val < 39 then
      (3766057286012854887468981288960000:ℤ)
    else
      (135578062296462775948883326402560000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (4880810242672659934159799750492160000:ℤ)
    else
      (if j.val < 42 then
      (175709168736215757629752791017717760000:ℤ)
    else
      (6325530074503767274671100476637839360000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (-119978216116178417037234035018956800000:ℤ)
    else
      (-4319215780182423013340425260682444800000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (-155491768086567228480255309384568012800000:ℤ)
    else
      (if j.val < 49 then
      (-5597703651116420225289191137844448460800000:ℤ)
    else
      (-201517331440191128110410880962400144588800000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (-7254623931846880611974791714646405205196800000:ℤ)
    else
      (-261166461546487702031092501727270587387084800000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow28 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (36:ℤ)
    else
      (1296:ℤ)))
    else
      (if j.val < 4 then
      (46656:ℤ)
    else
      (if j.val < 5 then
      (1679616:ℤ)
    else
      (60466176:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (2176782336:ℤ)
    else
      (if j.val < 8 then
      (4:ℤ)
    else
      (144:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (10321920:ℤ)
    else
      (371589120:ℤ))
    else
      (if j.val < 12 then
      (13377208320:ℤ)
    else
      (481579499520:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (17336861982720:ℤ)
    else
      (if j.val < 15 then
      (624127031377920:ℤ)
    else
      (22468573129605120:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (41287680:ℤ)
    else
      (1486356480:ℤ))
    else
      (if j.val < 19 then
      (106542032486400:ℤ)
    else
      (3835513169510400:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (138078474102374400:ℤ)
    else
      (if j.val < 22 then
      (4970825067685478400:ℤ)
    else
      (178949702436677222400:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (6442189287720380006400:ℤ)
    else
      (231918814357933680230400:ℤ))
    else
      (if j.val < 26 then
      (426168129945600:ℤ)
    else
      (15342052678041600:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (1099718335962021888000:ℤ)
    else
      (if j.val < 29 then
      (39589860094632787968000:ℤ)
    else
      (1425234963406780366848000:ℤ)))
    else
      (if j.val < 31 then
      (51308458682644093206528000:ℤ)
    else
      (if j.val < 32 then
      (1847104512575187355435008000:ℤ)
    else
      (66495762452706744795660288000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (2393847448297442812643770368000:ℤ)
    else
      (if j.val < 35 then
      (4398873343848087552000:ℤ)
    else
      (158359440378531151872000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (11351204686333112966184960000:ℤ)
    else
      (408643368707992066782658560000:ℤ))
    else
      (if j.val < 39 then
      (14711161273487714404175708160000:ℤ)
    else
      (529601805845557718550325493760000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (19065665010440077867811717775360000:ℤ)
    else
      (if j.val < 42 then
      (686363940375842803241221839912960000:ℤ)
    else
      (24709101853530340916683986236866560000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (45404818745332451864739840000:ℤ)
    else
      (1634573474831968267130634240000:ℤ))
    else
      (if j.val < 46 then
      (117166226675955485387923862323200000:ℤ)
    else
      (4217984160334397473965259043635200000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (151847429772038309062749325570867200000:ℤ)
    else
      (if j.val < 49 then
      (5466507471793379126258975720551219200000:ℤ)
    else
      (196794268984561648545323125939843891200000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (7084593683444219347631632533834380083200000:ℤ)
    else
      (255045372603991896514738771218037682995200000:ℤ))
    else
      (if j.val < 53 then
      (468664906703821941551695449292800000:ℤ)
    else
      (16871936641337589895861036174540800000:ℤ)))))))
def rowRow29 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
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
      (if j.val < 11 then
      (if j.val < 10 then
      (1:ℤ)
    else
      (36:ℤ))
    else
      (if j.val < 12 then
      (1296:ℤ)
    else
      (46656:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (1679616:ℤ)
    else
      (if j.val < 15 then
      (60466176:ℤ)
    else
      (2176782336:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (4:ℤ)
    else
      (144:ℤ))
    else
      (if j.val < 19 then
      (20643840:ℤ)
    else
      (743178240:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (26754416640:ℤ)
    else
      (if j.val < 22 then
      (963158999040:ℤ)
    else
      (34673723965440:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (1248254062755840:ℤ)
    else
      (44937146259210240:ℤ))
    else
      (if j.val < 26 then
      (82575360:ℤ)
    else
      (2972712960:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (319626097459200:ℤ)
    else
      (if j.val < 29 then
      (11506539508531200:ℤ)
    else
      (414235422307123200:ℤ)))
    else
      (if j.val < 31 then
      (14912475203056435200:ℤ)
    else
      (if j.val < 32 then
      (536849107310031667200:ℤ)
    else
      (19326567863161140019200:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (695756443073801040691200:ℤ)
    else
      (if j.val < 35 then
      (1278504389836800:ℤ)
    else
      (46026158034124800:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (4398873343848087552000:ℤ)
    else
      (158359440378531151872000:ℤ))
    else
      (if j.val < 39 then
      (5700939853627121467392000:ℤ)
    else
      (205233834730576372826112000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (7388418050300749421740032000:ℤ)
    else
      (if j.val < 42 then
      (265983049810826979182641152000:ℤ)
    else
      (9575389793189771250575081472000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (17595493375392350208000:ℤ)
    else
      (633437761514124607488000:ℤ))
    else
      (if j.val < 46 then
      (56756023431665564830924800000:ℤ)
    else
      (2043216843539960333913292800000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (73555806367438572020878540800000:ℤ)
    else
      (if j.val < 49 then
      (2648009029227788592751627468800000:ℤ)
    else
      (95328325052200389339058588876800000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (3431819701879214016206109199564800000:ℤ)
    else
      (123545509267651704583419931184332800000:ℤ))
    else
      (if j.val < 53 then
      (227024093726662259323699200000:ℤ)
    else
      (8172867374159841335653171200000:ℤ)))))))
def rowRow30 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (36:ℤ)
    else
      (1296:ℤ)))
    else
      (if j.val < 4 then
      (46656:ℤ)
    else
      (if j.val < 5 then
      (1679616:ℤ)
    else
      (60466176:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (2176782336:ℤ)
    else
      (if j.val < 8 then
      (4:ℤ)
    else
      (144:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (20643840:ℤ)
    else
      (743178240:ℤ))
    else
      (if j.val < 12 then
      (26754416640:ℤ)
    else
      (963158999040:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (34673723965440:ℤ)
    else
      (if j.val < 15 then
      (1248254062755840:ℤ)
    else
      (44937146259210240:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (82575360:ℤ)
    else
      (2972712960:ℤ))
    else
      (if j.val < 19 then
      (426168129945600:ℤ)
    else
      (15342052678041600:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (552313896409497600:ℤ)
    else
      (if j.val < 22 then
      (19883300270741913600:ℤ)
    else
      (715798809746708889600:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (25768757150881520025600:ℤ)
    else
      (927675257431734720921600:ℤ))
    else
      (if j.val < 26 then
      (1704672519782400:ℤ)
    else
      (61368210712166400:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (8797746687696175104000:ℤ)
    else
      (if j.val < 29 then
      (316718880757062303744000:ℤ)
    else
      (11401879707254242934784000:ℤ)))
    else
      (if j.val < 31 then
      (410467669461152745652224000:ℤ)
    else
      (if j.val < 32 then
      (14776836100601498843480064000:ℤ)
    else
      (531966099621653958365282304000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (19150779586379542501150162944000:ℤ)
    else
      (if j.val < 35 then
      (35190986750784700416000:ℤ)
    else
      (1266875523028249214976000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (181619274981329807458959360000:ℤ)
    else
      (6538293899327873068522536960000:ℤ))
    else
      (if j.val < 39 then
      (235378580375803430466811330560000:ℤ)
    else
      (8473628893528923496805207900160000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (305050640167041245884987484405760000:ℤ)
    else
      (if j.val < 42 then
      (10981823046013484851859549438607360000:ℤ)
    else
      (395345629656485454666943779789864960000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (726477099925319229835837440000:ℤ)
    else
      (26153175597311492274090147840000:ℤ))
    else
      (if j.val < 46 then
      (3749319253630575532413563594342400000:ℤ)
    else
      (134975493130700719166888289396326400000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (4859117752705225890007978418267750400000:ℤ)
    else
      (if j.val < 49 then
      (174928239097388132040287223057639014400000:ℤ)
    else
      (6297416607505972753450340030075004518400000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (226706997870215019124212241082700162662400000:ℤ)
    else
      (8161451923327740688471640678977205855846400000:ℤ))
    else
      (if j.val < 53 then
      (14997277014522302129654254377369600000:ℤ)
    else
      (539901972522802876667553157585305600000:ℤ)))))))
def rowRow31 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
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
      (4:ℤ)
    else
      (144:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (0:ℤ)
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (41287680:ℤ)
    else
      (1486356480:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (426168129945600:ℤ)
    else
      (15342052678041600:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (4398873343848087552000:ℤ)
    else
      (158359440378531151872000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 39 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (0:ℤ)
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (45404818745332451864739840000:ℤ)
    else
      (1634573474831968267130634240000:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (if j.val < 49 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 53 then
      (468664906703821941551695449292800000:ℤ)
    else
      (16871936641337589895861036174540800000:ℤ)))))))
def rowRow32 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (12:ℤ)
    else
      (864:ℤ)))
    else
      (if j.val < 4 then
      (46656:ℤ)
    else
      (if j.val < 5 then
      (2239488:ℤ)
    else
      (100776960:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (4353564672:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (-247726080:ℤ))
    else
      (if j.val < 12 then
      (-17836277760:ℤ)
    else
      (-963158999040:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (-46231631953920:ℤ)
    else
      (if j.val < 15 then
      (-2080423437926400:ℤ)
    else
      (-89874292518420480:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (5114017559347200:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (368209264272998400:ℤ)
    else
      (if j.val < 22 then
      (19883300270741913600:ℤ)
    else
      (954398412995611852800:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (42947928584802533376000:ℤ)
    else
      (1855350514863469441843200:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (-105572960252354101248000:ℤ)
    else
      (-7601253138169495289856000:ℤ)))
    else
      (if j.val < 31 then
      (-410467669461152745652224000:ℤ)
    else
      (if j.val < 32 then
      (-19702448134135331791306752000:ℤ)
    else
      (-886610166036089930608803840000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (-38301559172759085002300325888000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (2179431299775957689507512320000:ℤ))
    else
      (if j.val < 39 then
      (156919053583868953644540887040000:ℤ)
    else
      (8473628893528923496805207900160000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (406734186889388327846649979207680000:ℤ)
    else
      (if j.val < 42 then
      (18303038410022474753099249064345600000:ℤ)
    else
      (790691259312970909333887559579729920000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (-44991831043566906388962763132108800000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (-3239411835136817260005318945511833600000:ℤ)
    else
      (if j.val < 49 then
      (-174928239097388132040287223057639014400000:ℤ)
    else
      (-8396555476674630337933786706766672691200000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (-377844996450358365207020401804500271104000000:ℤ)
    else
      (-16322903846655481376943281357954411711692800000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow33 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (12:ℤ)
    else
      (864:ℤ)))
    else
      (if j.val < 4 then
      (46656:ℤ)
    else
      (if j.val < 5 then
      (2239488:ℤ)
    else
      (100776960:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (4353564672:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (48:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (123863040:ℤ))
    else
      (if j.val < 12 then
      (8918138880:ℤ)
    else
      (481579499520:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (23115815976960:ℤ)
    else
      (if j.val < 15 then
      (1040211718963200:ℤ)
    else
      (44937146259210240:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (495452160:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (1278504389836800:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (92052316068249600:ℤ)
    else
      (if j.val < 22 then
      (4970825067685478400:ℤ)
    else
      (238599603248902963200:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (10736982146200633344000:ℤ)
    else
      (463837628715867360460800:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (5114017559347200:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (13196620031544262656000:ℤ)
    else
      (950156642271186911232000:ℤ)))
    else
      (if j.val < 31 then
      (51308458682644093206528000:ℤ)
    else
      (if j.val < 32 then
      (2462806016766916473913344000:ℤ)
    else
      (110826270754511241326100480000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (4787694896594885625287540736000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (52786480126177050624000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (136214456235997355594219520000:ℤ))
    else
      (if j.val < 39 then
      (9807440848991809602783805440000:ℤ)
    else
      (529601805845557718550325493760000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (25420886680586770490415623700480000:ℤ)
    else
      (if j.val < 42 then
      (1143939900626404672068703066521600000:ℤ)
    else
      (49418203707060681833367972473733120000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (544857824943989422376878080000:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (1405994720111465824655086347878400000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (101231619848025539375166217047244800000:ℤ)
    else
      (if j.val < 49 then
      (5466507471793379126258975720551219200000:ℤ)
    else
      (262392358646082198060430834586458521600000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (11807656139073698912719387556390633472000000:ℤ)
    else
      (510090745207983793029477542436075365990400000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (5623978880445863298620345391513600000:ℤ)))))))
def rowRow34 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (64:ℤ)
    else
      (4096:ℤ)))
    else
      (if j.val < 4 then
      (262144:ℤ)
    else
      (if j.val < 5 then
      (16777216:ℤ)
    else
      (1073741824:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (68719476736:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (92897280:ℤ)
    else
      (5945425920:ℤ))
    else
      (if j.val < 12 then
      (380507258880:ℤ)
    else
      (24352464568320:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (1558557732372480:ℤ)
    else
      (if j.val < 15 then
      (99747694871838720:ℤ)
    else
      (6383852471797678080:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (8629904631398400:ℤ)
    else
      (552313896409497600:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (35348089370207846400:ℤ)
    else
      (if j.val < 22 then
      (2262277719693302169600:ℤ)
    else
      (144785774060371338854400:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (9266289539863765686681600:ℤ)
    else
      (593042530551281003947622400:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (801694666916313956352000:ℤ)
    else
      (if j.val < 29 then
      (51308458682644093206528000:ℤ)
    else
      (3283741355689221965217792000:ℤ)))
    else
      (if j.val < 31 then
      (210159446764110205773938688000:ℤ)
    else
      (if j.val < 32 then
      (13450204592903053169532076032000:ℤ)
    else
      (860813093945795402850052866048000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (55092038012530905782403383427072000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (74475253947031554171139522560000:ℤ)
    else
      (4766416252610019466952929443840000:ℤ))
    else
      (if j.val < 39 then
      (305050640167041245884987484405760000:ℤ)
    else
      (19523240970690639736639199001968640000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (1249487422124200943144908736125992960000:ℤ)
    else
      (if j.val < 42 then
      (79967195015948860361274159112063549440000:ℤ)
    else
      (5117900481020727063121546183172067164160000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (6918548518988495456671516146322636800000:ℤ)
    else
      (442787105215263709226977033364648755200000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (28338374733776877390526530135337520332800000:ℤ)
    else
      (if j.val < 49 then
      (1813655982961720152993697928661601301299200000:ℤ)
    else
      (116073982909550089791596667434342483283148800000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (7428734906211205746662186715797918930121523200000:ℤ)
    else
      (475439033997517167786379949811066811527777484800000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow35 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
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
      (if j.val < 11 then
      (if j.val < 10 then
      (1:ℤ)
    else
      (64:ℤ))
    else
      (if j.val < 12 then
      (4096:ℤ)
    else
      (262144:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (16777216:ℤ)
    else
      (if j.val < 15 then
      (1073741824:ℤ)
    else
      (68719476736:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (185794560:ℤ)
    else
      (11890851840:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (761014517760:ℤ)
    else
      (if j.val < 22 then
      (48704929136640:ℤ)
    else
      (3117115464744960:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (199495389743677440:ℤ)
    else
      (12767704943595356160:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (25889713894195200:ℤ)
    else
      (if j.val < 29 then
      (1656941689228492800:ℤ)
    else
      (106044268110623539200:ℤ)))
    else
      (if j.val < 31 then
      (6786833159079906508800:ℤ)
    else
      (if j.val < 32 then
      (434357322181114016563200:ℤ)
    else
      (27798868619591297060044800:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (1779127591653843011842867200:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (3206778667665255825408000:ℤ)
    else
      (205233834730576372826112000:ℤ))
    else
      (if j.val < 39 then
      (13134965422756887860871168000:ℤ)
    else
      (840637787056440823095754752000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (53800818371612212678128304128000:ℤ)
    else
      (if j.val < 42 then
      (3443252375783181611400211464192000:ℤ)
    else
      (220368152050123623129613533708288000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (372376269735157770855697612800000:ℤ)
    else
      (23832081263050097334764647219200000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (1525253200835206229424937422028800000:ℤ)
    else
      (if j.val < 49 then
      (97616204853453198683195995009843200000:ℤ)
    else
      (6247437110621004715724543680629964800000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (399835975079744301806370795560317747200000:ℤ)
    else
      (25589502405103635315607730915860335820800000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow36 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (64:ℤ)
    else
      (4096:ℤ)))
    else
      (if j.val < 4 then
      (262144:ℤ)
    else
      (if j.val < 5 then
      (16777216:ℤ)
    else
      (1073741824:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (68719476736:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (185794560:ℤ)
    else
      (11890851840:ℤ))
    else
      (if j.val < 12 then
      (761014517760:ℤ)
    else
      (48704929136640:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (3117115464744960:ℤ)
    else
      (if j.val < 15 then
      (199495389743677440:ℤ)
    else
      (12767704943595356160:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (34519618525593600:ℤ)
    else
      (2209255585637990400:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (141392357480831385600:ℤ)
    else
      (if j.val < 22 then
      (9049110878773208678400:ℤ)
    else
      (579143096241485355417600:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (37065158159455062746726400:ℤ)
    else
      (2372170122205124015790489600:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (6413557335330511650816000:ℤ)
    else
      (if j.val < 29 then
      (410467669461152745652224000:ℤ)
    else
      (26269930845513775721742336000:ℤ)))
    else
      (if j.val < 31 then
      (1681275574112881646191509504000:ℤ)
    else
      (if j.val < 32 then
      (107601636743224425356256608256000:ℤ)
    else
      (6886504751566363222800422928384000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (440736304100247246259227067416576000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (1191604063152504866738232360960000:ℤ)
    else
      (76262660041760311471246871101440000:ℤ))
    else
      (if j.val < 39 then
      (4880810242672659934159799750492160000:ℤ)
    else
      (312371855531050235786227184031498240000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (19991798753987215090318539778015887360000:ℤ)
    else
      (if j.val < 42 then
      (1279475120255181765780386545793016791040000:ℤ)
    else
      (81886407696331633009944738930753074626560000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (221393552607631854613488516682324377600000:ℤ)
    else
      (14169187366888438695263265067668760166400000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (906827991480860076496848964330800650649600000:ℤ)
    else
      (if j.val < 49 then
      (58036991454775044895798333717171241641574400000:ℤ)
    else
      (3714367453105602873331093357898959465060761600000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (237719516998758583893189974905533405763888742400000:ℤ)
    else
      (15214049087920549369164158393954137968888879513600000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow37 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (64:ℤ)
    else
      (4096:ℤ)))
    else
      (if j.val < 4 then
      (262144:ℤ)
    else
      (if j.val < 5 then
      (16777216:ℤ)
    else
      (1073741824:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (68719476736:ℤ)
    else
      (if j.val < 8 then
      (4:ℤ)
    else
      (256:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (-46448640:ℤ)
    else
      (-2972712960:ℤ))
    else
      (if j.val < 12 then
      (-190253629440:ℤ)
    else
      (-12176232284160:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (-779278866186240:ℤ)
    else
      (if j.val < 15 then
      (-49873847435919360:ℤ)
    else
      (-3191926235898839040:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (-185794560:ℤ)
    else
      (-11890851840:ℤ))
    else
      (if j.val < 19 then
      (2157476157849600:ℤ)
    else
      (138078474102374400:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (8837022342551961600:ℤ)
    else
      (if j.val < 22 then
      (565569429923325542400:ℤ)
    else
      (36196443515092834713600:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (2316572384965941421670400:ℤ)
    else
      (148260632637820250986905600:ℤ))
    else
      (if j.val < 26 then
      (8629904631398400:ℤ)
    else
      (552313896409497600:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (-100211833364539244544000:ℤ)
    else
      (if j.val < 29 then
      (-6413557335330511650816000:ℤ)
    else
      (-410467669461152745652224000:ℤ)))
    else
      (if j.val < 31 then
      (-26269930845513775721742336000:ℤ)
    else
      (if j.val < 32 then
      (-1681275574112881646191509504000:ℤ)
    else
      (-107601636743224425356256608256000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (-6886504751566363222800422928384000:ℤ)
    else
      (if j.val < 35 then
      (-400847333458156978176000:ℤ)
    else
      (-25654229341322046603264000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (4654703371689472135696220160000:ℤ)
    else
      (297901015788126216684558090240000:ℤ))
    else
      (if j.val < 39 then
      (19065665010440077867811717775360000:ℤ)
    else
      (1220202560668164983539949937623040000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (78092963882762558946556796007874560000:ℤ)
    else
      (if j.val < 42 then
      (4997949688496803772579634944503971840000:ℤ)
    else
      (319868780063795441445096636448254197760000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (18618813486757888542784880640000:ℤ)
    else
      (1191604063152504866738232360960000:ℤ))
    else
      (if j.val < 46 then
      (-216204641218390483020984879572582400000:ℤ)
    else
      (-13837097037976990913343032292645273600000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (-885574210430527418453954066729297510400000:ℤ)
    else
      (if j.val < 49 then
      (-56676749467553754781053060270675040665600000:ℤ)
    else
      (-3627311965923440305987395857323202602598400000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (-232147965819100179583193334868684966566297600000:ℤ)
    else
      (-14857469812422411493324373431595837860243046400000:ℤ))
    else
      (if j.val < 53 then
      (-864818564873561932083939518290329600000:ℤ)
    else
      (-55348388151907963653372129170581094400000:ℤ)))))))
def rowRow38 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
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
      (if j.val < 11 then
      (if j.val < 10 then
      (1:ℤ)
    else
      (64:ℤ))
    else
      (if j.val < 12 then
      (4096:ℤ)
    else
      (262144:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (16777216:ℤ)
    else
      (if j.val < 15 then
      (1073741824:ℤ)
    else
      (68719476736:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (4:ℤ)
    else
      (256:ℤ))
    else
      (if j.val < 19 then
      (-92897280:ℤ)
    else
      (-5945425920:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (-380507258880:ℤ)
    else
      (if j.val < 22 then
      (-24352464568320:ℤ)
    else
      (-1558557732372480:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (-99747694871838720:ℤ)
    else
      (-6383852471797678080:ℤ))
    else
      (if j.val < 26 then
      (-371589120:ℤ)
    else
      (-23781703680:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (6472428473548800:ℤ)
    else
      (if j.val < 29 then
      (414235422307123200:ℤ)
    else
      (26511067027655884800:ℤ)))
    else
      (if j.val < 31 then
      (1696708289769976627200:ℤ)
    else
      (if j.val < 32 then
      (108589330545278504140800:ℤ)
    else
      (6949717154897824265011200:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (444781897913460752960716800:ℤ)
    else
      (if j.val < 35 then
      (25889713894195200:ℤ)
    else
      (1656941689228492800:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (-400847333458156978176000:ℤ)
    else
      (-25654229341322046603264000:ℤ))
    else
      (if j.val < 39 then
      (-1641870677844610982608896000:ℤ)
    else
      (-105079723382055102886969344000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (-6725102296451526584766038016000:ℤ)
    else
      (if j.val < 42 then
      (-430406546972897701425026433024000:ℤ)
    else
      (-27546019006265452891201691713536000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-1603389333832627912704000:ℤ)
    else
      (-102616917365288186413056000:ℤ))
    else
      (if j.val < 46 then
      (23273516858447360678481100800000:ℤ)
    else
      (1489505078940631083422790451200000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (95328325052200389339058588876800000:ℤ)
    else
      (if j.val < 49 then
      (6101012803340824917699749688115200000:ℤ)
    else
      (390464819413812794732783980039372800000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (24989748442484018862898174722519859200000:ℤ)
    else
      (1599343900318977207225483182241270988800000:ℤ))
    else
      (if j.val < 53 then
      (93094067433789442713924403200000:ℤ)
    else
      (5958020315762524333691161804800000:ℤ)))))))
def rowRow39 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (64:ℤ)
    else
      (4096:ℤ)))
    else
      (if j.val < 4 then
      (262144:ℤ)
    else
      (if j.val < 5 then
      (16777216:ℤ)
    else
      (1073741824:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (68719476736:ℤ)
    else
      (if j.val < 8 then
      (4:ℤ)
    else
      (256:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (-92897280:ℤ)
    else
      (-5945425920:ℤ))
    else
      (if j.val < 12 then
      (-380507258880:ℤ)
    else
      (-24352464568320:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (-1558557732372480:ℤ)
    else
      (if j.val < 15 then
      (-99747694871838720:ℤ)
    else
      (-6383852471797678080:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (-371589120:ℤ)
    else
      (-23781703680:ℤ))
    else
      (if j.val < 19 then
      (8629904631398400:ℤ)
    else
      (552313896409497600:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (35348089370207846400:ℤ)
    else
      (if j.val < 22 then
      (2262277719693302169600:ℤ)
    else
      (144785774060371338854400:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (9266289539863765686681600:ℤ)
    else
      (593042530551281003947622400:ℤ))
    else
      (if j.val < 26 then
      (34519618525593600:ℤ)
    else
      (2209255585637990400:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (-801694666916313956352000:ℤ)
    else
      (if j.val < 29 then
      (-51308458682644093206528000:ℤ)
    else
      (-3283741355689221965217792000:ℤ)))
    else
      (if j.val < 31 then
      (-210159446764110205773938688000:ℤ)
    else
      (if j.val < 32 then
      (-13450204592903053169532076032000:ℤ)
    else
      (-860813093945795402850052866048000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (-55092038012530905782403383427072000:ℤ)
    else
      (if j.val < 35 then
      (-3206778667665255825408000:ℤ)
    else
      (-205233834730576372826112000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (74475253947031554171139522560000:ℤ)
    else
      (4766416252610019466952929443840000:ℤ))
    else
      (if j.val < 39 then
      (305050640167041245884987484405760000:ℤ)
    else
      (19523240970690639736639199001968640000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (1249487422124200943144908736125992960000:ℤ)
    else
      (if j.val < 42 then
      (79967195015948860361274159112063549440000:ℤ)
    else
      (5117900481020727063121546183172067164160000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (297901015788126216684558090240000:ℤ)
    else
      (19065665010440077867811717775360000:ℤ))
    else
      (if j.val < 46 then
      (-6918548518988495456671516146322636800000:ℤ)
    else
      (-442787105215263709226977033364648755200000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (-28338374733776877390526530135337520332800000:ℤ)
    else
      (if j.val < 49 then
      (-1813655982961720152993697928661601301299200000:ℤ)
    else
      (-116073982909550089791596667434342483283148800000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (-7428734906211205746662186715797918930121523200000:ℤ)
    else
      (-475439033997517167786379949811066811527777484800000:ℤ))
    else
      (if j.val < 53 then
      (-27674194075953981826686064585290547200000:ℤ)
    else
      (-1771148420861054836907908133458595020800000:ℤ)))))))
def rowRow40 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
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
      (4:ℤ)
    else
      (256:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (0:ℤ)
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (-185794560:ℤ)
    else
      (-11890851840:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (8629904631398400:ℤ)
    else
      (552313896409497600:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (-400847333458156978176000:ℤ)
    else
      (-25654229341322046603264000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 39 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (0:ℤ)
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (18618813486757888542784880640000:ℤ)
    else
      (1191604063152504866738232360960000:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (if j.val < 49 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 53 then
      (-864818564873561932083939518290329600000:ℤ)
    else
      (-55348388151907963653372129170581094400000:ℤ)))))))
def rowRow41 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (16:ℤ)
    else
      (2048:ℤ)))
    else
      (if j.val < 4 then
      (196608:ℤ)
    else
      (if j.val < 5 then
      (16777216:ℤ)
    else
      (1342177280:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (103079215104:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (1486356480:ℤ))
    else
      (if j.val < 12 then
      (190253629440:ℤ)
    else
      (18264348426240:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (1558557732372480:ℤ)
    else
      (if j.val < 15 then
      (124684618589798400:ℤ)
    else
      (9575778707696517120:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (138078474102374400:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (17674044685103923200:ℤ)
    else
      (if j.val < 22 then
      (1696708289769976627200:ℤ)
    else
      (144785774060371338854400:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (11582861924829707108352000:ℤ)
    else
      (889563795826921505921433600:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (12827114670661023301632000:ℤ)
    else
      (1641870677844610982608896000:ℤ)))
    else
      (if j.val < 31 then
      (157619585073082654330454016000:ℤ)
    else
      (if j.val < 32 then
      (13450204592903053169532076032000:ℤ)
    else
      (1076016367432244253562566082560000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (82638057018796358673605075140608000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (1191604063152504866738232360960000:ℤ))
    else
      (if j.val < 39 then
      (152525320083520622942493742202880000:ℤ)
    else
      (14642430728017979802479399251476480000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (1249487422124200943144908736125992960000:ℤ)
    else
      (if j.val < 42 then
      (99958993769936075451592698890079436800000:ℤ)
    else
      (7676850721531090594682319274758100746240000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (110696776303815927306744258341162188800000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (14169187366888438695263265067668760166400000:ℤ)
    else
      (if j.val < 49 then
      (1360241987221290114745273446496200975974400000:ℤ)
    else
      (116073982909550089791596667434342483283148800000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (9285918632764007183327733394747398662651904000000:ℤ)
    else
      (713158550996275751679569924716600217291666227200000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow42 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (if j.val < 2 then
      (16:ℤ)
    else
      (2048:ℤ)))
    else
      (if j.val < 4 then
      (196608:ℤ)
    else
      (if j.val < 5 then
      (16777216:ℤ)
    else
      (1342177280:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (103079215104:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (64:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (-743178240:ℤ))
    else
      (if j.val < 12 then
      (-95126814720:ℤ)
    else
      (-9132174213120:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (-779278866186240:ℤ)
    else
      (if j.val < 15 then
      (-62342309294899200:ℤ)
    else
      (-4787889353848258560:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (-2972712960:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (34519618525593600:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (4418511171275980800:ℤ)
    else
      (if j.val < 22 then
      (424177072442494156800:ℤ)
    else
      (36196443515092834713600:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (2895715481207426777088000:ℤ)
    else
      (222390948956730376480358400:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (138078474102374400:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (-1603389333832627912704000:ℤ)
    else
      (-205233834730576372826112000:ℤ)))
    else
      (if j.val < 31 then
      (-19702448134135331791306752000:ℤ)
    else
      (if j.val < 32 then
      (-1681275574112881646191509504000:ℤ)
    else
      (-134502045929030531695320760320000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (-10329757127349544834200634392576000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (-6413557335330511650816000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (74475253947031554171139522560000:ℤ))
    else
      (if j.val < 39 then
      (9532832505220038933905858887680000:ℤ)
    else
      (915151920501123737654962453217280000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (78092963882762558946556796007874560000:ℤ)
    else
      (if j.val < 42 then
      (6247437110621004715724543680629964800000:ℤ)
    else
      (479803170095693162167644954672381296640000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (297901015788126216684558090240000:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (-3459274259494247728335758073161318400000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (-442787105215263709226977033364648755200000:ℤ)
    else
      (if j.val < 49 then
      (-42507562100665316085789795203006280499200000:ℤ)
    else
      (-3627311965923440305987395857323202602598400000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (-290184957273875224478991668585856208207872000000:ℤ)
    else
      (-22286204718633617239986560147393756790364569600000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (-13837097037976990913343032292645273600000:ℤ)))))))
def rowRow43 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (100:ℤ)
    else
      (10000:ℤ)))
    else
      (if j.val < 4 then
      (1000000:ℤ)
    else
      (if j.val < 5 then
      (100000000:ℤ)
    else
      (10000000000:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (1000000000000:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (-928972800:ℤ)
    else
      (-92897280000:ℤ))
    else
      (if j.val < 12 then
      (-9289728000000:ℤ)
    else
      (-928972800000000:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (-92897280000000000:ℤ)
    else
      (if j.val < 15 then
      (-9289728000000000000:ℤ)
    else
      (-928972800000000000000:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (862990463139840000:ℤ)
    else
      (86299046313984000000:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (8629904631398400000000:ℤ)
    else
      (if j.val < 22 then
      (862990463139840000000000:ℤ)
    else
      (86299046313984000000000000:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (8629904631398400000000000000:ℤ)
    else
      (862990463139840000000000000000:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (-801694666916313956352000000:ℤ)
    else
      (if j.val < 29 then
      (-80169466691631395635200000000:ℤ)
    else
      (-8016946669163139563520000000000:ℤ)))
    else
      (if j.val < 31 then
      (-801694666916313956352000000000000:ℤ)
    else
      (if j.val < 32 then
      (-80169466691631395635200000000000000:ℤ)
    else
      (-8016946669163139563520000000000000000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (-801694666916313956352000000000000000000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (744752539470315541711395225600000000:ℤ)
    else
      (74475253947031554171139522560000000000:ℤ))
    else
      (if j.val < 39 then
      (7447525394703155417113952256000000000000:ℤ)
    else
      (744752539470315541711395225600000000000000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (74475253947031554171139522560000000000000000:ℤ)
    else
      (if j.val < 42 then
      (7447525394703155417113952256000000000000000000:ℤ)
    else
      (744752539470315541711395225600000000000000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (-691854851898849545667151614632263680000000000:ℤ)
    else
      (-69185485189884954566715161463226368000000000000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (-6918548518988495456671516146322636800000000000000:ℤ)
    else
      (if j.val < 49 then
      (-691854851898849545667151614632263680000000000000000:ℤ)
    else
      (-69185485189884954566715161463226368000000000000000000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (-6918548518988495456671516146322636800000000000000000000:ℤ)
    else
      (-691854851898849545667151614632263680000000000000000000000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow44 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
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
      (if j.val < 11 then
      (if j.val < 10 then
      (1:ℤ)
    else
      (100:ℤ))
    else
      (if j.val < 12 then
      (10000:ℤ)
    else
      (1000000:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (100000000:ℤ)
    else
      (if j.val < 15 then
      (10000000000:ℤ)
    else
      (1000000000000:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (-1857945600:ℤ)
    else
      (-185794560000:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (-18579456000000:ℤ)
    else
      (if j.val < 22 then
      (-1857945600000000:ℤ)
    else
      (-185794560000000000:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (-18579456000000000000:ℤ)
    else
      (-1857945600000000000000:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (2588971389419520000:ℤ)
    else
      (if j.val < 29 then
      (258897138941952000000:ℤ)
    else
      (25889713894195200000000:ℤ)))
    else
      (if j.val < 31 then
      (2588971389419520000000000:ℤ)
    else
      (if j.val < 32 then
      (258897138941952000000000000:ℤ)
    else
      (25889713894195200000000000000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (2588971389419520000000000000000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (-3206778667665255825408000000:ℤ)
    else
      (-320677866766525582540800000000:ℤ))
    else
      (if j.val < 39 then
      (-32067786676652558254080000000000:ℤ)
    else
      (-3206778667665255825408000000000000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (-320677866766525582540800000000000000:ℤ)
    else
      (if j.val < 42 then
      (-32067786676652558254080000000000000000:ℤ)
    else
      (-3206778667665255825408000000000000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (3723762697351577708556976128000000000:ℤ)
    else
      (372376269735157770855697612800000000000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (37237626973515777085569761280000000000000:ℤ)
    else
      (if j.val < 49 then
      (3723762697351577708556976128000000000000000:ℤ)
    else
      (372376269735157770855697612800000000000000000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (37237626973515777085569761280000000000000000000:ℤ)
    else
      (3723762697351577708556976128000000000000000000000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow45 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (100:ℤ)
    else
      (10000:ℤ)))
    else
      (if j.val < 4 then
      (1000000:ℤ)
    else
      (if j.val < 5 then
      (100000000:ℤ)
    else
      (10000000000:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (1000000000000:ℤ)
    else
      (if j.val < 8 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (-1857945600:ℤ)
    else
      (-185794560000:ℤ))
    else
      (if j.val < 12 then
      (-18579456000000:ℤ)
    else
      (-1857945600000000:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (-185794560000000000:ℤ)
    else
      (if j.val < 15 then
      (-18579456000000000000:ℤ)
    else
      (-1857945600000000000000:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (3451961852559360000:ℤ)
    else
      (345196185255936000000:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (34519618525593600000000:ℤ)
    else
      (if j.val < 22 then
      (3451961852559360000000000:ℤ)
    else
      (345196185255936000000000000:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (34519618525593600000000000000:ℤ)
    else
      (3451961852559360000000000000000:ℤ))
    else
      (if j.val < 26 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (-6413557335330511650816000000:ℤ)
    else
      (if j.val < 29 then
      (-641355733533051165081600000000:ℤ)
    else
      (-64135573353305116508160000000000:ℤ)))
    else
      (if j.val < 31 then
      (-6413557335330511650816000000000000:ℤ)
    else
      (if j.val < 32 then
      (-641355733533051165081600000000000000:ℤ)
    else
      (-64135573353305116508160000000000000000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (-6413557335330511650816000000000000000000:ℤ)
    else
      (if j.val < 35 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (11916040631525048667382323609600000000:ℤ)
    else
      (1191604063152504866738232360960000000000:ℤ))
    else
      (if j.val < 39 then
      (119160406315250486673823236096000000000000:ℤ)
    else
      (11916040631525048667382323609600000000000000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (1191604063152504866738232360960000000000000000:ℤ)
    else
      (if j.val < 42 then
      (119160406315250486673823236096000000000000000000:ℤ)
    else
      (11916040631525048667382323609600000000000000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 46 then
      (-22139355260763185461348851668232437760000000000:ℤ)
    else
      (-2213935526076318546134885166823243776000000000000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (-221393552607631854613488516682324377600000000000000:ℤ)
    else
      (if j.val < 49 then
      (-22139355260763185461348851668232437760000000000000000:ℤ)
    else
      (-2213935526076318546134885166823243776000000000000000000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (-221393552607631854613488516682324377600000000000000000000:ℤ)
    else
      (-22139355260763185461348851668232437760000000000000000000000:ℤ))
    else
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow46 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (100:ℤ)
    else
      (10000:ℤ)))
    else
      (if j.val < 4 then
      (1000000:ℤ)
    else
      (if j.val < 5 then
      (100000000:ℤ)
    else
      (10000000000:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (1000000000000:ℤ)
    else
      (if j.val < 8 then
      (4:ℤ)
    else
      (400:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (464486400:ℤ)
    else
      (46448640000:ℤ))
    else
      (if j.val < 12 then
      (4644864000000:ℤ)
    else
      (464486400000000:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (46448640000000000:ℤ)
    else
      (if j.val < 15 then
      (4644864000000000000:ℤ)
    else
      (464486400000000000000:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (1857945600:ℤ)
    else
      (185794560000:ℤ))
    else
      (if j.val < 19 then
      (215747615784960000:ℤ)
    else
      (21574761578496000000:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (2157476157849600000000:ℤ)
    else
      (if j.val < 22 then
      (215747615784960000000000:ℤ)
    else
      (21574761578496000000000000:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (2157476157849600000000000000:ℤ)
    else
      (215747615784960000000000000000:ℤ))
    else
      (if j.val < 26 then
      (862990463139840000:ℤ)
    else
      (86299046313984000000:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (100211833364539244544000000:ℤ)
    else
      (if j.val < 29 then
      (10021183336453924454400000000:ℤ)
    else
      (1002118333645392445440000000000:ℤ)))
    else
      (if j.val < 31 then
      (100211833364539244544000000000000:ℤ)
    else
      (if j.val < 32 then
      (10021183336453924454400000000000000:ℤ)
    else
      (1002118333645392445440000000000000000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (100211833364539244544000000000000000000:ℤ)
    else
      (if j.val < 35 then
      (400847333458156978176000000:ℤ)
    else
      (40084733345815697817600000000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (46547033716894721356962201600000000:ℤ)
    else
      (4654703371689472135696220160000000000:ℤ))
    else
      (if j.val < 39 then
      (465470337168947213569622016000000000000:ℤ)
    else
      (46547033716894721356962201600000000000000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (4654703371689472135696220160000000000000000:ℤ)
    else
      (if j.val < 42 then
      (465470337168947213569622016000000000000000000:ℤ)
    else
      (46547033716894721356962201600000000000000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (186188134867578885427848806400000000:ℤ)
    else
      (18618813486757888542784880640000000000:ℤ))
    else
      (if j.val < 46 then
      (21620464121839048302098487957258240000000000:ℤ)
    else
      (2162046412183904830209848795725824000000000000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (216204641218390483020984879572582400000000000000:ℤ)
    else
      (if j.val < 49 then
      (21620464121839048302098487957258240000000000000000:ℤ)
    else
      (2162046412183904830209848795725824000000000000000000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (216204641218390483020984879572582400000000000000000000:ℤ)
    else
      (21620464121839048302098487957258240000000000000000000000:ℤ))
    else
      (if j.val < 53 then
      (86481856487356193208393951829032960000000000:ℤ)
    else
      (8648185648735619320839395182903296000000000000:ℤ)))))))
def rowRow47 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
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
      (if j.val < 11 then
      (if j.val < 10 then
      (1:ℤ)
    else
      (100:ℤ))
    else
      (if j.val < 12 then
      (10000:ℤ)
    else
      (1000000:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (100000000:ℤ)
    else
      (if j.val < 15 then
      (10000000000:ℤ)
    else
      (1000000000000:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (4:ℤ)
    else
      (400:ℤ))
    else
      (if j.val < 19 then
      (928972800:ℤ)
    else
      (92897280000:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (9289728000000:ℤ)
    else
      (if j.val < 22 then
      (928972800000000:ℤ)
    else
      (92897280000000000:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (9289728000000000000:ℤ)
    else
      (928972800000000000000:ℤ))
    else
      (if j.val < 26 then
      (3715891200:ℤ)
    else
      (371589120000:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (647242847354880000:ℤ)
    else
      (if j.val < 29 then
      (64724284735488000000:ℤ)
    else
      (6472428473548800000000:ℤ)))
    else
      (if j.val < 31 then
      (647242847354880000000000:ℤ)
    else
      (if j.val < 32 then
      (64724284735488000000000000:ℤ)
    else
      (6472428473548800000000000000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (647242847354880000000000000000:ℤ)
    else
      (if j.val < 35 then
      (2588971389419520000:ℤ)
    else
      (258897138941952000000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (400847333458156978176000000:ℤ)
    else
      (40084733345815697817600000000:ℤ))
    else
      (if j.val < 39 then
      (4008473334581569781760000000000:ℤ)
    else
      (400847333458156978176000000000000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (40084733345815697817600000000000000:ℤ)
    else
      (if j.val < 42 then
      (4008473334581569781760000000000000000:ℤ)
    else
      (400847333458156978176000000000000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (1603389333832627912704000000:ℤ)
    else
      (160338933383262791270400000000:ℤ))
    else
      (if j.val < 46 then
      (232735168584473606784811008000000000:ℤ)
    else
      (23273516858447360678481100800000000000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (2327351685844736067848110080000000000000:ℤ)
    else
      (if j.val < 49 then
      (232735168584473606784811008000000000000000:ℤ)
    else
      (23273516858447360678481100800000000000000000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (2327351685844736067848110080000000000000000000:ℤ)
    else
      (232735168584473606784811008000000000000000000000:ℤ))
    else
      (if j.val < 53 then
      (930940674337894427139244032000000000:ℤ)
    else
      (93094067433789442713924403200000000000:ℤ)))))))
def rowRow48 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
      (if j.val < 6 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (100:ℤ)
    else
      (10000:ℤ)))
    else
      (if j.val < 4 then
      (1000000:ℤ)
    else
      (if j.val < 5 then
      (100000000:ℤ)
    else
      (10000000000:ℤ))))
    else
      (if j.val < 9 then
      (if j.val < 7 then
      (1000000000000:ℤ)
    else
      (if j.val < 8 then
      (4:ℤ)
    else
      (400:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (928972800:ℤ)
    else
      (92897280000:ℤ))
    else
      (if j.val < 12 then
      (9289728000000:ℤ)
    else
      (928972800000000:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (92897280000000000:ℤ)
    else
      (if j.val < 15 then
      (9289728000000000000:ℤ)
    else
      (928972800000000000000:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (3715891200:ℤ)
    else
      (371589120000:ℤ))
    else
      (if j.val < 19 then
      (862990463139840000:ℤ)
    else
      (86299046313984000000:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (8629904631398400000000:ℤ)
    else
      (if j.val < 22 then
      (862990463139840000000000:ℤ)
    else
      (86299046313984000000000000:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (8629904631398400000000000000:ℤ)
    else
      (862990463139840000000000000000:ℤ))
    else
      (if j.val < 26 then
      (3451961852559360000:ℤ)
    else
      (345196185255936000000:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (801694666916313956352000000:ℤ)
    else
      (if j.val < 29 then
      (80169466691631395635200000000:ℤ)
    else
      (8016946669163139563520000000000:ℤ)))
    else
      (if j.val < 31 then
      (801694666916313956352000000000000:ℤ)
    else
      (if j.val < 32 then
      (80169466691631395635200000000000000:ℤ)
    else
      (8016946669163139563520000000000000000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (801694666916313956352000000000000000000:ℤ)
    else
      (if j.val < 35 then
      (3206778667665255825408000000:ℤ)
    else
      (320677866766525582540800000000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (744752539470315541711395225600000000:ℤ)
    else
      (74475253947031554171139522560000000000:ℤ))
    else
      (if j.val < 39 then
      (7447525394703155417113952256000000000000:ℤ)
    else
      (744752539470315541711395225600000000000000:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (74475253947031554171139522560000000000000000:ℤ)
    else
      (if j.val < 42 then
      (7447525394703155417113952256000000000000000000:ℤ)
    else
      (744752539470315541711395225600000000000000000000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (2979010157881262166845580902400000000:ℤ)
    else
      (297901015788126216684558090240000000000:ℤ))
    else
      (if j.val < 46 then
      (691854851898849545667151614632263680000000000:ℤ)
    else
      (69185485189884954566715161463226368000000000000:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (6918548518988495456671516146322636800000000000000:ℤ)
    else
      (if j.val < 49 then
      (691854851898849545667151614632263680000000000000000:ℤ)
    else
      (69185485189884954566715161463226368000000000000000000:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (6918548518988495456671516146322636800000000000000000000:ℤ)
    else
      (691854851898849545667151614632263680000000000000000000000:ℤ))
    else
      (if j.val < 53 then
      (2767419407595398182668606458529054720000000000:ℤ)
    else
      (276741940759539818266860645852905472000000000000:ℤ)))))))
def rowRow49 (j : Fin 54) : ℤ :=
  (if j.val < 27 then
      (if j.val < 13 then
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
      (4:ℤ)
    else
      (400:ℤ)))
    else
      (if j.val < 11 then
      (if j.val < 10 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 12 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 20 then
      (if j.val < 16 then
      (if j.val < 14 then
      (0:ℤ)
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 18 then
      (if j.val < 17 then
      (1857945600:ℤ)
    else
      (185794560000:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 23 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (if j.val < 22 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 25 then
      (if j.val < 24 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 26 then
      (862990463139840000:ℤ)
    else
      (86299046313984000000:ℤ))))))
    else
      (if j.val < 40 then
      (if j.val < 33 then
      (if j.val < 30 then
      (if j.val < 28 then
      (0:ℤ)
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (if j.val < 35 then
      (400847333458156978176000000:ℤ)
    else
      (40084733345815697817600000000:ℤ)))
    else
      (if j.val < 38 then
      (if j.val < 37 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 39 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 47 then
      (if j.val < 43 then
      (if j.val < 41 then
      (0:ℤ)
    else
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (186188134867578885427848806400000000:ℤ)
    else
      (18618813486757888542784880640000000000:ℤ))
    else
      (if j.val < 46 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 50 then
      (if j.val < 48 then
      (0:ℤ)
    else
      (if j.val < 49 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 52 then
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 53 then
      (86481856487356193208393951829032960000000000:ℤ)
    else
      (8648185648735619320839395182903296000000000000:ℤ)))))))
end
end Conjectures.Erdos.P931.IntegerK11L3D5
