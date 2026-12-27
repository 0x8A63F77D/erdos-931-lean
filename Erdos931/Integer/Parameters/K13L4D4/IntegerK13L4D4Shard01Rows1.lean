module
public import Erdos931.Integer.Parameters.K13L4D4.IntegerK13L4D4Shard00Rows0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK13L4D4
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
      (48:ℤ))
    else
      (if j.val < 3 then
      (1280:ℤ)
    else
      (28672:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (589824:ℤ)
    else
      (11534336:ℤ))
    else
      (if j.val < 7 then
      (218103808:ℤ)
    else
      (if j.val < 8 then
      (4026531840:ℤ)
    else
      (73014444032:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (1305670057984:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 12 then
      (432:ℤ)
    else
      (if j.val < 13 then
      (11520:ℤ)
    else
      (258048:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (5308416:ℤ)
    else
      (103809024:ℤ))
    else
      (if j.val < 17 then
      (81:ℤ)
    else
      (if j.val < 18 then
      (3888:ℤ)
    else
      (247726080:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (11890851840:ℤ)
    else
      (317089382400:ℤ))
    else
      (if j.val < 22 then
      (7102802165760:ℤ)
    else
      (if j.val < 23 then
      (146114787409920:ℤ)
    else
      (2857355842682880:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (54030001388912640:ℤ)
    else
      (997476948718387200:ℤ))
    else
      (if j.val < 27 then
      (2229534720:ℤ)
    else
      (if j.val < 28 then
      (107017666560:ℤ)
    else
      (2853804441600:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (63925219491840:ℤ)
    else
      (6818690079129600:ℤ))
    else
      (if j.val < 32 then
      (327297123798220800:ℤ)
    else
      (if j.val < 33 then
      (8727923301285888000:ℤ)
    else
      (195505481948803891200:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (4021827057232537190400:ℤ)
    else
      (78649062452547393945600:ℤ))
    else
      (if j.val < 37 then
      (1487182271829987085516800:ℤ)
    else
      (if j.val < 38 then
      (27455672710707453886464000:ℤ)
    else
      (497862865154161830474547200:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (8902959470992070380250726400:ℤ)
    else
      (61368210712166400:ℤ))
    else
      (if j.val < 42 then
      (2945674114183987200:ℤ)
    else
      (78551309711572992000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (1759549337539235020800:ℤ)
    else
      (36196443515092834713600:ℤ))
    else
      (if j.val < 46 then
      (707841562072926545510400:ℤ)
    else
      (if j.val < 47 then
      (552313896409497600:ℤ)
    else
      (26511067027655884800:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (1689167364037665619968000:ℤ)
    else
      (81080033473807949758464000:ℤ))
    else
      (if j.val < 51 then
      (2162134225968211993559040000:ℤ)
    else
      (if j.val < 52 then
      (48431806661687948655722496000:ℤ)
    else
      (996311451326152086632005632000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (19483423937044751916359221248000:ℤ)
    else
      (368413834445937127145701638144000:ℤ))
    else
      (if j.val < 56 then
      (6801486174386531578074491781120000:ℤ)
    else
      (if j.val < 57 then
      (15202506276338990579712000:ℤ)
    else
      (729720301264271547826176000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (19459208033713907942031360000:ℤ)
    else
      (435886259955191537901502464000:ℤ))
    else
      (if j.val < 61 then
      (46494534395220430709493596160000:ℤ)
    else
      (if j.val < 62 then
      (2231737650970580674055692615680000:ℤ)
    else
      (59513004025882151308151803084800000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (1333091290179760189302600389099520000:ℤ)
    else
      (27423592255126495322796350861475840000:ℤ))
    else
      (if j.val < 66 then
      (536283581878029241868017527957749760000:ℤ)
    else
      (if j.val < 67 then
      (10140635002784552937140695074110177280000:ℤ)
    else
      (187211723128330208070289755214341734400000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (3394772579393721106341254227886730117120000:ℤ)
    else
      (60706521419746542136925957957503879741440000:ℤ))
    else
      (if j.val < 71 then
      (418450809556983876385442365440000:ℤ)
    else
      (if j.val < 72 then
      (20085638858735226066501233541120000:ℤ)
    else
      (535617036232939361773366227763200000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (11997821611617841703723403501895680000:ℤ)
    else
      (246812330296138457905167157753282560000:ℤ))
    else
      (if j.val < 76 then
      (4826552236902263176812157751619747840000:ℤ)
    else
      (if j.val < 77 then
      (3766057286012854887468981288960000:ℤ)
    else
      (180770749728617034598511101870080000:ℤ))))))))
def rowRow26 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (6:ℤ)
    else
      (216:ℤ))
    else
      (if j.val < 3 then
      (7776:ℤ)
    else
      (279936:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (10077696:ℤ)
    else
      (362797056:ℤ))
    else
      (if j.val < 7 then
      (13060694016:ℤ)
    else
      (if j.val < 8 then
      (470184984576:ℤ)
    else
      (16926659444736:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (609359740010496:ℤ)
    else
      (6:ℤ))
    else
      (if j.val < 12 then
      (216:ℤ)
    else
      (if j.val < 13 then
      (7776:ℤ)
    else
      (279936:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (10077696:ℤ)
    else
      (362797056:ℤ))
    else
      (if j.val < 17 then
      (6:ℤ)
    else
      (if j.val < 18 then
      (216:ℤ)
    else
      (3344302080:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (120394874880:ℤ)
    else
      (4334215495680:ℤ))
    else
      (if j.val < 22 then
      (156031757844480:ℤ)
    else
      (if j.val < 23 then
      (5617143282401280:ℤ)
    else
      (202217158166446080:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (7279817693992058880:ℤ)
    else
      (262073436983714119680:ℤ))
    else
      (if j.val < 27 then
      (3344302080:ℤ)
    else
      (if j.val < 28 then
      (120394874880:ℤ)
    else
      (4334215495680:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (156031757844480:ℤ)
    else
      (1864059400382054400:ℤ))
    else
      (if j.val < 32 then
      (67106138413753958400:ℤ)
    else
      (if j.val < 33 then
      (2415820982895142502400:ℤ)
    else
      (86969555384225130086400:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (3130903993832104683110400:ℤ)
    else
      (112712543777955768591974400:ℤ))
    else
      (if j.val < 37 then
      (4057651576006407669311078400:ℤ)
    else
      (if j.val < 38 then
      (146075456736230676095198822400:ℤ)
    else
      (5258716442504304339427157606400:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (189313791930154956219377673830400:ℤ)
    else
      (1864059400382054400:ℤ))
    else
      (if j.val < 42 then
      (67106138413753958400:ℤ)
    else
      (2415820982895142502400:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (86969555384225130086400:ℤ)
    else
      (3130903993832104683110400:ℤ))
    else
      (if j.val < 46 then
      (112712543777955768591974400:ℤ)
    else
      (if j.val < 47 then
      (1864059400382054400:ℤ)
    else
      (67106138413753958400:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (1038996288323542887432192000:ℤ)
    else
      (37403866379647543947558912000:ℤ))
    else
      (if j.val < 51 then
      (1346539189667311582112120832000:ℤ)
    else
      (if j.val < 52 then
      (48475410828023216956036349952000:ℤ)
    else
      (1745114789808835810417308598272000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (62824132433118089175023109537792000:ℤ)
    else
      (2261668767592251210300831943360512000:ℤ))
    else
      (if j.val < 56 then
      (81420075633321043570829949960978432000:ℤ)
    else
      (if j.val < 57 then
      (1038996288323542887432192000:ℤ)
    else
      (37403866379647543947558912000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (1346539189667311582112120832000:ℤ)
    else
      (48475410828023216956036349952000:ℤ))
    else
      (if j.val < 61 then
      (579119574692117365234780927426560000:ℤ)
    else
      (if j.val < 62 then
      (20848304688916225148452113387356160000:ℤ)
    else
      (750538968800984105344276081944821760000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (27019402876835427792393938950013583360000:ℤ)
    else
      (972698503566075400526181802200489000960000:ℤ))
    else
      (if j.val < 66 then
      (35017146128378714418942544879217604034560000:ℤ)
    else
      (if j.val < 67 then
      (1260617260621633719081931615651833745244160000:ℤ)
    else
      (45382221382378813886949538163466014828789760000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (1633759969765637299930183373884776533836431360000:ℤ)
    else
      (58815358911562942797486601459851955218111528960000:ℤ))
    else
      (if j.val < 71 then
      (579119574692117365234780927426560000:ℤ)
    else
      (if j.val < 72 then
      (20848304688916225148452113387356160000:ℤ)
    else
      (750538968800984105344276081944821760000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (27019402876835427792393938950013583360000:ℤ)
    else
      (972698503566075400526181802200489000960000:ℤ))
    else
      (if j.val < 76 then
      (35017146128378714418942544879217604034560000:ℤ)
    else
      (if j.val < 77 then
      (579119574692117365234780927426560000:ℤ)
    else
      (20848304688916225148452113387356160000:ℤ))))))))
def rowRow27 (j : Fin 78) : ℤ :=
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
      (6:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (216:ℤ)
    else
      (7776:ℤ))
    else
      (if j.val < 22 then
      (279936:ℤ)
    else
      (if j.val < 23 then
      (10077696:ℤ)
    else
      (362797056:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (13060694016:ℤ)
    else
      (470184984576:ℤ))
    else
      (if j.val < 27 then
      (6:ℤ)
    else
      (if j.val < 28 then
      (216:ℤ)
    else
      (7776:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (279936:ℤ)
    else
      (6688604160:ℤ))
    else
      (if j.val < 32 then
      (240789749760:ℤ)
    else
      (if j.val < 33 then
      (8668430991360:ℤ)
    else
      (312063515688960:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (11234286564802560:ℤ)
    else
      (404434316332892160:ℤ))
    else
      (if j.val < 37 then
      (14559635387984117760:ℤ)
    else
      (if j.val < 38 then
      (524146873967428239360:ℤ)
    else
      (18869287462827416616960:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (679294348661786998210560:ℤ)
    else
      (6688604160:ℤ))
    else
      (if j.val < 42 then
      (240789749760:ℤ)
    else
      (8668430991360:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (312063515688960:ℤ)
    else
      (11234286564802560:ℤ))
    else
      (if j.val < 46 then
      (404434316332892160:ℤ)
    else
      (if j.val < 47 then
      (6688604160:ℤ)
    else
      (240789749760:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (5592178201146163200:ℤ)
    else
      (201318415241261875200:ℤ))
    else
      (if j.val < 51 then
      (7247462948685427507200:ℤ)
    else
      (if j.val < 52 then
      (260908666152675390259200:ℤ)
    else
      (9392711981496314049331200:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (338137631333867305775923200:ℤ)
    else
      (12172954728019223007933235200:ℤ))
    else
      (if j.val < 56 then
      (438226370208692028285596467200:ℤ)
    else
      (if j.val < 57 then
      (5592178201146163200:ℤ)
    else
      (201318415241261875200:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (7247462948685427507200:ℤ)
    else
      (260908666152675390259200:ℤ))
    else
      (if j.val < 61 then
      (4155985153294171549728768000:ℤ)
    else
      (if j.val < 62 then
      (149615465518590175790235648000:ℤ)
    else
      (5386156758669246328448483328000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (193901643312092867824145399808000:ℤ)
    else
      (6980459159235343241669234393088000:ℤ))
    else
      (if j.val < 66 then
      (251296529732472356700092438151168000:ℤ)
    else
      (if j.val < 67 then
      (9046675070369004841203327773442048000:ℤ)
    else
      (325680302533284174283319799843913728000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (11724490891198230274199512794380894208000:ℤ)
    else
      (422081672083136289871182460597712191488000:ℤ))
    else
      (if j.val < 71 then
      (4155985153294171549728768000:ℤ)
    else
      (if j.val < 72 then
      (149615465518590175790235648000:ℤ)
    else
      (5386156758669246328448483328000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (193901643312092867824145399808000:ℤ)
    else
      (6980459159235343241669234393088000:ℤ))
    else
      (if j.val < 76 then
      (251296529732472356700092438151168000:ℤ)
    else
      (if j.val < 77 then
      (4155985153294171549728768000:ℤ)
    else
      (149615465518590175790235648000:ℤ))))))))
def rowRow28 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (6:ℤ)
    else
      (216:ℤ))
    else
      (if j.val < 3 then
      (7776:ℤ)
    else
      (279936:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (10077696:ℤ)
    else
      (362797056:ℤ))
    else
      (if j.val < 7 then
      (13060694016:ℤ)
    else
      (if j.val < 8 then
      (470184984576:ℤ)
    else
      (16926659444736:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (609359740010496:ℤ)
    else
      (6:ℤ))
    else
      (if j.val < 12 then
      (216:ℤ)
    else
      (if j.val < 13 then
      (7776:ℤ)
    else
      (279936:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (10077696:ℤ)
    else
      (362797056:ℤ))
    else
      (if j.val < 17 then
      (6:ℤ)
    else
      (if j.val < 18 then
      (216:ℤ)
    else
      (6688604160:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (240789749760:ℤ)
    else
      (8668430991360:ℤ))
    else
      (if j.val < 22 then
      (312063515688960:ℤ)
    else
      (if j.val < 23 then
      (11234286564802560:ℤ)
    else
      (404434316332892160:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (14559635387984117760:ℤ)
    else
      (524146873967428239360:ℤ))
    else
      (if j.val < 27 then
      (6688604160:ℤ)
    else
      (if j.val < 28 then
      (240789749760:ℤ)
    else
      (8668430991360:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (312063515688960:ℤ)
    else
      (7456237601528217600:ℤ))
    else
      (if j.val < 32 then
      (268424553655015833600:ℤ)
    else
      (if j.val < 33 then
      (9663283931580570009600:ℤ)
    else
      (347878221536900520345600:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (12523615975328418732441600:ℤ)
    else
      (450850175111823074367897600:ℤ))
    else
      (if j.val < 37 then
      (16230606304025630677244313600:ℤ)
    else
      (if j.val < 38 then
      (584301826944922704380795289600:ℤ)
    else
      (21034865770017217357708630425600:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (757255167720619824877510695321600:ℤ)
    else
      (7456237601528217600:ℤ))
    else
      (if j.val < 42 then
      (268424553655015833600:ℤ)
    else
      (9663283931580570009600:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (347878221536900520345600:ℤ)
    else
      (12523615975328418732441600:ℤ))
    else
      (if j.val < 46 then
      (450850175111823074367897600:ℤ)
    else
      (if j.val < 47 then
      (7456237601528217600:ℤ)
    else
      (268424553655015833600:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (8311970306588343099457536000:ℤ)
    else
      (299230931037180351580471296000:ℤ))
    else
      (if j.val < 51 then
      (10772313517338492656896966656000:ℤ)
    else
      (if j.val < 52 then
      (387803286624185735648290799616000:ℤ)
    else
      (13960918318470686483338468786176000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (502593059464944713400184876302336000:ℤ)
    else
      (18093350140738009682406655546884096000:ℤ))
    else
      (if j.val < 56 then
      (651360605066568348566639599687827456000:ℤ)
    else
      (if j.val < 57 then
      (8311970306588343099457536000:ℤ)
    else
      (299230931037180351580471296000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (10772313517338492656896966656000:ℤ)
    else
      (387803286624185735648290799616000:ℤ))
    else
      (if j.val < 61 then
      (9265913195073877843756494838824960000:ℤ)
    else
      (if j.val < 62 then
      (333572875022659602375233814197698560000:ℤ)
    else
      (12008623500815745685508417311117148160000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (432310446029366844678303023200217333760000:ℤ)
    else
      (15563176057057206408418908835207824015360000:ℤ))
    else
      (if j.val < 66 then
      (560274338054059430703080718067481664552960000:ℤ)
    else
      (if j.val < 67 then
      (20169876169946139505310905850429339923906560000:ℤ)
    else
      (726115542118061022191192610615456237260636160000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (26140159516250196798882933982156424541382901760000:ℤ)
    else
      (941045742585007084759785623357631283489784463360000:ℤ))
    else
      (if j.val < 71 then
      (9265913195073877843756494838824960000:ℤ)
    else
      (if j.val < 72 then
      (333572875022659602375233814197698560000:ℤ)
    else
      (12008623500815745685508417311117148160000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (432310446029366844678303023200217333760000:ℤ)
    else
      (15563176057057206408418908835207824015360000:ℤ))
    else
      (if j.val < 76 then
      (560274338054059430703080718067481664552960000:ℤ)
    else
      (if j.val < 77 then
      (9265913195073877843756494838824960000:ℤ)
    else
      (333572875022659602375233814197698560000:ℤ))))))))
def rowRow29 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (6:ℤ)
    else
      (216:ℤ))
    else
      (if j.val < 3 then
      (7776:ℤ)
    else
      (279936:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (10077696:ℤ)
    else
      (362797056:ℤ))
    else
      (if j.val < 7 then
      (13060694016:ℤ)
    else
      (if j.val < 8 then
      (470184984576:ℤ)
    else
      (16926659444736:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (609359740010496:ℤ)
    else
      (6:ℤ))
    else
      (if j.val < 12 then
      (216:ℤ)
    else
      (if j.val < 13 then
      (7776:ℤ)
    else
      (279936:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (10077696:ℤ)
    else
      (362797056:ℤ))
    else
      (if j.val < 17 then
      (6:ℤ)
    else
      (if j.val < 18 then
      (216:ℤ)
    else
      (1672151040:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (60197437440:ℤ)
    else
      (2167107747840:ℤ))
    else
      (if j.val < 22 then
      (78015878922240:ℤ)
    else
      (if j.val < 23 then
      (2808571641200640:ℤ)
    else
      (101108579083223040:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (3639908846996029440:ℤ)
    else
      (131036718491857059840:ℤ))
    else
      (if j.val < 27 then
      (1672151040:ℤ)
    else
      (if j.val < 28 then
      (60197437440:ℤ)
    else
      (2167107747840:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (78015878922240:ℤ)
    else
      (466014850095513600:ℤ))
    else
      (if j.val < 32 then
      (16776534603438489600:ℤ)
    else
      (if j.val < 33 then
      (603955245723785625600:ℤ)
    else
      (21742388846056282521600:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (782725998458026170777600:ℤ)
    else
      (28178135944488942147993600:ℤ))
    else
      (if j.val < 37 then
      (1014412894001601917327769600:ℤ)
    else
      (if j.val < 38 then
      (36518864184057669023799705600:ℤ)
    else
      (1314679110626076084856789401600:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (47328447982538739054844418457600:ℤ)
    else
      (466014850095513600:ℤ))
    else
      (if j.val < 42 then
      (16776534603438489600:ℤ)
    else
      (603955245723785625600:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (21742388846056282521600:ℤ)
    else
      (782725998458026170777600:ℤ))
    else
      (if j.val < 46 then
      (28178135944488942147993600:ℤ)
    else
      (if j.val < 47 then
      (466014850095513600:ℤ)
    else
      (16776534603438489600:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (129874536040442860929024000:ℤ)
    else
      (4675483297455942993444864000:ℤ))
    else
      (if j.val < 51 then
      (168317398708413947764015104000:ℤ)
    else
      (if j.val < 52 then
      (6059426353502902119504543744000:ℤ)
    else
      (218139348726104476302163574784000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (7853016554139761146877888692224000:ℤ)
    else
      (282708595949031401287603992920064000:ℤ))
    else
      (if j.val < 56 then
      (10177509454165130446353743745122304000:ℤ)
    else
      (if j.val < 57 then
      (129874536040442860929024000:ℤ)
    else
      (4675483297455942993444864000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (168317398708413947764015104000:ℤ)
    else
      (6059426353502902119504543744000:ℤ))
    else
      (if j.val < 61 then
      (36194973418257335327173807964160000:ℤ)
    else
      (if j.val < 62 then
      (1303019043057264071778257086709760000:ℤ)
    else
      (46908685550061506584017255121551360000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (1688712679802214237024621184375848960000:ℤ)
    else
      (60793656472879712532886362637530562560000:ℤ))
    else
      (if j.val < 66 then
      (2188571633023669651183909054951100252160000:ℤ)
    else
      (if j.val < 67 then
      (78788578788852107442620725978239609077760000:ℤ)
    else
      (2836388836398675867934346135216625926799360000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (102109998110352331245636460867798533364776960000:ℤ)
    else
      (3675959931972683924842912591240747201131970560000:ℤ))
    else
      (if j.val < 71 then
      (36194973418257335327173807964160000:ℤ)
    else
      (if j.val < 72 then
      (1303019043057264071778257086709760000:ℤ)
    else
      (46908685550061506584017255121551360000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (1688712679802214237024621184375848960000:ℤ)
    else
      (60793656472879712532886362637530562560000:ℤ))
    else
      (if j.val < 76 then
      (2188571633023669651183909054951100252160000:ℤ)
    else
      (if j.val < 77 then
      (36194973418257335327173807964160000:ℤ)
    else
      (1303019043057264071778257086709760000:ℤ))))))))
def rowRow30 (j : Fin 78) : ℤ :=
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
      (12:ℤ))
    else
      (if j.val < 12 then
      (432:ℤ)
    else
      (if j.val < 13 then
      (15552:ℤ)
    else
      (559872:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (20155392:ℤ)
    else
      (725594112:ℤ))
    else
      (if j.val < 17 then
      (24:ℤ)
    else
      (if j.val < 18 then
      (864:ℤ)
    else
      (3344302080:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (120394874880:ℤ)
    else
      (4334215495680:ℤ))
    else
      (if j.val < 22 then
      (156031757844480:ℤ)
    else
      (if j.val < 23 then
      (5617143282401280:ℤ)
    else
      (202217158166446080:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (7279817693992058880:ℤ)
    else
      (262073436983714119680:ℤ))
    else
      (if j.val < 27 then
      (10032906240:ℤ)
    else
      (if j.val < 28 then
      (361184624640:ℤ)
    else
      (13002646487040:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (468095273533440:ℤ)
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
      (3728118800764108800:ℤ))
    else
      (if j.val < 42 then
      (134212276827507916800:ℤ)
    else
      (4831641965790285004800:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (173939110768450260172800:ℤ)
    else
      (6261807987664209366220800:ℤ))
    else
      (if j.val < 46 then
      (225425087555911537183948800:ℤ)
    else
      (if j.val < 47 then
      (7456237601528217600:ℤ)
    else
      (268424553655015833600:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (1038996288323542887432192000:ℤ)
    else
      (37403866379647543947558912000:ℤ))
    else
      (if j.val < 51 then
      (1346539189667311582112120832000:ℤ)
    else
      (if j.val < 52 then
      (48475410828023216956036349952000:ℤ)
    else
      (1745114789808835810417308598272000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (62824132433118089175023109537792000:ℤ)
    else
      (2261668767592251210300831943360512000:ℤ))
    else
      (if j.val < 56 then
      (81420075633321043570829949960978432000:ℤ)
    else
      (if j.val < 57 then
      (3116988864970628662296576000:ℤ)
    else
      (112211599138942631842676736000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (4039617569001934746336362496000:ℤ)
    else
      (145426232484069650868109049856000:ℤ))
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
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (1158239149384234730469561854853120000:ℤ)
    else
      (if j.val < 72 then
      (41696609377832450296904226774712320000:ℤ)
    else
      (1501077937601968210688552163889643520000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (54038805753670855584787877900027166720000:ℤ)
    else
      (1945397007132150801052363604400978001920000:ℤ))
    else
      (if j.val < 76 then
      (70034292256757428837885089758435208069120000:ℤ)
    else
      (if j.val < 77 then
      (2316478298768469460939123709706240000:ℤ)
    else
      (83393218755664900593808453549424640000:ℤ))))))))
def rowRow31 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (6:ℤ)
    else
      (216:ℤ))
    else
      (if j.val < 3 then
      (7776:ℤ)
    else
      (279936:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (10077696:ℤ)
    else
      (362797056:ℤ))
    else
      (if j.val < 7 then
      (13060694016:ℤ)
    else
      (if j.val < 8 then
      (470184984576:ℤ)
    else
      (16926659444736:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (609359740010496:ℤ)
    else
      (54:ℤ))
    else
      (if j.val < 12 then
      (1944:ℤ)
    else
      (if j.val < 13 then
      (69984:ℤ)
    else
      (2519424:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (90699264:ℤ)
    else
      (3265173504:ℤ))
    else
      (if j.val < 17 then
      (486:ℤ)
    else
      (if j.val < 18 then
      (17496:ℤ)
    else
      (-3344302080:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-120394874880:ℤ)
    else
      (-4334215495680:ℤ))
    else
      (if j.val < 22 then
      (-156031757844480:ℤ)
    else
      (if j.val < 23 then
      (-5617143282401280:ℤ)
    else
      (-202217158166446080:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-7279817693992058880:ℤ)
    else
      (-262073436983714119680:ℤ))
    else
      (if j.val < 27 then
      (-30098718720:ℤ)
    else
      (if j.val < 28 then
      (-1083553873920:ℤ)
    else
      (-39007939461120:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-1404285820600320:ℤ)
    else
      (207117711153561600:ℤ))
    else
      (if j.val < 32 then
      (7456237601528217600:ℤ)
    else
      (if j.val < 33 then
      (268424553655015833600:ℤ)
    else
      (9663283931580570009600:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (347878221536900520345600:ℤ)
    else
      (12523615975328418732441600:ℤ))
    else
      (if j.val < 37 then
      (450850175111823074367897600:ℤ)
    else
      (if j.val < 38 then
      (16230606304025630677244313600:ℤ)
    else
      (584301826944922704380795289600:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (21034865770017217357708630425600:ℤ)
    else
      (1864059400382054400:ℤ))
    else
      (if j.val < 42 then
      (67106138413753958400:ℤ)
    else
      (2415820982895142502400:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (86969555384225130086400:ℤ)
    else
      (3130903993832104683110400:ℤ))
    else
      (if j.val < 46 then
      (112712543777955768591974400:ℤ)
    else
      (if j.val < 47 then
      (16776534603438489600:ℤ)
    else
      (603955245723785625600:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-115444032035949209714688000:ℤ)
    else
      (-4155985153294171549728768000:ℤ))
    else
      (if j.val < 51 then
      (-149615465518590175790235648000:ℤ)
    else
      (if j.val < 52 then
      (-5386156758669246328448483328000:ℤ)
    else
      (-193901643312092867824145399808000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-6980459159235343241669234393088000:ℤ)
    else
      (-251296529732472356700092438151168000:ℤ))
    else
      (if j.val < 56 then
      (-9046675070369004841203327773442048000:ℤ)
    else
      (if j.val < 57 then
      (-1038996288323542887432192000:ℤ)
    else
      (-37403866379647543947558912000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-1346539189667311582112120832000:ℤ)
    else
      (-48475410828023216956036349952000:ℤ))
    else
      (if j.val < 61 then
      (7149624378915029200429394165760000:ℤ)
    else
      (if j.val < 62 then
      (257386477640941051215458189967360000:ℤ)
    else
      (9265913195073877843756494838824960000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (333572875022659602375233814197698560000:ℤ)
    else
      (12008623500815745685508417311117148160000:ℤ))
    else
      (if j.val < 66 then
      (432310446029366844678303023200217333760000:ℤ)
    else
      (if j.val < 67 then
      (15563176057057206408418908835207824015360000:ℤ)
    else
      (560274338054059430703080718067481664552960000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (20169876169946139505310905850429339923906560000:ℤ)
    else
      (726115542118061022191192610615456237260636160000:ℤ))
    else
      (if j.val < 71 then
      (64346619410235262803864547491840000:ℤ)
    else
      (if j.val < 72 then
      (2316478298768469460939123709706240000:ℤ)
    else
      (83393218755664900593808453549424640000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (3002155875203936421377104327779287040000:ℤ)
    else
      (108077611507341711169575755800054333440000:ℤ))
    else
      (if j.val < 76 then
      (3890794014264301602104727208801956003840000:ℤ)
    else
      (if j.val < 77 then
      (579119574692117365234780927426560000:ℤ)
    else
      (20848304688916225148452113387356160000:ℤ))))))))
def rowRow32 (j : Fin 78) : ℤ :=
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
      (18:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (648:ℤ)
    else
      (23328:ℤ))
    else
      (if j.val < 22 then
      (839808:ℤ)
    else
      (if j.val < 23 then
      (30233088:ℤ)
    else
      (1088391168:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (39182082048:ℤ)
    else
      (1410554953728:ℤ))
    else
      (if j.val < 27 then
      (162:ℤ)
    else
      (if j.val < 28 then
      (5832:ℤ)
    else
      (209952:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (7558272:ℤ)
    else
      (-2229534720:ℤ))
    else
      (if j.val < 32 then
      (-80263249920:ℤ)
    else
      (if j.val < 33 then
      (-2889476997120:ℤ)
    else
      (-104021171896320:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-3744762188267520:ℤ)
    else
      (-134811438777630720:ℤ))
    else
      (if j.val < 37 then
      (-4853211795994705920:ℤ)
    else
      (if j.val < 38 then
      (-174715624655809413120:ℤ)
    else
      (-6289762487609138872320:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-226431449553928999403520:ℤ)
    else
      (-20065812480:ℤ))
    else
      (if j.val < 42 then
      (-722369249280:ℤ)
    else
      (-26005292974080:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-936190547066880:ℤ)
    else
      (-33702859694407680:ℤ))
    else
      (if j.val < 46 then
      (-1213302948998676480:ℤ)
    else
      (if j.val < 47 then
      (-180592312320:ℤ)
    else
      (-6501323243520:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (1864059400382054400:ℤ)
    else
      (67106138413753958400:ℤ))
    else
      (if j.val < 51 then
      (2415820982895142502400:ℤ)
    else
      (if j.val < 52 then
      (86969555384225130086400:ℤ)
    else
      (3130903993832104683110400:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (112712543777955768591974400:ℤ)
    else
      (4057651576006407669311078400:ℤ))
    else
      (if j.val < 56 then
      (146075456736230676095198822400:ℤ)
    else
      (if j.val < 57 then
      (16776534603438489600:ℤ)
    else
      (603955245723785625600:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (21742388846056282521600:ℤ)
    else
      (782725998458026170777600:ℤ))
    else
      (if j.val < 61 then
      (-153925376047932279619584000:ℤ)
    else
      (if j.val < 62 then
      (-5541313537725562066305024000:ℤ)
    else
      (-199487287358120234386980864000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (-7181542344892328437931311104000:ℤ)
    else
      (-258535524416123823765527199744000:ℤ))
    else
      (if j.val < 66 then
      (-9307278878980457655558979190784000:ℤ)
    else
      (if j.val < 67 then
      (-335062039643296475600123250868224000:ℤ)
    else
      (-12062233427158673121604437031256064000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (-434240403377712232377759733125218304000:ℤ)
    else
      (-15632654521597640365599350392507858944000:ℤ))
    else
      (if j.val < 71 then
      (-1385328384431390516576256000:ℤ)
    else
      (if j.val < 72 then
      (-49871821839530058596745216000:ℤ)
    else
      (-1795385586223082109482827776000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (-64633881104030955941381799936000:ℤ)
    else
      (-2326819719745114413889744797696000:ℤ))
    else
      (if j.val < 76 then
      (-83765509910824118900030812717056000:ℤ)
    else
      (if j.val < 77 then
      (-12467955459882514649186304000:ℤ)
    else
      (-448846396555770527370706944000:ℤ))))))))
def rowRow33 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (6:ℤ)
    else
      (216:ℤ))
    else
      (if j.val < 3 then
      (7776:ℤ)
    else
      (279936:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (10077696:ℤ)
    else
      (362797056:ℤ))
    else
      (if j.val < 7 then
      (13060694016:ℤ)
    else
      (if j.val < 8 then
      (470184984576:ℤ)
    else
      (16926659444736:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (609359740010496:ℤ)
    else
      (54:ℤ))
    else
      (if j.val < 12 then
      (1944:ℤ)
    else
      (if j.val < 13 then
      (69984:ℤ)
    else
      (2519424:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (90699264:ℤ)
    else
      (3265173504:ℤ))
    else
      (if j.val < 17 then
      (486:ℤ)
    else
      (if j.val < 18 then
      (17496:ℤ)
    else
      (-6688604160:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-240789749760:ℤ)
    else
      (-8668430991360:ℤ))
    else
      (if j.val < 22 then
      (-312063515688960:ℤ)
    else
      (if j.val < 23 then
      (-11234286564802560:ℤ)
    else
      (-404434316332892160:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-14559635387984117760:ℤ)
    else
      (-524146873967428239360:ℤ))
    else
      (if j.val < 27 then
      (-60197437440:ℤ)
    else
      (if j.val < 28 then
      (-2167107747840:ℤ)
    else
      (-78015878922240:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-2808571641200640:ℤ)
    else
      (828470844614246400:ℤ))
    else
      (if j.val < 32 then
      (29824950406112870400:ℤ)
    else
      (if j.val < 33 then
      (1073698214620063334400:ℤ)
    else
      (38653135726322280038400:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (1391512886147602081382400:ℤ)
    else
      (50094463901313674929766400:ℤ))
    else
      (if j.val < 37 then
      (1803400700447292297471590400:ℤ)
    else
      (if j.val < 38 then
      (64922425216102522708977254400:ℤ)
    else
      (2337207307779690817523181158400:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (84139463080068869430834521702400:ℤ)
    else
      (7456237601528217600:ℤ))
    else
      (if j.val < 42 then
      (268424553655015833600:ℤ)
    else
      (9663283931580570009600:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (347878221536900520345600:ℤ)
    else
      (12523615975328418732441600:ℤ))
    else
      (if j.val < 46 then
      (450850175111823074367897600:ℤ)
    else
      (if j.val < 47 then
      (67106138413753958400:ℤ)
    else
      (2415820982895142502400:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-923552256287593677717504000:ℤ)
    else
      (-33247881226353372397830144000:ℤ))
    else
      (if j.val < 51 then
      (-1196923724148721406321885184000:ℤ)
    else
      (if j.val < 52 then
      (-43089254069353970627587866624000:ℤ)
    else
      (-1551213146496742942593163198464000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-55843673273882745933353875144704000:ℤ)
    else
      (-2010372237859778853600739505209344000:ℤ))
    else
      (if j.val < 56 then
      (-72373400562952038729626622187536384000:ℤ)
    else
      (if j.val < 57 then
      (-8311970306588343099457536000:ℤ)
    else
      (-299230931037180351580471296000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-10772313517338492656896966656000:ℤ)
    else
      (-387803286624185735648290799616000:ℤ))
    else
      (if j.val < 61 then
      (114393990062640467206870306652160000:ℤ)
    else
      (if j.val < 62 then
      (4118183642255056819447331039477760000:ℤ)
    else
      (148254611121182045500103917421199360000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (5337166000362553638003741027163176960000:ℤ)
    else
      (192137976013051930968134676977874370560000:ℤ))
    else
      (if j.val < 66 then
      (6916967136469869514852848371203477340160000:ℤ)
    else
      (if j.val < 67 then
      (249010816912915302534702541363325184245760000:ℤ)
    else
      (8964389408864950891249291489079706632847360000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (322718018719138232084974493606869438782504960000:ℤ)
    else
      (11617848673888976355059081769847299796170178560000:ℤ))
    else
      (if j.val < 71 then
      (1029545910563764204861832759869440000:ℤ)
    else
      (if j.val < 72 then
      (37063652780295511375025979355299840000:ℤ)
    else
      (1334291500090638409500935256790794240000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (48034494003262982742033669244468592640000:ℤ)
    else
      (1729241784117467378713212092800869335040000:ℤ))
    else
      (if j.val < 76 then
      (62252704228228825633675635340831296061440000:ℤ)
    else
      (if j.val < 77 then
      (9265913195073877843756494838824960000:ℤ)
    else
      (333572875022659602375233814197698560000:ℤ))))))))
def rowRow34 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (6:ℤ)
    else
      (216:ℤ))
    else
      (if j.val < 3 then
      (7776:ℤ)
    else
      (279936:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (10077696:ℤ)
    else
      (362797056:ℤ))
    else
      (if j.val < 7 then
      (13060694016:ℤ)
    else
      (if j.val < 8 then
      (470184984576:ℤ)
    else
      (16926659444736:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (609359740010496:ℤ)
    else
      (54:ℤ))
    else
      (if j.val < 12 then
      (1944:ℤ)
    else
      (if j.val < 13 then
      (69984:ℤ)
    else
      (2519424:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (90699264:ℤ)
    else
      (3265173504:ℤ))
    else
      (if j.val < 17 then
      (486:ℤ)
    else
      (if j.val < 18 then
      (17496:ℤ)
    else
      (-1672151040:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-60197437440:ℤ)
    else
      (-2167107747840:ℤ))
    else
      (if j.val < 22 then
      (-78015878922240:ℤ)
    else
      (if j.val < 23 then
      (-2808571641200640:ℤ)
    else
      (-101108579083223040:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-3639908846996029440:ℤ)
    else
      (-131036718491857059840:ℤ))
    else
      (if j.val < 27 then
      (-15049359360:ℤ)
    else
      (if j.val < 28 then
      (-541776936960:ℤ)
    else
      (-19503969730560:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-702142910300160:ℤ)
    else
      (51779427788390400:ℤ))
    else
      (if j.val < 32 then
      (1864059400382054400:ℤ)
    else
      (if j.val < 33 then
      (67106138413753958400:ℤ)
    else
      (2415820982895142502400:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (86969555384225130086400:ℤ)
    else
      (3130903993832104683110400:ℤ))
    else
      (if j.val < 37 then
      (112712543777955768591974400:ℤ)
    else
      (if j.val < 38 then
      (4057651576006407669311078400:ℤ)
    else
      (146075456736230676095198822400:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (5258716442504304339427157606400:ℤ)
    else
      (466014850095513600:ℤ))
    else
      (if j.val < 42 then
      (16776534603438489600:ℤ)
    else
      (603955245723785625600:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (21742388846056282521600:ℤ)
    else
      (782725998458026170777600:ℤ))
    else
      (if j.val < 46 then
      (28178135944488942147993600:ℤ)
    else
      (if j.val < 47 then
      (4194133650859622400:ℤ)
    else
      (150988811430946406400:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-14430504004493651214336000:ℤ)
    else
      (-519498144161771443716096000:ℤ))
    else
      (if j.val < 51 then
      (-18701933189823771973779456000:ℤ)
    else
      (if j.val < 52 then
      (-673269594833655791056060416000:ℤ)
    else
      (-24237705414011608478018174976000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-872557394904417905208654299136000:ℤ)
    else
      (-31412066216559044587511554768896000:ℤ))
    else
      (if j.val < 56 then
      (-1130834383796125605150415971680256000:ℤ)
    else
      (if j.val < 57 then
      (-129874536040442860929024000:ℤ)
    else
      (-4675483297455942993444864000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-168317398708413947764015104000:ℤ)
    else
      (-6059426353502902119504543744000:ℤ))
    else
      (if j.val < 61 then
      (446851523682189325026837135360000:ℤ)
    else
      (if j.val < 62 then
      (16086654852558815700966136872960000:ℤ)
    else
      (579119574692117365234780927426560000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (20848304688916225148452113387356160000:ℤ)
    else
      (750538968800984105344276081944821760000:ℤ))
    else
      (if j.val < 66 then
      (27019402876835427792393938950013583360000:ℤ)
    else
      (if j.val < 67 then
      (972698503566075400526181802200489000960000:ℤ)
    else
      (35017146128378714418942544879217604034560000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (1260617260621633719081931615651833745244160000:ℤ)
    else
      (45382221382378813886949538163466014828789760000:ℤ))
    else
      (if j.val < 71 then
      (4021663713139703925241534218240000:ℤ)
    else
      (if j.val < 72 then
      (144779893673029341308695231856640000:ℤ)
    else
      (5212076172229056287113028346839040000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (187634742200246026336069020486205440000:ℤ)
    else
      (6754850719208856948098484737503395840000:ℤ))
    else
      (if j.val < 76 then
      (243174625891518850131545450550122250240000:ℤ)
    else
      (if j.val < 77 then
      (36194973418257335327173807964160000:ℤ)
    else
      (1303019043057264071778257086709760000:ℤ))))))))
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
      (36:ℤ))
    else
      (if j.val < 12 then
      (1296:ℤ)
    else
      (if j.val < 13 then
      (46656:ℤ)
    else
      (1679616:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (60466176:ℤ)
    else
      (2176782336:ℤ))
    else
      (if j.val < 17 then
      (648:ℤ)
    else
      (if j.val < 18 then
      (23328:ℤ)
    else
      (-1114767360:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-40131624960:ℤ)
    else
      (-1444738498560:ℤ))
    else
      (if j.val < 22 then
      (-52010585948160:ℤ)
    else
      (if j.val < 23 then
      (-1872381094133760:ℤ)
    else
      (-67405719388815360:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-2426605897997352960:ℤ)
    else
      (-87357812327904706560:ℤ))
    else
      (if j.val < 27 then
      (-30098718720:ℤ)
    else
      (if j.val < 28 then
      (-1083553873920:ℤ)
    else
      (-39007939461120:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-1404285820600320:ℤ)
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
      (1242706266921369600:ℤ))
    else
      (if j.val < 42 then
      (44737425609169305600:ℤ)
    else
      (1610547321930095001600:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (57979703589483420057600:ℤ)
    else
      (2087269329221403122073600:ℤ))
    else
      (if j.val < 46 then
      (75141695851970512394649600:ℤ)
    else
      (if j.val < 47 then
      (22368712804584652800:ℤ)
    else
      (805273660965047500800:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-38481344011983069904896000:ℤ)
    else
      (-1385328384431390516576256000:ℤ))
    else
      (if j.val < 51 then
      (-49871821839530058596745216000:ℤ)
    else
      (if j.val < 52 then
      (-1795385586223082109482827776000:ℤ)
    else
      (-64633881104030955941381799936000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-2326819719745114413889744797696000:ℤ)
    else
      (-83765509910824118900030812717056000:ℤ))
    else
      (if j.val < 56 then
      (-3015558356789668280401109257814016000:ℤ)
    else
      (if j.val < 57 then
      (-1038996288323542887432192000:ℤ)
    else
      (-37403866379647543947558912000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-1346539189667311582112120832000:ℤ)
    else
      (-48475410828023216956036349952000:ℤ))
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
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (42897746273490175202576364994560000:ℤ)
    else
      (if j.val < 72 then
      (1544318865845646307292749139804160000:ℤ)
    else
      (55595479170443267062538969032949760000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (2001437250135957614251402885186191360000:ℤ)
    else
      (72051741004894474113050503866702888960000:ℤ))
    else
      (if j.val < 76 then
      (2593862676176201068069818139201304002560000:ℤ)
    else
      (if j.val < 77 then
      (772159432922823153646374569902080000:ℤ)
    else
      (27797739585221633531269484516474880000:ℤ))))))))
def rowRow36 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (108:ℤ))
    else
      (if j.val < 3 then
      (6480:ℤ)
    else
      (326592:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (15116544:ℤ)
    else
      (665127936:ℤ))
    else
      (if j.val < 7 then
      (28298170368:ℤ)
    else
      (if j.val < 8 then
      (1175462461440:ℤ)
    else
      (47958868426752:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (1929639176699904:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 12 then
      (108:ℤ)
    else
      (if j.val < 13 then
      (6480:ℤ)
    else
      (326592:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (15116544:ℤ)
    else
      (665127936:ℤ))
    else
      (if j.val < 17 then
      (1:ℤ)
    else
      (if j.val < 18 then
      (108:ℤ)
    else
      (557383680:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (60197437440:ℤ)
    else
      (3611846246400:ℤ))
    else
      (if j.val < 22 then
      (182037050818560:ℤ)
    else
      (if j.val < 23 then
      (8425714923601920:ℤ)
    else
      (370731456638484480:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (15772938336982794240:ℤ)
    else
      (655183592459285299200:ℤ))
    else
      (if j.val < 27 then
      (557383680:ℤ)
    else
      (if j.val < 28 then
      (60197437440:ℤ)
    else
      (3611846246400:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (182037050818560:ℤ)
    else
      (310676566730342400:ℤ))
    else
      (if j.val < 32 then
      (33553069206876979200:ℤ)
    else
      (if j.val < 33 then
      (2013184152412618752000:ℤ)
    else
      (101464481281595985100800:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (4696355990748157024665600:ℤ)
    else
      (206639663592918909085286400:ℤ))
    else
      (if j.val < 37 then
      (8791578414680549950174003200:ℤ)
    else
      (if j.val < 38 then
      (365188641840576690237997056000:ℤ)
    else
      (14899696587095528961710279884800:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (599493674445490694694695967129600:ℤ)
    else
      (310676566730342400:ℤ))
    else
      (if j.val < 42 then
      (33553069206876979200:ℤ)
    else
      (2013184152412618752000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (101464481281595985100800:ℤ)
    else
      (4696355990748157024665600:ℤ))
    else
      (if j.val < 46 then
      (206639663592918909085286400:ℤ)
    else
      (if j.val < 47 then
      (310676566730342400:ℤ)
    else
      (33553069206876979200:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (173166048053923814572032000:ℤ)
    else
      (18701933189823771973779456000:ℤ))
    else
      (if j.val < 51 then
      (1122115991389426318426767360000:ℤ)
    else
      (if j.val < 52 then
      (56554645966027086448709074944000:ℤ)
    else
      (2617672184713253715625962897408000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (115177576127383163487542367485952000:ℤ)
    else
      (4900282329783210955651802543947776000:ℤ))
    else
      (if j.val < 56 then
      (203550189083302608927074874902446080000:ℤ)
    else
      (if j.val < 57 then
      (173166048053923814572032000:ℤ)
    else
      (18701933189823771973779456000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (1122115991389426318426767360000:ℤ)
    else
      (56554645966027086448709074944000:ℤ))
    else
      (if j.val < 61 then
      (96519929115352894205796821237760000:ℤ)
    else
      (if j.val < 62 then
      (10424152344458112574226056693678080000:ℤ)
    else
      (625449140667486754453563401620684800000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (31522636689641332424459595441682513920000:ℤ)
    else
      (1459047755349113100789272703300733501440000:ℤ))
    else
      (if j.val < 66 then
      (64198101235360976434727998945232274063360000:ℤ)
    else
      (if j.val < 67 then
      (2731337398013539724677518500578973114695680000:ℤ)
    else
      (113455553455947034717373845408665037071974400000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (4628986581002639016468852892673533512536555520000:ℤ)
    else
      (186248636553282652192040904622864524857353175040000:ℤ))
    else
      (if j.val < 71 then
      (96519929115352894205796821237760000:ℤ)
    else
      (if j.val < 72 then
      (10424152344458112574226056693678080000:ℤ)
    else
      (625449140667486754453563401620684800000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (31522636689641332424459595441682513920000:ℤ)
    else
      (1459047755349113100789272703300733501440000:ℤ))
    else
      (if j.val < 76 then
      (64198101235360976434727998945232274063360000:ℤ)
    else
      (if j.val < 77 then
      (96519929115352894205796821237760000:ℤ)
    else
      (10424152344458112574226056693678080000:ℤ))))))))
def rowRow37 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (108:ℤ))
    else
      (if j.val < 3 then
      (6480:ℤ)
    else
      (326592:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (15116544:ℤ)
    else
      (665127936:ℤ))
    else
      (if j.val < 7 then
      (28298170368:ℤ)
    else
      (if j.val < 8 then
      (1175462461440:ℤ)
    else
      (47958868426752:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (1929639176699904:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 12 then
      (972:ℤ)
    else
      (if j.val < 13 then
      (58320:ℤ)
    else
      (2939328:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (136048896:ℤ)
    else
      (5986151424:ℤ))
    else
      (if j.val < 17 then
      (81:ℤ)
    else
      (if j.val < 18 then
      (8748:ℤ)
    else
      (-557383680:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-60197437440:ℤ)
    else
      (-3611846246400:ℤ))
    else
      (if j.val < 22 then
      (-182037050818560:ℤ)
    else
      (if j.val < 23 then
      (-8425714923601920:ℤ)
    else
      (-370731456638484480:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-15772938336982794240:ℤ)
    else
      (-655183592459285299200:ℤ))
    else
      (if j.val < 27 then
      (-5016453120:ℤ)
    else
      (if j.val < 28 then
      (-541776936960:ℤ)
    else
      (-32506616217600:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-1638333457367040:ℤ)
    else
      (34519618525593600:ℤ))
    else
      (if j.val < 32 then
      (3728118800764108800:ℤ)
    else
      (if j.val < 33 then
      (223687128045846528000:ℤ)
    else
      (11273831253510665011200:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (521817332305350780518400:ℤ)
    else
      (22959962621435434342809600:ℤ))
    else
      (if j.val < 37 then
      (976842046075616661130444800:ℤ)
    else
      (if j.val < 38 then
      (40576515760064076693110784000:ℤ)
    else
      (1655521843010614329078919987200:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (66610408271721188299410663014400:ℤ)
    else
      (310676566730342400:ℤ))
    else
      (if j.val < 42 then
      (33553069206876979200:ℤ)
    else
      (2013184152412618752000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (101464481281595985100800:ℤ)
    else
      (4696355990748157024665600:ℤ))
    else
      (if j.val < 46 then
      (206639663592918909085286400:ℤ)
    else
      (if j.val < 47 then
      (2796089100573081600:ℤ)
    else
      (301977622861892812800:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-19240672005991534952448000:ℤ)
    else
      (-2077992576647085774864384000:ℤ))
    else
      (if j.val < 51 then
      (-124679554598825146491863040000:ℤ)
    else
      (if j.val < 52 then
      (-6283849551780787383189897216000:ℤ)
    else
      (-290852464968139301736218099712000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-12797508458598129276393596387328000:ℤ)
    else
      (-544475814420356772850200282660864000:ℤ))
    else
      (if j.val < 56 then
      (-22616687675922512103008319433605120000:ℤ)
    else
      (if j.val < 57 then
      (-173166048053923814572032000:ℤ)
    else
      (-18701933189823771973779456000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-1122115991389426318426767360000:ℤ)
    else
      (-56554645966027086448709074944000:ℤ))
    else
      (if j.val < 61 then
      (1191604063152504866738232360960000:ℤ)
    else
      (if j.val < 62 then
      (128693238820470525607729094983680000:ℤ)
    else
      (7721594329228231536463745699020800000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (389168354193102869437772783230648320000:ℤ)
    else
      (18012935251223618528262625966675722240000:ℤ))
    else
      (if j.val < 66 then
      (792569151053839215243555542533731778560000:ℤ)
    else
      (if j.val < 67 then
      (33720214790290613884907635809616952033280000:ℤ)
    else
      (1400685845135148576757701795168704161382400000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (57147982481514061931714233242883129784401920000:ℤ)
    else
      (2299365883373859903605443266948944751325347840000:ℤ))
    else
      (if j.val < 71 then
      (10724436568372543800644091248640000:ℤ)
    else
      (if j.val < 72 then
      (1158239149384234730469561854853120000:ℤ)
    else
      (69494348963054083828173711291187200000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (3502515187737925824939955049075834880000:ℤ)
    else
      (162116417261012566754363633700081500160000:ℤ))
    else
      (if j.val < 76 then
      (7133122359484552937191999882803586007040000:ℤ)
    else
      (if j.val < 77 then
      (96519929115352894205796821237760000:ℤ)
    else
      (10424152344458112574226056693678080000:ℤ))))))))
def rowRow38 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (8:ℤ)
    else
      (512:ℤ))
    else
      (if j.val < 3 then
      (32768:ℤ)
    else
      (2097152:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (134217728:ℤ)
    else
      (8589934592:ℤ))
    else
      (if j.val < 7 then
      (549755813888:ℤ)
    else
      (if j.val < 8 then
      (35184372088832:ℤ)
    else
      (2251799813685248:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (144115188075855872:ℤ)
    else
      (8:ℤ))
    else
      (if j.val < 12 then
      (512:ℤ)
    else
      (if j.val < 13 then
      (32768:ℤ)
    else
      (2097152:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (134217728:ℤ)
    else
      (8589934592:ℤ))
    else
      (if j.val < 17 then
      (8:ℤ)
    else
      (if j.val < 18 then
      (512:ℤ)
    else
      (-14863564800:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-951268147200:ℤ)
    else
      (-60881161420800:ℤ))
    else
      (if j.val < 22 then
      (-3896394330931200:ℤ)
    else
      (if j.val < 23 then
      (-249369237179596800:ℤ)
    else
      (-15959631179494195200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-1021416395487628492800:ℤ)
    else
      (-65370649311208223539200:ℤ))
    else
      (if j.val < 27 then
      (-14863564800:ℤ)
    else
      (if j.val < 28 then
      (-951268147200:ℤ)
    else
      (-60881161420800:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-3896394330931200:ℤ)
    else
      (27615694820474880000:ℤ))
    else
      (if j.val < 32 then
      (1767404468510392320000:ℤ)
    else
      (if j.val < 33 then
      (113113885984665108480000:ℤ)
    else
      (7239288703018566942720000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (463314476993188284334080000:ℤ)
    else
      (29652126527564050197381120000:ℤ))
    else
      (if j.val < 37 then
      (1897736097764099212632391680000:ℤ)
    else
      (if j.val < 38 then
      (121455110256902349608473067520000:ℤ)
    else
      (7773127056441750374942276321280000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (497480131612272023996305684561920000:ℤ)
    else
      (27615694820474880000:ℤ))
    else
      (if j.val < 42 then
      (1767404468510392320000:ℤ)
    else
      (113113885984665108480000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (7239288703018566942720000:ℤ)
    else
      (463314476993188284334080000:ℤ))
    else
      (if j.val < 46 then
      (29652126527564050197381120000:ℤ)
    else
      (if j.val < 47 then
      (27615694820474880000:ℤ)
    else
      (1767404468510392320000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-51308458682644093206528000000:ℤ)
    else
      (-3283741355689221965217792000000:ℤ))
    else
      (if j.val < 51 then
      (-210159446764110205773938688000000:ℤ)
    else
      (if j.val < 52 then
      (-13450204592903053169532076032000000:ℤ)
    else
      (-860813093945795402850052866048000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-55092038012530905782403383427072000000:ℤ)
    else
      (-3525890432801977970073816539332608000000:ℤ))
    else
      (if j.val < 56 then
      (-225656987699326590084724258517286912000000:ℤ)
    else
      (if j.val < 57 then
      (-51308458682644093206528000000:ℤ)
    else
      (-3283741355689221965217792000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-210159446764110205773938688000000:ℤ)
    else
      (-13450204592903053169532076032000000:ℤ))
    else
      (if j.val < 61 then
      (95328325052200389339058588876800000000:ℤ)
    else
      (if j.val < 62 then
      (6101012803340824917699749688115200000000:ℤ)
    else
      (390464819413812794732783980039372800000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (24989748442484018862898174722519859200000000:ℤ)
    else
      (1599343900318977207225483182241270988800000000:ℤ))
    else
      (if j.val < 66 then
      (102358009620414541262430923663441343283200000000:ℤ)
    else
      (if j.val < 67 then
      (6550912615706530640795579114460245970124800000000:ℤ)
    else
      (419258407405217961010917063325455742087987200000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (26832538073933949504698692052829167493631180800000000:ℤ)
    else
      (1717282436731772768300716291381066719592395571200000000:ℤ))
    else
      (if j.val < 71 then
      (95328325052200389339058588876800000000:ℤ)
    else
      (if j.val < 72 then
      (6101012803340824917699749688115200000000:ℤ)
    else
      (390464819413812794732783980039372800000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (24989748442484018862898174722519859200000000:ℤ)
    else
      (1599343900318977207225483182241270988800000000:ℤ))
    else
      (if j.val < 76 then
      (102358009620414541262430923663441343283200000000:ℤ)
    else
      (if j.val < 77 then
      (95328325052200389339058588876800000000:ℤ)
    else
      (6101012803340824917699749688115200000000:ℤ))))))))
def rowRow39 (j : Fin 78) : ℤ :=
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
      (8:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (512:ℤ)
    else
      (32768:ℤ))
    else
      (if j.val < 22 then
      (2097152:ℤ)
    else
      (if j.val < 23 then
      (134217728:ℤ)
    else
      (8589934592:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (549755813888:ℤ)
    else
      (35184372088832:ℤ))
    else
      (if j.val < 27 then
      (8:ℤ)
    else
      (if j.val < 28 then
      (512:ℤ)
    else
      (32768:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (2097152:ℤ)
    else
      (-29727129600:ℤ))
    else
      (if j.val < 32 then
      (-1902536294400:ℤ)
    else
      (if j.val < 33 then
      (-121762322841600:ℤ)
    else
      (-7792788661862400:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (-498738474359193600:ℤ)
    else
      (-31919262358988390400:ℤ))
    else
      (if j.val < 37 then
      (-2042832790975256985600:ℤ)
    else
      (if j.val < 38 then
      (-130741298622416447078400:ℤ)
    else
      (-8367443111834652613017600:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (-535516359157417767233126400:ℤ)
    else
      (-29727129600:ℤ))
    else
      (if j.val < 42 then
      (-1902536294400:ℤ)
    else
      (-121762322841600:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (-7792788661862400:ℤ)
    else
      (-498738474359193600:ℤ))
    else
      (if j.val < 46 then
      (-31919262358988390400:ℤ)
    else
      (if j.val < 47 then
      (-29727129600:ℤ)
    else
      (-1902536294400:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (82847084461424640000:ℤ)
    else
      (5302213405531176960000:ℤ))
    else
      (if j.val < 51 then
      (339341657953995325440000:ℤ)
    else
      (if j.val < 52 then
      (21717866109055700828160000:ℤ)
    else
      (1389943430979564853002240000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (88956379582692150592143360000:ℤ)
    else
      (5693208293292297637897175040000:ℤ))
    else
      (if j.val < 56 then
      (364365330770707048825419202560000:ℤ)
    else
      (if j.val < 57 then
      (82847084461424640000:ℤ)
    else
      (5302213405531176960000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (339341657953995325440000:ℤ)
    else
      (21717866109055700828160000:ℤ))
    else
      (if j.val < 61 then
      (-205233834730576372826112000000:ℤ)
    else
      (if j.val < 62 then
      (-13134965422756887860871168000000:ℤ)
    else
      (-840637787056440823095754752000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (-53800818371612212678128304128000000:ℤ)
    else
      (-3443252375783181611400211464192000000:ℤ))
    else
      (if j.val < 66 then
      (-220368152050123623129613533708288000000:ℤ)
    else
      (if j.val < 67 then
      (-14103561731207911880295266157330432000000:ℤ)
    else
      (-902627950797306360338897034069147648000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (-57768188851027607061689410180425449472000000:ℤ)
    else
      (-3697164086465766851948122251547228766208000000:ℤ))
    else
      (if j.val < 71 then
      (-205233834730576372826112000000:ℤ)
    else
      (if j.val < 72 then
      (-13134965422756887860871168000000:ℤ)
    else
      (-840637787056440823095754752000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (-53800818371612212678128304128000000:ℤ)
    else
      (-3443252375783181611400211464192000000:ℤ))
    else
      (if j.val < 76 then
      (-220368152050123623129613533708288000000:ℤ)
    else
      (if j.val < 77 then
      (-205233834730576372826112000000:ℤ)
    else
      (-13134965422756887860871168000000:ℤ))))))))
def rowRow40 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (8:ℤ)
    else
      (512:ℤ))
    else
      (if j.val < 3 then
      (32768:ℤ)
    else
      (2097152:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (134217728:ℤ)
    else
      (8589934592:ℤ))
    else
      (if j.val < 7 then
      (549755813888:ℤ)
    else
      (if j.val < 8 then
      (35184372088832:ℤ)
    else
      (2251799813685248:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (144115188075855872:ℤ)
    else
      (8:ℤ))
    else
      (if j.val < 12 then
      (512:ℤ)
    else
      (if j.val < 13 then
      (32768:ℤ)
    else
      (2097152:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (134217728:ℤ)
    else
      (8589934592:ℤ))
    else
      (if j.val < 17 then
      (8:ℤ)
    else
      (if j.val < 18 then
      (512:ℤ)
    else
      (-29727129600:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-1902536294400:ℤ)
    else
      (-121762322841600:ℤ))
    else
      (if j.val < 22 then
      (-7792788661862400:ℤ)
    else
      (if j.val < 23 then
      (-498738474359193600:ℤ)
    else
      (-31919262358988390400:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-2042832790975256985600:ℤ)
    else
      (-130741298622416447078400:ℤ))
    else
      (if j.val < 27 then
      (-29727129600:ℤ)
    else
      (if j.val < 28 then
      (-1902536294400:ℤ)
    else
      (-121762322841600:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-7792788661862400:ℤ)
    else
      (110462779281899520000:ℤ))
    else
      (if j.val < 32 then
      (7069617874041569280000:ℤ)
    else
      (if j.val < 33 then
      (452455543938660433920000:ℤ)
    else
      (28957154812074267770880000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (1853257907972753137336320000:ℤ)
    else
      (118608506110256200789524480000:ℤ))
    else
      (if j.val < 37 then
      (7590944391056396850529566720000:ℤ)
    else
      (if j.val < 38 then
      (485820441027609398433892270080000:ℤ)
    else
      (31092508225767001499769105285120000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (1989920526449088095985222738247680000:ℤ)
    else
      (110462779281899520000:ℤ))
    else
      (if j.val < 42 then
      (7069617874041569280000:ℤ)
    else
      (452455543938660433920000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (28957154812074267770880000:ℤ)
    else
      (1853257907972753137336320000:ℤ))
    else
      (if j.val < 46 then
      (118608506110256200789524480000:ℤ)
    else
      (if j.val < 47 then
      (110462779281899520000:ℤ)
    else
      (7069617874041569280000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-410467669461152745652224000000:ℤ)
    else
      (-26269930845513775721742336000000:ℤ))
    else
      (if j.val < 51 then
      (-1681275574112881646191509504000000:ℤ)
    else
      (if j.val < 52 then
      (-107601636743224425356256608256000000:ℤ)
    else
      (-6886504751566363222800422928384000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-440736304100247246259227067416576000000:ℤ)
    else
      (-28207123462415823760590532314660864000000:ℤ))
    else
      (if j.val < 56 then
      (-1805255901594612720677794068138295296000000:ℤ)
    else
      (if j.val < 57 then
      (-410467669461152745652224000000:ℤ)
    else
      (-26269930845513775721742336000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-1681275574112881646191509504000000:ℤ)
    else
      (-107601636743224425356256608256000000:ℤ))
    else
      (if j.val < 61 then
      (1525253200835206229424937422028800000000:ℤ)
    else
      (if j.val < 62 then
      (97616204853453198683195995009843200000000:ℤ)
    else
      (6247437110621004715724543680629964800000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (399835975079744301806370795560317747200000000:ℤ)
    else
      (25589502405103635315607730915860335820800000000:ℤ))
    else
      (if j.val < 66 then
      (1637728153926632660198894778615061492531200000000:ℤ)
    else
      (if j.val < 67 then
      (104814601851304490252729265831363935521996800000000:ℤ)
    else
      (6708134518483487376174673013207291873407795200000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (429320609182943192075179072845266679898098892800000000:ℤ)
    else
      (27476518987708364292811460662097067513478329139200000000:ℤ))
    else
      (if j.val < 71 then
      (1525253200835206229424937422028800000000:ℤ)
    else
      (if j.val < 72 then
      (97616204853453198683195995009843200000000:ℤ)
    else
      (6247437110621004715724543680629964800000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (399835975079744301806370795560317747200000000:ℤ)
    else
      (25589502405103635315607730915860335820800000000:ℤ))
    else
      (if j.val < 76 then
      (1637728153926632660198894778615061492531200000000:ℤ)
    else
      (if j.val < 77 then
      (1525253200835206229424937422028800000000:ℤ)
    else
      (97616204853453198683195995009843200000000:ℤ))))))))
def rowRow41 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (8:ℤ)
    else
      (512:ℤ))
    else
      (if j.val < 3 then
      (32768:ℤ)
    else
      (2097152:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (134217728:ℤ)
    else
      (8589934592:ℤ))
    else
      (if j.val < 7 then
      (549755813888:ℤ)
    else
      (if j.val < 8 then
      (35184372088832:ℤ)
    else
      (2251799813685248:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (144115188075855872:ℤ)
    else
      (8:ℤ))
    else
      (if j.val < 12 then
      (512:ℤ)
    else
      (if j.val < 13 then
      (32768:ℤ)
    else
      (2097152:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (134217728:ℤ)
    else
      (8589934592:ℤ))
    else
      (if j.val < 17 then
      (8:ℤ)
    else
      (if j.val < 18 then
      (512:ℤ)
    else
      (-7431782400:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-475634073600:ℤ)
    else
      (-30440580710400:ℤ))
    else
      (if j.val < 22 then
      (-1948197165465600:ℤ)
    else
      (if j.val < 23 then
      (-124684618589798400:ℤ)
    else
      (-7979815589747097600:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-510708197743814246400:ℤ)
    else
      (-32685324655604111769600:ℤ))
    else
      (if j.val < 27 then
      (-7431782400:ℤ)
    else
      (if j.val < 28 then
      (-475634073600:ℤ)
    else
      (-30440580710400:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-1948197165465600:ℤ)
    else
      (6903923705118720000:ℤ))
    else
      (if j.val < 32 then
      (441851117127598080000:ℤ)
    else
      (if j.val < 33 then
      (28278471496166277120000:ℤ)
    else
      (1809822175754641735680000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (115828619248297071083520000:ℤ)
    else
      (7413031631891012549345280000:ℤ))
    else
      (if j.val < 37 then
      (474434024441024803158097920000:ℤ)
    else
      (if j.val < 38 then
      (30363777564225587402118266880000:ℤ)
    else
      (1943281764110437593735569080320000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (124370032903068005999076421140480000:ℤ)
    else
      (6903923705118720000:ℤ))
    else
      (if j.val < 42 then
      (441851117127598080000:ℤ)
    else
      (28278471496166277120000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (1809822175754641735680000:ℤ)
    else
      (115828619248297071083520000:ℤ))
    else
      (if j.val < 46 then
      (7413031631891012549345280000:ℤ)
    else
      (if j.val < 47 then
      (6903923705118720000:ℤ)
    else
      (441851117127598080000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-6413557335330511650816000000:ℤ)
    else
      (-410467669461152745652224000000:ℤ))
    else
      (if j.val < 51 then
      (-26269930845513775721742336000000:ℤ)
    else
      (if j.val < 52 then
      (-1681275574112881646191509504000000:ℤ)
    else
      (-107601636743224425356256608256000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-6886504751566363222800422928384000000:ℤ)
    else
      (-440736304100247246259227067416576000000:ℤ))
    else
      (if j.val < 56 then
      (-28207123462415823760590532314660864000000:ℤ)
    else
      (if j.val < 57 then
      (-6413557335330511650816000000:ℤ)
    else
      (-410467669461152745652224000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-26269930845513775721742336000000:ℤ)
    else
      (-1681275574112881646191509504000000:ℤ))
    else
      (if j.val < 61 then
      (5958020315762524333691161804800000000:ℤ)
    else
      (if j.val < 62 then
      (381313300208801557356234355507200000000:ℤ)
    else
      (24404051213363299670798998752460800000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (1561859277655251178931135920157491200000000:ℤ)
    else
      (99958993769936075451592698890079436800000000:ℤ))
    else
      (if j.val < 66 then
      (6397375601275908828901932728965083955200000000:ℤ)
    else
      (if j.val < 67 then
      (409432038481658165049723694653765373132800000000:ℤ)
    else
      (26203650462826122563182316457840983880499200000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (1677033629620871844043668253301822968351948800000000:ℤ)
    else
      (107330152295735798018794768211316669974524723200000000:ℤ))
    else
      (if j.val < 71 then
      (5958020315762524333691161804800000000:ℤ)
    else
      (if j.val < 72 then
      (381313300208801557356234355507200000000:ℤ)
    else
      (24404051213363299670798998752460800000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (1561859277655251178931135920157491200000000:ℤ)
    else
      (99958993769936075451592698890079436800000000:ℤ))
    else
      (if j.val < 76 then
      (6397375601275908828901932728965083955200000000:ℤ)
    else
      (if j.val < 77 then
      (5958020315762524333691161804800000000:ℤ)
    else
      (381313300208801557356234355507200000000:ℤ))))))))
def rowRow42 (j : Fin 78) : ℤ :=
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
      (16:ℤ))
    else
      (if j.val < 12 then
      (1024:ℤ)
    else
      (if j.val < 13 then
      (65536:ℤ)
    else
      (4194304:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (268435456:ℤ)
    else
      (17179869184:ℤ))
    else
      (if j.val < 17 then
      (32:ℤ)
    else
      (if j.val < 18 then
      (2048:ℤ)
    else
      (-14863564800:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-951268147200:ℤ)
    else
      (-60881161420800:ℤ))
    else
      (if j.val < 22 then
      (-3896394330931200:ℤ)
    else
      (if j.val < 23 then
      (-249369237179596800:ℤ)
    else
      (-15959631179494195200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-1021416395487628492800:ℤ)
    else
      (-65370649311208223539200:ℤ))
    else
      (if j.val < 27 then
      (-44590694400:ℤ)
    else
      (if j.val < 28 then
      (-2853804441600:ℤ)
    else
      (-182643484262400:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-11689182992793600:ℤ)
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
      (55231389640949760000:ℤ))
    else
      (if j.val < 42 then
      (3534808937020784640000:ℤ)
    else
      (226227771969330216960000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (14478577406037133885440000:ℤ)
    else
      (926628953986376568668160000:ℤ))
    else
      (if j.val < 46 then
      (59304253055128100394762240000:ℤ)
    else
      (if j.val < 47 then
      (110462779281899520000:ℤ)
    else
      (7069617874041569280000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-51308458682644093206528000000:ℤ)
    else
      (-3283741355689221965217792000000:ℤ))
    else
      (if j.val < 51 then
      (-210159446764110205773938688000000:ℤ)
    else
      (if j.val < 52 then
      (-13450204592903053169532076032000000:ℤ)
    else
      (-860813093945795402850052866048000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-55092038012530905782403383427072000000:ℤ)
    else
      (-3525890432801977970073816539332608000000:ℤ))
    else
      (if j.val < 56 then
      (-225656987699326590084724258517286912000000:ℤ)
    else
      (if j.val < 57 then
      (-153925376047932279619584000000:ℤ)
    else
      (-9851224067067665895653376000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-630478340292330617321816064000000:ℤ)
    else
      (-40350613778709159508596228096000000:ℤ))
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
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (190656650104400778678117177753600000000:ℤ)
    else
      (if j.val < 72 then
      (12202025606681649835399499376230400000000:ℤ)
    else
      (780929638827625589465567960078745600000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (49979496884968037725796349445039718400000000:ℤ)
    else
      (3198687800637954414450966364482541977600000000:ℤ))
    else
      (if j.val < 76 then
      (204716019240829082524861847326882686566400000000:ℤ)
    else
      (if j.val < 77 then
      (381313300208801557356234355507200000000:ℤ)
    else
      (24404051213363299670798998752460800000000:ℤ))))))))
def rowRow43 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (8:ℤ)
    else
      (512:ℤ))
    else
      (if j.val < 3 then
      (32768:ℤ)
    else
      (2097152:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (134217728:ℤ)
    else
      (8589934592:ℤ))
    else
      (if j.val < 7 then
      (549755813888:ℤ)
    else
      (if j.val < 8 then
      (35184372088832:ℤ)
    else
      (2251799813685248:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (144115188075855872:ℤ)
    else
      (72:ℤ))
    else
      (if j.val < 12 then
      (4608:ℤ)
    else
      (if j.val < 13 then
      (294912:ℤ)
    else
      (18874368:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (1207959552:ℤ)
    else
      (77309411328:ℤ))
    else
      (if j.val < 17 then
      (648:ℤ)
    else
      (if j.val < 18 then
      (41472:ℤ)
    else
      (14863564800:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (951268147200:ℤ)
    else
      (60881161420800:ℤ))
    else
      (if j.val < 22 then
      (3896394330931200:ℤ)
    else
      (if j.val < 23 then
      (249369237179596800:ℤ)
    else
      (15959631179494195200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (1021416395487628492800:ℤ)
    else
      (65370649311208223539200:ℤ))
    else
      (if j.val < 27 then
      (133772083200:ℤ)
    else
      (if j.val < 28 then
      (8561413324800:ℤ)
    else
      (547930452787200:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (35067548978380800:ℤ)
    else
      (3068410535608320000:ℤ))
    else
      (if j.val < 32 then
      (196378274278932480000:ℤ)
    else
      (if j.val < 33 then
      (12568209553851678720000:ℤ)
    else
      (804365411446507438080000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (51479386332576476037120000:ℤ)
    else
      (3294680725284894466375680000:ℤ))
    else
      (if j.val < 37 then
      (210859566418233245848043520000:ℤ)
    else
      (if j.val < 38 then
      (13495012250766927734274785280000:ℤ)
    else
      (863680784049083374993586257920000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (55275570179141335999589520506880000:ℤ)
    else
      (27615694820474880000:ℤ))
    else
      (if j.val < 42 then
      (1767404468510392320000:ℤ)
    else
      (113113885984665108480000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (7239288703018566942720000:ℤ)
    else
      (463314476993188284334080000:ℤ))
    else
      (if j.val < 46 then
      (29652126527564050197381120000:ℤ)
    else
      (if j.val < 47 then
      (248541253384273920000:ℤ)
    else
      (15906640216593530880000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (5700939853627121467392000000:ℤ)
    else
      (364860150632135773913088000000:ℤ))
    else
      (if j.val < 51 then
      (23351049640456689530437632000000:ℤ)
    else
      (if j.val < 52 then
      (1494467176989228129948008448000000:ℤ)
    else
      (95645899327310600316672540672000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (6121337556947878420267042603008000000:ℤ)
    else
      (391765603644664218897090726592512000000:ℤ))
    else
      (if j.val < 56 then
      (25072998633258510009413806501920768000000:ℤ)
    else
      (if j.val < 57 then
      (51308458682644093206528000000:ℤ)
    else
      (3283741355689221965217792000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (210159446764110205773938688000000:ℤ)
    else
      (13450204592903053169532076032000000:ℤ))
    else
      (if j.val < 61 then
      (1176892901879017152334056652800000000:ℤ)
    else
      (if j.val < 62 then
      (75321145720257097749379625779200000000:ℤ)
    else
      (4820553326096454255960296049868800000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (308515412870173072381458947191603200000000:ℤ)
    else
      (19744986423691076632413372620262604800000000:ℤ))
    else
      (if j.val < 66 then
      (1263679131116228904474455847696806707200000000:ℤ)
    else
      (if j.val < 67 then
      (80875464391438649886365174252595629260800000000:ℤ)
    else
      (5176029721052073592727371152166120272691200000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (331265902147332709934551753738631697452236800000000:ℤ)
    else
      (21201017737429293435811312239272428636943155200000000:ℤ))
    else
      (if j.val < 71 then
      (10592036116911154371006509875200000000:ℤ)
    else
      (if j.val < 72 then
      (677890311482313879744416632012800000000:ℤ)
    else
      (43384979934868088303642664448819200000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (2776638715831557651433130524724428800000000:ℤ)
    else
      (177704877813219689691720353582363443200000000:ℤ))
    else
      (if j.val < 76 then
      (11373112180046060140270102629271260364800000000:ℤ)
    else
      (if j.val < 77 then
      (95328325052200389339058588876800000000:ℤ)
    else
      (6101012803340824917699749688115200000000:ℤ))))))))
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
      (24:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (1536:ℤ)
    else
      (98304:ℤ))
    else
      (if j.val < 22 then
      (6291456:ℤ)
    else
      (if j.val < 23 then
      (402653184:ℤ)
    else
      (25769803776:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (1649267441664:ℤ)
    else
      (105553116266496:ℤ))
    else
      (if j.val < 27 then
      (216:ℤ)
    else
      (if j.val < 28 then
      (13824:ℤ)
    else
      (884736:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (56623104:ℤ)
    else
      (9909043200:ℤ))
    else
      (if j.val < 32 then
      (634178764800:ℤ)
    else
      (if j.val < 33 then
      (40587440947200:ℤ)
    else
      (2597596220620800:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (166246158119731200:ℤ)
    else
      (10639754119662796800:ℤ))
    else
      (if j.val < 37 then
      (680944263658418995200:ℤ)
    else
      (if j.val < 38 then
      (43580432874138815692800:ℤ)
    else
      (2789147703944884204339200:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (178505453052472589077708800:ℤ)
    else
      (89181388800:ℤ))
    else
      (if j.val < 42 then
      (5707608883200:ℤ)
    else
      (365286968524800:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (23378365985587200:ℤ)
    else
      (1496215423077580800:ℤ))
    else
      (if j.val < 46 then
      (95757787076965171200:ℤ)
    else
      (if j.val < 47 then
      (802632499200:ℤ)
    else
      (51368479948800:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (27615694820474880000:ℤ)
    else
      (1767404468510392320000:ℤ))
    else
      (if j.val < 51 then
      (113113885984665108480000:ℤ)
    else
      (if j.val < 52 then
      (7239288703018566942720000:ℤ)
    else
      (463314476993188284334080000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (29652126527564050197381120000:ℤ)
    else
      (1897736097764099212632391680000:ℤ))
    else
      (if j.val < 56 then
      (121455110256902349608473067520000:ℤ)
    else
      (if j.val < 57 then
      (248541253384273920000:ℤ)
    else
      (15906640216593530880000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (1018024973861985976320000:ℤ)
    else
      (65153598327167102484480000:ℤ))
    else
      (if j.val < 61 then
      (7601253138169495289856000000:ℤ)
    else
      (if j.val < 62 then
      (486480200842847698550784000000:ℤ)
    else
      (31134732853942252707250176000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (1992622902652304173264011264000000:ℤ)
    else
      (127527865769747467088896720896000000:ℤ))
    else
      (if j.val < 66 then
      (8161783409263837893689390137344000000:ℤ)
    else
      (if j.val < 67 then
      (522354138192885625196120968790016000000:ℤ)
    else
      (33430664844344680012551742002561024000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (2139562550038059520803311488163905536000000:ℤ)
    else
      (136932003202435809331411935242489954304000000:ℤ))
    else
      (if j.val < 71 then
      (68411278243525457608704000000:ℤ)
    else
      (if j.val < 72 then
      (4378321807585629286957056000000:ℤ)
    else
      (280212595685480274365251584000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (17933606123870737559376101376000000:ℤ)
    else
      (1147750791927727203800070488064000000:ℤ))
    else
      (if j.val < 76 then
      (73456050683374541043204511236096000000:ℤ)
    else
      (if j.val < 77 then
      (615701504191729118478336000000:ℤ)
    else
      (39404896268270663582613504000000:ℤ))))))))
def rowRow45 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (8:ℤ)
    else
      (512:ℤ))
    else
      (if j.val < 3 then
      (32768:ℤ)
    else
      (2097152:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (134217728:ℤ)
    else
      (8589934592:ℤ))
    else
      (if j.val < 7 then
      (549755813888:ℤ)
    else
      (if j.val < 8 then
      (35184372088832:ℤ)
    else
      (2251799813685248:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (144115188075855872:ℤ)
    else
      (72:ℤ))
    else
      (if j.val < 12 then
      (4608:ℤ)
    else
      (if j.val < 13 then
      (294912:ℤ)
    else
      (18874368:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (1207959552:ℤ)
    else
      (77309411328:ℤ))
    else
      (if j.val < 17 then
      (648:ℤ)
    else
      (if j.val < 18 then
      (41472:ℤ)
    else
      (29727129600:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (1902536294400:ℤ)
    else
      (121762322841600:ℤ))
    else
      (if j.val < 22 then
      (7792788661862400:ℤ)
    else
      (if j.val < 23 then
      (498738474359193600:ℤ)
    else
      (31919262358988390400:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (2042832790975256985600:ℤ)
    else
      (130741298622416447078400:ℤ))
    else
      (if j.val < 27 then
      (267544166400:ℤ)
    else
      (if j.val < 28 then
      (17122826649600:ℤ)
    else
      (1095860905574400:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (70135097956761600:ℤ)
    else
      (12273642142433280000:ℤ))
    else
      (if j.val < 32 then
      (785513097115729920000:ℤ)
    else
      (if j.val < 33 then
      (50272838215406714880000:ℤ)
    else
      (3217461645786029752320000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (205917545330305904148480000:ℤ)
    else
      (13178722901139577865502720000:ℤ))
    else
      (if j.val < 37 then
      (843438265672932983392174080000:ℤ)
    else
      (if j.val < 38 then
      (53980049003067710937099141120000:ℤ)
    else
      (3454723136196333499974345031680000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (221102280716565343998358082027520000:ℤ)
    else
      (110462779281899520000:ℤ))
    else
      (if j.val < 42 then
      (7069617874041569280000:ℤ)
    else
      (452455543938660433920000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (28957154812074267770880000:ℤ)
    else
      (1853257907972753137336320000:ℤ))
    else
      (if j.val < 46 then
      (118608506110256200789524480000:ℤ)
    else
      (if j.val < 47 then
      (994165013537095680000:ℤ)
    else
      (63626560866374123520000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (45607518829016971739136000000:ℤ)
    else
      (2918881205057086191304704000000:ℤ))
    else
      (if j.val < 51 then
      (186808397123653516243501056000000:ℤ)
    else
      (if j.val < 52 then
      (11955737415913825039584067584000000:ℤ)
    else
      (765167194618484802533380325376000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (48970700455583027362136340824064000000:ℤ)
    else
      (3134124829157313751176725812740096000000:ℤ))
    else
      (if j.val < 56 then
      (200583989066068080075310452015366144000000:ℤ)
    else
      (if j.val < 57 then
      (410467669461152745652224000000:ℤ)
    else
      (26269930845513775721742336000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (1681275574112881646191509504000000:ℤ)
    else
      (107601636743224425356256608256000000:ℤ))
    else
      (if j.val < 61 then
      (18830286430064274437344906444800000000:ℤ)
    else
      (if j.val < 62 then
      (1205138331524113563990074012467200000000:ℤ)
    else
      (77128853217543268095364736797900800000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (4936246605922769158103343155065651200000000:ℤ)
    else
      (315919782779057226118613961924201676800000000:ℤ))
    else
      (if j.val < 66 then
      (20218866097859662471591293563148907315200000000:ℤ)
    else
      (if j.val < 67 then
      (1294007430263018398181842788041530068172800000000:ℤ)
    else
      (82816475536833177483637938434657924363059200000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (5300254434357323358952828059818107159235788800000000:ℤ)
    else
      (339216283798868694972980995828358858191090483200000000:ℤ))
    else
      (if j.val < 71 then
      (169472577870578469936104158003200000000:ℤ)
    else
      (if j.val < 72 then
      (10846244983717022075910666112204800000000:ℤ)
    else
      (694159678957889412858282631181107200000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (44426219453304922422930088395590860800000000:ℤ)
    else
      (2843278045011515035067525657317815091200000000:ℤ))
    else
      (if j.val < 76 then
      (181969794880736962244321642068340165836800000000:ℤ)
    else
      (if j.val < 77 then
      (1525253200835206229424937422028800000000:ℤ)
    else
      (97616204853453198683195995009843200000000:ℤ))))))))
def rowRow46 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (8:ℤ)
    else
      (512:ℤ))
    else
      (if j.val < 3 then
      (32768:ℤ)
    else
      (2097152:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (134217728:ℤ)
    else
      (8589934592:ℤ))
    else
      (if j.val < 7 then
      (549755813888:ℤ)
    else
      (if j.val < 8 then
      (35184372088832:ℤ)
    else
      (2251799813685248:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (144115188075855872:ℤ)
    else
      (72:ℤ))
    else
      (if j.val < 12 then
      (4608:ℤ)
    else
      (if j.val < 13 then
      (294912:ℤ)
    else
      (18874368:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (1207959552:ℤ)
    else
      (77309411328:ℤ))
    else
      (if j.val < 17 then
      (648:ℤ)
    else
      (if j.val < 18 then
      (41472:ℤ)
    else
      (7431782400:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (475634073600:ℤ)
    else
      (30440580710400:ℤ))
    else
      (if j.val < 22 then
      (1948197165465600:ℤ)
    else
      (if j.val < 23 then
      (124684618589798400:ℤ)
    else
      (7979815589747097600:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (510708197743814246400:ℤ)
    else
      (32685324655604111769600:ℤ))
    else
      (if j.val < 27 then
      (66886041600:ℤ)
    else
      (if j.val < 28 then
      (4280706662400:ℤ)
    else
      (273965226393600:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (17533774489190400:ℤ)
    else
      (767102633902080000:ℤ))
    else
      (if j.val < 32 then
      (49094568569733120000:ℤ)
    else
      (if j.val < 33 then
      (3142052388462919680000:ℤ)
    else
      (201091352861626859520000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (12869846583144119009280000:ℤ)
    else
      (823670181321223616593920000:ℤ))
    else
      (if j.val < 37 then
      (52714891604558311462010880000:ℤ)
    else
      (if j.val < 38 then
      (3373753062691731933568696320000:ℤ)
    else
      (215920196012270843748396564480000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (13818892544785333999897380126720000:ℤ)
    else
      (6903923705118720000:ℤ))
    else
      (if j.val < 42 then
      (441851117127598080000:ℤ)
    else
      (28278471496166277120000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (1809822175754641735680000:ℤ)
    else
      (115828619248297071083520000:ℤ))
    else
      (if j.val < 46 then
      (7413031631891012549345280000:ℤ)
    else
      (if j.val < 47 then
      (62135313346068480000:ℤ)
    else
      (3976660054148382720000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (712617481703390183424000000:ℤ)
    else
      (45607518829016971739136000000:ℤ))
    else
      (if j.val < 51 then
      (2918881205057086191304704000000:ℤ)
    else
      (if j.val < 52 then
      (186808397123653516243501056000000:ℤ)
    else
      (11955737415913825039584067584000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (765167194618484802533380325376000000:ℤ)
    else
      (48970700455583027362136340824064000000:ℤ))
    else
      (if j.val < 56 then
      (3134124829157313751176725812740096000000:ℤ)
    else
      (if j.val < 57 then
      (6413557335330511650816000000:ℤ)
    else
      (410467669461152745652224000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (26269930845513775721742336000000:ℤ)
    else
      (1681275574112881646191509504000000:ℤ))
    else
      (if j.val < 61 then
      (73555806367438572020878540800000000:ℤ)
    else
      (if j.val < 62 then
      (4707571607516068609336226611200000000:ℤ)
    else
      (301284582881028390997518503116800000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (19282213304385817023841184199475200000000:ℤ)
    else
      (1234061651480692289525835788766412800000000:ℤ))
    else
      (if j.val < 66 then
      (78979945694764306529653490481050419200000000:ℤ)
    else
      (if j.val < 67 then
      (5054716524464915617897823390787226828800000000:ℤ)
    else
      (323501857565754599545460697010382517043200000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (20704118884208294370909484608664481090764800000000:ℤ)
    else
      (1325063608589330839738207014954526789808947200000000:ℤ))
    else
      (if j.val < 71 then
      (662002257306947148187906867200000000:ℤ)
    else
      (if j.val < 72 then
      (42368144467644617484026039500800000000:ℤ)
    else
      (2711561245929255518977666528051200000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (173539919739472353214570657795276800000000:ℤ)
    else
      (11106554863326230605732522098897715200000000:ℤ))
    else
      (if j.val < 76 then
      (710819511252878758766881414329453772800000000:ℤ)
    else
      (if j.val < 77 then
      (5958020315762524333691161804800000000:ℤ)
    else
      (381313300208801557356234355507200000000:ℤ))))))))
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
      (48:ℤ))
    else
      (if j.val < 12 then
      (3072:ℤ)
    else
      (if j.val < 13 then
      (196608:ℤ)
    else
      (12582912:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (805306368:ℤ)
    else
      (51539607552:ℤ))
    else
      (if j.val < 17 then
      (864:ℤ)
    else
      (if j.val < 18 then
      (55296:ℤ)
    else
      (4954521600:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (317089382400:ℤ)
    else
      (20293720473600:ℤ))
    else
      (if j.val < 22 then
      (1298798110310400:ℤ)
    else
      (if j.val < 23 then
      (83123079059865600:ℤ)
    else
      (5319877059831398400:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (340472131829209497600:ℤ)
    else
      (21790216437069407846400:ℤ))
    else
      (if j.val < 27 then
      (133772083200:ℤ)
    else
      (if j.val < 28 then
      (8561413324800:ℤ)
    else
      (547930452787200:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (35067548978380800:ℤ)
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
      (18410463213649920000:ℤ))
    else
      (if j.val < 42 then
      (1178269645673594880000:ℤ)
    else
      (75409257323110072320000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (4826192468679044628480000:ℤ)
    else
      (308876317995458856222720000:ℤ))
    else
      (if j.val < 46 then
      (19768084351709366798254080000:ℤ)
    else
      (if j.val < 47 then
      (331388337845698560000:ℤ)
    else
      (21208853622124707840000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (1900313284542373822464000000:ℤ)
    else
      (121620050210711924637696000000:ℤ))
    else
      (if j.val < 51 then
      (7783683213485563176812544000000:ℤ)
    else
      (if j.val < 52 then
      (498155725663076043316002816000000:ℤ)
    else
      (31881966442436866772224180224000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (2040445852315959473422347534336000000:ℤ)
    else
      (130588534548221406299030242197504000000:ℤ))
    else
      (if j.val < 56 then
      (8357666211086170003137935500640256000000:ℤ)
    else
      (if j.val < 57 then
      (51308458682644093206528000000:ℤ)
    else
      (3283741355689221965217792000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (210159446764110205773938688000000:ℤ)
    else
      (13450204592903053169532076032000000:ℤ))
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
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 71 then
      (7061357411274102914004339916800000000:ℤ)
    else
      (if j.val < 72 then
      (451926874321542586496277754675200000000:ℤ)
    else
      (28923319956578725535761776299212800000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (1851092477221038434288753683149619200000000:ℤ)
    else
      (118469918542146459794480235721575628800000000:ℤ))
    else
      (if j.val < 76 then
      (7582074786697373426846735086180840243200000000:ℤ)
    else
      (if j.val < 77 then
      (127104433402933852452078118502400000000:ℤ)
    else
      (8134683737787766556932999584153600000000:ℤ))))))))
def rowRow48 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (192:ℤ))
    else
      (if j.val < 3 then
      (20480:ℤ)
    else
      (1835008:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (150994944:ℤ)
    else
      (11811160064:ℤ))
    else
      (if j.val < 7 then
      (893353197568:ℤ)
    else
      (if j.val < 8 then
      (65970697666560:ℤ)
    else
      (4785074604081152:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (342273571680157696:ℤ)
    else
      (1:ℤ))
    else
      (if j.val < 12 then
      (192:ℤ)
    else
      (if j.val < 13 then
      (20480:ℤ)
    else
      (1835008:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (150994944:ℤ)
    else
      (11811160064:ℤ))
    else
      (if j.val < 17 then
      (1:ℤ)
    else
      (if j.val < 18 then
      (192:ℤ)
    else
      (-1857945600:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (-356725555200:ℤ)
    else
      (-38050725888000:ℤ))
    else
      (if j.val < 22 then
      (-3409345039564800:ℤ)
    else
      (if j.val < 23 then
      (-280540391827046400:ℤ)
    else
      (-21944492871804518400:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (-1659801642667396300800:ℤ)
    else
      (-122569967458515419136000:ℤ))
    else
      (if j.val < 27 then
      (-1857945600:ℤ)
    else
      (if j.val < 28 then
      (-356725555200:ℤ)
    else
      (-38050725888000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (-3409345039564800:ℤ)
    else
      (3451961852559360000:ℤ))
    else
      (if j.val < 32 then
      (662776675691397120000:ℤ)
    else
      (if j.val < 33 then
      (70696178740415692800000:ℤ)
    else
      (6334377615141246074880000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (521228786617336819875840000:ℤ)
    else
      (40771673975400569021399040000:ℤ))
    else
      (if j.val < 37 then
      (3083821158866661220527636480000:ℤ)
    else
      (if j.val < 38 then
      (227728331731691905515887001600000:ℤ)
    else
      (16517894994938719546752337182720000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (1181515312579146056991226000834560000:ℤ)
    else
      (3451961852559360000:ℤ))
    else
      (if j.val < 42 then
      (662776675691397120000:ℤ)
    else
      (70696178740415692800000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (6334377615141246074880000:ℤ)
    else
      (521228786617336819875840000:ℤ))
    else
      (if j.val < 46 then
      (40771673975400569021399040000:ℤ)
    else
      (if j.val < 47 then
      (3451961852559360000:ℤ)
    else
      (662776675691397120000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (-6413557335330511650816000000:ℤ)
    else
      (-1231403008383458236956672000000:ℤ))
    else
      (if j.val < 51 then
      (-131349654227568878608711680000000:ℤ)
    else
      (if j.val < 52 then
      (-11768929018790171523340566528000000:ℤ)
    else
      (-968414730689019828206309474304000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-75751552267229995450804652212224000000:ℤ)
    else
      (-5729571953303214201369951876415488000000:ℤ))
    else
      (if j.val < 56 then
      (-423106851936237356408857984719912960000000:ℤ)
    else
      (if j.val < 57 then
      (-6413557335330511650816000000:ℤ)
    else
      (-1231403008383458236956672000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (-131349654227568878608711680000000:ℤ)
    else
      (-11768929018790171523340566528000000:ℤ))
    else
      (if j.val < 61 then
      (11916040631525048667382323609600000000:ℤ)
    else
      (if j.val < 62 then
      (2287879801252809344137406133043200000000:ℤ)
    else
      (244040512133632996707989987524608000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (21866029887173516505035902882204876800000000:ℤ)
    else
      (1799261887858849358128668580021429862400000000:ℤ))
    else
      (if j.val < 66 then
      (140742263228069994235842520037231847014400000000:ℤ)
    else
      (if j.val < 67 then
      (10645233000523112291292816060997899701452800000000:ℤ)
    else
      (786109513884783676895469493735229516414976000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (57019143407109642697484720612261980923966259200000000:ℤ)
    else
      (4078545787237960324714201192030033459031939481600000000:ℤ))
    else
      (if j.val < 71 then
      (11916040631525048667382323609600000000:ℤ)
    else
      (if j.val < 72 then
      (2287879801252809344137406133043200000000:ℤ)
    else
      (244040512133632996707989987524608000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (21866029887173516505035902882204876800000000:ℤ)
    else
      (1799261887858849358128668580021429862400000000:ℤ))
    else
      (if j.val < 76 then
      (140742263228069994235842520037231847014400000000:ℤ)
    else
      (if j.val < 77 then
      (11916040631525048667382323609600000000:ℤ)
    else
      (2287879801252809344137406133043200000000:ℤ))))))))
def rowRow49 (j : Fin 78) : ℤ :=
  (if j.val < 39 then
      (if j.val < 19 then
      (if j.val < 9 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (192:ℤ))
    else
      (if j.val < 3 then
      (20480:ℤ)
    else
      (1835008:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (150994944:ℤ)
    else
      (11811160064:ℤ))
    else
      (if j.val < 7 then
      (893353197568:ℤ)
    else
      (if j.val < 8 then
      (65970697666560:ℤ)
    else
      (4785074604081152:ℤ)))))
    else
      (if j.val < 14 then
      (if j.val < 11 then
      (if j.val < 10 then
      (342273571680157696:ℤ)
    else
      (9:ℤ))
    else
      (if j.val < 12 then
      (1728:ℤ)
    else
      (if j.val < 13 then
      (184320:ℤ)
    else
      (16515072:ℤ))))
    else
      (if j.val < 16 then
      (if j.val < 15 then
      (1358954496:ℤ)
    else
      (106300440576:ℤ))
    else
      (if j.val < 17 then
      (81:ℤ)
    else
      (if j.val < 18 then
      (15552:ℤ)
    else
      (1857945600:ℤ))))))
    else
      (if j.val < 29 then
      (if j.val < 24 then
      (if j.val < 21 then
      (if j.val < 20 then
      (356725555200:ℤ)
    else
      (38050725888000:ℤ))
    else
      (if j.val < 22 then
      (3409345039564800:ℤ)
    else
      (if j.val < 23 then
      (280540391827046400:ℤ)
    else
      (21944492871804518400:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 25 then
      (1659801642667396300800:ℤ)
    else
      (122569967458515419136000:ℤ))
    else
      (if j.val < 27 then
      (16721510400:ℤ)
    else
      (if j.val < 28 then
      (3210529996800:ℤ)
    else
      (342456532992000:ℤ)))))
    else
      (if j.val < 34 then
      (if j.val < 31 then
      (if j.val < 30 then
      (30684105356083200:ℤ)
    else
      (383551316951040000:ℤ))
    else
      (if j.val < 32 then
      (73641852854599680000:ℤ)
    else
      (if j.val < 33 then
      (7855130971157299200000:ℤ)
    else
      (703819735015694008320000:ℤ))))
    else
      (if j.val < 36 then
      (if j.val < 35 then
      (57914309624148535541760000:ℤ)
    else
      (4530185997266729891266560000:ℤ))
    else
      (if j.val < 37 then
      (342646795429629024503070720000:ℤ)
    else
      (if j.val < 38 then
      (25303147970187989501765222400000:ℤ)
    else
      (1835321666104302171861370798080000:ℤ)))))))
    else
      (if j.val < 58 then
      (if j.val < 48 then
      (if j.val < 43 then
      (if j.val < 41 then
      (if j.val < 40 then
      (131279479175460672999025111203840000:ℤ)
    else
      (3451961852559360000:ℤ))
    else
      (if j.val < 42 then
      (662776675691397120000:ℤ)
    else
      (70696178740415692800000:ℤ)))
    else
      (if j.val < 45 then
      (if j.val < 44 then
      (6334377615141246074880000:ℤ)
    else
      (521228786617336819875840000:ℤ))
    else
      (if j.val < 46 then
      (40771673975400569021399040000:ℤ)
    else
      (if j.val < 47 then
      (31067656673034240000:ℤ)
    else
      (5964990081222574080000:ℤ)))))
    else
      (if j.val < 53 then
      (if j.val < 50 then
      (if j.val < 49 then
      (712617481703390183424000000:ℤ)
    else
      (136822556487050915217408000000:ℤ))
    else
      (if j.val < 51 then
      (14594406025285430956523520000000:ℤ)
    else
      (if j.val < 52 then
      (1307658779865574613704507392000000:ℤ)
    else
      (107601636743224425356256608256000000:ℤ))))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (8416839140803332827867183579136000000:ℤ)
    else
      (636619105922579355707772430712832000000:ℤ))
    else
      (if j.val < 56 then
      (47011872437359706267650887191101440000000:ℤ)
    else
      (if j.val < 57 then
      (6413557335330511650816000000:ℤ)
    else
      (1231403008383458236956672000000:ℤ))))))
    else
      (if j.val < 68 then
      (if j.val < 63 then
      (if j.val < 60 then
      (if j.val < 59 then
      (131349654227568878608711680000000:ℤ)
    else
      (11768929018790171523340566528000000:ℤ))
    else
      (if j.val < 61 then
      (147111612734877144041757081600000000:ℤ)
    else
      (if j.val < 62 then
      (28245429645096411656017359667200000000:ℤ)
    else
      (3012845828810283909975185031168000000000:ℤ))))
    else
      (if j.val < 65 then
      (if j.val < 64 then
      (269950986261401438333776578792652800000000:ℤ)
    else
      (22213109726652461211465044197795430400000000:ℤ))
    else
      (if j.val < 66 then
      (1737558805284814743652376790583109222400000000:ℤ)
    else
      (if j.val < 67 then
      (131422629636087806065343408160467897548800000000:ℤ)
    else
      (9705055726972637986363820910311475511296000000000:ℤ)))))
    else
      (if j.val < 73 then
      (if j.val < 70 then
      (if j.val < 69 then
      (703940042063082008610922476694592357086003200000000:ℤ)
    else
      (50352417126394571910051866568272018012739993600000000:ℤ))
    else
      (if j.val < 71 then
      (1324004514613894296375813734400000000:ℤ)
    else
      (if j.val < 72 then
      (254208866805867704904156237004800000000:ℤ)
    else
      (27115612459292555189776665280512000000000:ℤ))))
    else
      (if j.val < 75 then
      (if j.val < 74 then
      (2429558876352612945003989209133875200000000:ℤ)
    else
      (199917987539872150903185397780158873600000000:ℤ))
    else
      (if j.val < 76 then
      (15638029247563332692871391115247983001600000000:ℤ)
    else
      (if j.val < 77 then
      (11916040631525048667382323609600000000:ℤ)
    else
      (2287879801252809344137406133043200000000:ℤ))))))))
end
end Conjectures.Erdos.P931.IntegerK13L4D4
