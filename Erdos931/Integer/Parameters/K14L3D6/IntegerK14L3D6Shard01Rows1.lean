module
public import Erdos931.Integer.Parameters.K14L3D6.IntegerK14L3D6Shard00Rows0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK14L3D6
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def rowRow25 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (10:ℤ))
    else
      (if j.val < 3 then
      (500:ℤ)
    else
      (18750:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (625000:ℤ)
    else
      (19531250:ℤ))
    else
      (if j.val < 7 then
      (585937500:ℤ)
    else
      (17089843750:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (488281250000:ℤ)
    else
      (13732910156250:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (-17836277760:ℤ)
    else
      (-1337720832000:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (-55738368000000:ℤ)
    else
      (-1950842880000000:ℤ))
    else
      (if j.val < 19 then
      (-62705664000000000:ℤ)
    else
      (-1916006400000000000:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (-56609280000000000000:ℤ)
    else
      (-1632960000000000000000:ℤ))
    else
      (if j.val < 23 then
      (-46267200000000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (3181328043318706176000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (159066402165935308800000:ℤ)
    else
      (5964990081222574080000000:ℤ))
    else
      (if j.val < 31 then
      (198833002707419136000000000:ℤ)
    else
      (if j.val < 32 then
      (6213531334606848000000000000:ℤ)
    else
      (186405940038205440000000000000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (5436839917780992000000000000000:ℤ)
    else
      (155338283365171200000000000000000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (-5674305062630975555896344576000:ℤ))
    else
      (if j.val < 40 then
      (-425572879697323166692225843200000:ℤ)
    else
      (-17732203320721798612176076800000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (-620627116225262951426162688000000000:ℤ)
    else
      (-19948728735812023438698086400000000000:ℤ))
    else
      (if j.val < 44 then
      (-609544489149811827293552640000000000000:ℤ)
    else
      (-18009268997608076715491328000000000000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (-519498144161771443716096000000000000000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (1012084811920602763947376076262054297600000:ℤ)
    else
      (50604240596030138197368803813102714880000000:ℤ))
    else
      (if j.val < 52 then
      (1897659022351130182401330142991351808000000000:ℤ)
    else
      (63255300745037672746711004766378393600000000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (1976728148282427273334718898949324800000000000000:ℤ)
    else
      (59301844448472818200041566968479744000000000000000:ℤ))
    else
      (if j.val < 56 then
      (1729637129747123864167879036580659200000000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (-1805182582209322996438911371938894300019530137600000:ℤ))
    else
      (if j.val < 60 then
      (-135388693665699224732918352895417072501464760320000000:ℤ)
    else
      (-5641195569404134363871598037309044687561031680000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (-197441844929144702735505931305816564064636108800000000000:ℤ)
    else
      (-6346345015579651159355547791972675273506160640000000000000:ℤ))
    else
      (if j.val < 64 then
      (-193916097698267118758086182532498411134910464000000000000000:ℤ)
    else
      (if j.val < 65 then
      (-5729339250176073963307091756641998510804172800000000000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow26 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (10:ℤ))
    else
      (if j.val < 3 then
      (500:ℤ)
    else
      (18750:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (625000:ℤ)
    else
      (19531250:ℤ))
    else
      (if j.val < 7 then
      (585937500:ℤ)
    else
      (17089843750:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (488281250000:ℤ)
    else
      (13732910156250:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (40:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (2000:ℤ)
    else
      (75000:ℤ))
    else
      (if j.val < 15 then
      (8918138880:ℤ)
    else
      (668860416000:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (27869184000000:ℤ)
    else
      (975421440000000:ℤ))
    else
      (if j.val < 19 then
      (31352832000000000:ℤ)
    else
      (958003200000000000:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (28304640000000000000:ℤ)
    else
      (816480000000000000000:ℤ))
    else
      (if j.val < 23 then
      (23133600000000000000000:ℤ)
    else
      (35672555520:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (2675441664000:ℤ)
    else
      (111476736000000:ℤ))
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (795332010829676544000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (39766600541483827200000:ℤ)
    else
      (1491247520305643520000000:ℤ))
    else
      (if j.val < 31 then
      (49708250676854784000000000:ℤ)
    else
      (if j.val < 32 then
      (1553382833651712000000000000:ℤ)
    else
      (46601485009551360000000000000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (1359209979445248000000000000000:ℤ)
    else
      (38834570841292800000000000000000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (3181328043318706176000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (159066402165935308800000:ℤ)
    else
      (709288132828871944487043072000:ℤ))
    else
      (if j.val < 40 then
      (53196609962165395836528230400000:ℤ)
    else
      (2216525415090224826522009600000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (77578389528157868928270336000000000:ℤ)
    else
      (2493591091976502929837260800000000000:ℤ))
    else
      (if j.val < 44 then
      (76193061143726478411694080000000000000:ℤ)
    else
      (2251158624701009589436416000000000000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (64937268020221430464512000000000000000000:ℤ)
    else
      (2837152531315487777948172288000:ℤ))
    else
      (if j.val < 48 then
      (212786439848661583346112921600000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (63255300745037672746711004766378393600000:ℤ)
    else
      (3162765037251883637335550238318919680000000:ℤ))
    else
      (if j.val < 52 then
      (118603688896945636400083133936959488000000000:ℤ)
    else
      (3953456296564854546669437797898649600000000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (123545509267651704583419931184332800000000000000:ℤ)
    else
      (3706365278029551137502597935529984000000000000000:ℤ))
    else
      (if j.val < 56 then
      (108102320609195241510492439786291200000000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (253021202980150690986844019065513574400000:ℤ)
    else
      (56411955694041343638715980373090446875610316800000:ℤ))
    else
      (if j.val < 60 then
      (4230896677053100772903698527981783515670773760000000:ℤ)
    else
      (176287361543879198870987438665907646486282240000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (6170057654035771960484560353306767627019878400000000000:ℤ)
    else
      (198323281736864098729860868499146102297067520000000000000:ℤ))
    else
      (if j.val < 64 then
      (6059878053070847461190193204140575347965952000000000000000:ℤ)
    else
      (if j.val < 65 then
      (179041851568002311353346617395062453462630400000000000000000:ℤ)
    else
      (225647822776165374554863921492361787502441267200000:ℤ))))))))
def rowRow27 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (49:ℤ))
    else
      (if j.val < 3 then
      (2401:ℤ)
    else
      (117649:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (5764801:ℤ)
    else
      (282475249:ℤ))
    else
      (if j.val < 7 then
      (13841287201:ℤ)
    else
      (678223072849:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (33232930569601:ℤ)
    else
      (1628413597910449:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (312134860800:ℤ)
    else
      (15294608179200:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (749435800780800:ℤ)
    else
      (36722354238259200:ℤ))
    else
      (if j.val < 19 then
      (1799395357674700800:ℤ)
    else
      (88170372526060339200:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (4320348253776956620800:ℤ)
    else
      (211697064435070874419200:ℤ))
    else
      (if j.val < 23 then
      (10373156157318472846540800:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (1988330027074191360000:ℤ)
    else
      (97428171326635376640000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (4773980395005133455360000:ℤ)
    else
      (233925039355251539312640000:ℤ))
    else
      (if j.val < 31 then
      (11462326928407325426319360000:ℤ)
    else
      (if j.val < 32 then
      (561654019491958945889648640000:ℤ)
    else
      (27521046955105988348592783360000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (1348531300800193429081046384640000:ℤ)
    else
      (66078033739209478024971272847360000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (620627116225262951426162688000000:ℤ))
    else
      (if j.val < 40 then
      (30410728695037884619881971712000000:ℤ)
    else
      (1490125706056856346374216613888000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (73016159596785960972336614080512000000:ℤ)
    else
      (3577791820242512087644494089945088000000:ℤ))
    else
      (if j.val < 44 then
      (175311799191883092294580210407309312000000:ℤ)
    else
      (8590278160402271522434430309958156288000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (420923629859711304599287085187949658112000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (3953456296564854546669437797898649600000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (193719358531677872786802452097033830400000000:ℤ)
    else
      (9492248568052215766553320152754657689600000000:ℤ))
    else
      (if j.val < 52 then
      (465120179834558572561112687484978226790400000000:ℤ)
    else
      (22790888811893370055494521686763933112729600000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (1116753551782775132719231562651432722523750400000000:ℤ)
    else
      (54720924037355981503242346569920203403663769600000000:ℤ))
    else
      (if j.val < 56 then
      (2681325277830443093658874981926089966779524710400000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (1234011530807154392096912070661353525403975680000000000:ℤ))
    else
      (if j.val < 60 then
      (60466565009550565212748691462406322744794808320000000000:ℤ)
    else
      (2962861685467977695424685881657909814494945607680000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (145180222587930907075809608201237580910252334776320000000000:ℤ)
    else
      (7113830906808614446714670801860641464602364404039680000000000:ℤ))
    else
      (if j.val < 64 then
      (348577714433622107889018869291171431765515855797944320000000000:ℤ)
    else
      (if j.val < 65 then
      (17080308007247483286561924595267400156510276934099271680000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow28 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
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
      (0:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (7:ℤ)
    else
      (343:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (16807:ℤ)
    else
      (823543:ℤ))
    else
      (if j.val < 19 then
      (40353607:ℤ)
    else
      (1977326743:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (96889010407:ℤ)
    else
      (4747561509943:ℤ))
    else
      (if j.val < 23 then
      (232630513987207:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (89181388800:ℤ)
    else
      (4369888051200:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (214124514508800:ℤ)
    else
      (10492101210931200:ℤ))
    else
      (if j.val < 31 then
      (514112959335628800:ℤ)
    else
      (if j.val < 32 then
      (25191535007445811200:ℤ)
    else
      (1234385215364844748800:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (60484875552877392691200:ℤ)
    else
      (2963758902090992241868800:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (41754930568558018560000:ℤ))
    else
      (if j.val < 40 then
      (2045991597859342909440000:ℤ)
    else
      (100253588295107802562560000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (4912425826460282325565440000:ℤ)
    else
      (240708865496553833952706560000:ℤ))
    else
      (if j.val < 44 then
      (11794734409331137863682621440000:ℤ)
    else
      (577941986057225755320448450560000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (28319157316804062010701974077440000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (354644066414435972243521536000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (17377559254307362639932555264000000:ℤ)
    else
      (851500403461060769356695207936000000:ℤ))
    else
      (if j.val < 52 then
      (41723519769591977698478065188864000000:ℤ)
    else
      (2044452468710006907225425194254336000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (100178170966790338454045834518462464000000:ℤ)
    else
      (4908730377372726584248245891404660736000000:ℤ))
    else
      (if j.val < 56 then
      (240527788491263602628164048678828376064000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (138370970379769909133430322926452736000000000:ℤ))
    else
      (if j.val < 60 then
      (6780177548608725547538085823396184064000000000:ℤ)
    else
      (332228699881827551829366205346413019136000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (16279206294209550039638944061974237937664000000000:ℤ)
    else
      (797681108416267951942308259036737658945536000000000:ℤ))
    else
      (if j.val < 64 then
      (39086374312397129645173104692800145288331264000000000:ℤ)
    else
      (if j.val < 65 then
      (1915232341307459352613482129947207119128231936000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow29 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (49:ℤ))
    else
      (if j.val < 3 then
      (2401:ℤ)
    else
      (117649:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (5764801:ℤ)
    else
      (282475249:ℤ))
    else
      (if j.val < 7 then
      (13841287201:ℤ)
    else
      (678223072849:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (33232930569601:ℤ)
    else
      (1628413597910449:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (624269721600:ℤ)
    else
      (30589216358400:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (1498871601561600:ℤ)
    else
      (73444708476518400:ℤ))
    else
      (if j.val < 19 then
      (3598790715349401600:ℤ)
    else
      (176340745052120678400:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (8640696507553913241600:ℤ)
    else
      (423394128870141748838400:ℤ))
    else
      (if j.val < 23 then
      (20746312314636945693081600:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (7953320108296765440000:ℤ)
    else
      (389712685306541506560000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (19095921580020533821440000:ℤ)
    else
      (935700157421006157250560000:ℤ))
    else
      (if j.val < 31 then
      (45849307713629301705277440000:ℤ)
    else
      (if j.val < 32 then
      (2246616077967835783558594560000:ℤ)
    else
      (110084187820423953394371133440000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (5394125203200773716324185538560000:ℤ)
    else
      (264312134956837912099885091389440000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (4965016929802103611409301504000000:ℤ))
    else
      (if j.val < 40 then
      (243285829560303076959055773696000000:ℤ)
    else
      (11921005648454850770993732911104000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (584129276774287687778692912644096000000:ℤ)
    else
      (28622334561940096701155952719560704000000:ℤ))
    else
      (if j.val < 44 then
      (1402494393535064738356641683258474496000000:ℤ)
    else
      (68722225283218172179475442479665250304000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (3367389038877690436794296681503597264896000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (63255300745037672746711004766378393600000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (3099509736506845964588839233552541286400000000:ℤ)
    else
      (151875977088835452264853122444074523033600000000:ℤ))
    else
      (if j.val < 52 then
      (7441922877352937160977802999759651628646400000000:ℤ)
    else
      (364654220990293920887912346988222929803673600000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (17868056828524402123507705002422923560380006400000000:ℤ)
    else
      (875534784597695704051877545118723254458620313600000000:ℤ))
    else
      (if j.val < 56 then
      (42901204445287089498541999710817439468472395366400000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (39488368985828940547101186261163312812927221760000000000:ℤ))
    else
      (if j.val < 60 then
      (1934930080305618086807958126797002327833433866240000000000:ℤ)
    else
      (94811573934975286253589948213053114063838259445760000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (4645767122813789026425907462439602589128074712842240000000000:ℤ)
    else
      (227642589017875662294869465659540526867275660929269760000000000:ℤ))
    else
      (if j.val < 64 then
      (11154486861875907452448603817317485816496507385534218240000000000:ℤ)
    else
      (if j.val < 65 then
      (546569856231919465169981587048556805008328861891176693760000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow30 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (49:ℤ))
    else
      (if j.val < 3 then
      (2401:ℤ)
    else
      (117649:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (5764801:ℤ)
    else
      (282475249:ℤ))
    else
      (if j.val < 7 then
      (13841287201:ℤ)
    else
      (678223072849:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (33232930569601:ℤ)
    else
      (1628413597910449:ℤ))
    else
      (if j.val < 11 then
      (4:ℤ)
    else
      (196:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (9604:ℤ)
    else
      (470596:ℤ))
    else
      (if j.val < 15 then
      (-156067430400:ℤ)
    else
      (-7647304089600:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (-374717900390400:ℤ)
    else
      (-18361177119129600:ℤ))
    else
      (if j.val < 19 then
      (-899697678837350400:ℤ)
    else
      (-44085186263030169600:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (-2160174126888478310400:ℤ)
    else
      (-105848532217535437209600:ℤ))
    else
      (if j.val < 23 then
      (-5186578078659236423270400:ℤ)
    else
      (-624269721600:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (-30589216358400:ℤ)
    else
      (-1498871601561600:ℤ))
    else
      (if j.val < 27 then
      (497082506768547840000:ℤ)
    else
      (24357042831658844160000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (1193495098751283363840000:ℤ)
    else
      (58481259838812884828160000:ℤ))
    else
      (if j.val < 31 then
      (2865581732101831356579840000:ℤ)
    else
      (if j.val < 32 then
      (140413504872989736472412160000:ℤ)
    else
      (6880261738776497087148195840000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (337132825200048357270261596160000:ℤ)
    else
      (16519508434802369506242818211840000:ℤ))
    else
      (if j.val < 36 then
      (1988330027074191360000:ℤ)
    else
      (97428171326635376640000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (4773980395005133455360000:ℤ)
    else
      (-77578389528157868928270336000000:ℤ))
    else
      (if j.val < 40 then
      (-3801341086879735577485246464000000:ℤ)
    else
      (-186265713257107043296777076736000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (-9127019949598245121542076760064000000:ℤ)
    else
      (-447223977530314010955561761243136000000:ℤ))
    else
      (if j.val < 44 then
      (-21913974898985386536822526300913664000000:ℤ)
    else
      (-1073784770050283940304303788744769536000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (-52615453732463913074910885648493707264000000:ℤ)
    else
      (-310313558112631475713081344000000:ℤ))
    else
      (if j.val < 48 then
      (-15205364347518942309940985856000000:ℤ)
    else
      (247091018535303409166839862368665600000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (12107459908229867049175153256064614400000000:ℤ)
    else
      (593265535503263485409582509547166105600000000:ℤ))
    else
      (if j.val < 52 then
      (29070011239659910785069542967811139174400000000:ℤ)
    else
      (1424430550743335628468407605422745819545600000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (69797096986423445794951972665714545157734400000000:ℤ)
    else
      (3420057752334748843952646660620012712728985600000000:ℤ))
    else
      (if j.val < 56 then
      (167582829864402693353679686370380622923720294400000000:ℤ)
    else
      (988364074141213636667359449474662400000000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (48429839632919468196700613024258457600000000:ℤ)
    else
      (-38562860337723574753028502208167297668874240000000000:ℤ))
    else
      (if j.val < 60 then
      (-1889580156548455162898396608200197585774837760000000000:ℤ)
    else
      (-92589427670874302982021433801809681702967050240000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (-4536881955872840846119050256288674403445385461760000000000:ℤ)
    else
      (-222307215837769201459833462558145045768823887626240000000000:ℤ))
    else
      (if j.val < 64 then
      (-10893053576050690871531839665349107242672370493685760000000000:ℤ)
    else
      (if j.val < 65 then
      (-533759625226483852705060143602106254890946154190602240000000000:ℤ)
    else
      (-154251441350894299012114008832669190675496960000000000:ℤ))))))))
def rowRow31 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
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
      (0:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (7:ℤ)
    else
      (343:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (16807:ℤ)
    else
      (823543:ℤ))
    else
      (if j.val < 19 then
      (40353607:ℤ)
    else
      (1977326743:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (96889010407:ℤ)
    else
      (4747561509943:ℤ))
    else
      (if j.val < 23 then
      (232630513987207:ℤ)
    else
      (28:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (1372:ℤ)
    else
      (67228:ℤ))
    else
      (if j.val < 27 then
      (-44590694400:ℤ)
    else
      (-2184944025600:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (-107062257254400:ℤ)
    else
      (-5246050605465600:ℤ))
    else
      (if j.val < 31 then
      (-257056479667814400:ℤ)
    else
      (if j.val < 32 then
      (-12595767503722905600:ℤ)
    else
      (-617192607682422374400:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (-30242437776438696345600:ℤ)
    else
      (-1481879451045496120934400:ℤ))
    else
      (if j.val < 36 then
      (-178362777600:ℤ)
    else
      (-8739776102400:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (-428249029017600:ℤ)
    else
      (10438732642139504640000:ℤ))
    else
      (if j.val < 40 then
      (511497899464835727360000:ℤ)
    else
      (25063397073776950640640000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (1228106456615070581391360000:ℤ)
    else
      (60177216374138458488176640000:ℤ))
    else
      (if j.val < 44 then
      (2948683602332784465920655360000:ℤ)
    else
      (144485496514306438830112112640000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (7079789329201015502675493519360000:ℤ)
    else
      (41754930568558018560000:ℤ))
    else
      (if j.val < 48 then
      (2045991597859342909440000:ℤ)
    else
      (-44330508301804496530440192000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (-2172194906788420329991569408000000:ℤ)
    else
      (-106437550432632596169586900992000000:ℤ))
    else
      (if j.val < 52 then
      (-5215439971198997212309758148608000000:ℤ)
    else
      (-255556558588750863403178149281792000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-12522271370848792306755729314807808000000:ℤ)
    else
      (-613591297171590823031030736425582592000000:ℤ))
    else
      (if j.val < 56 then
      (-30065973561407950328520506084853547008000000:ℤ)
    else
      (-177322033207217986121760768000000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (-8688779627153681319966277632000000:ℤ)
    else
      (8648185648735619320839395182903296000000000:ℤ))
    else
      (if j.val < 60 then
      (423761096788045346721130363962261504000000000:ℤ)
    else
      (20764293742614221989335387834150813696000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (1017450393388096877477434003873389871104000000000:ℤ)
    else
      (49855069276016746996394266189796103684096000000000:ℤ))
    else
      (if j.val < 64 then
      (2442898394524820602823319043300009080520704000000000:ℤ)
    else
      (if j.val < 65 then
      (119702021331716209538342633121700444945514496000000000:ℤ)
    else
      (34592742594942477283357580731613184000000000:ℤ))))))))
def rowRow32 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (49:ℤ))
    else
      (if j.val < 3 then
      (2401:ℤ)
    else
      (117649:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (5764801:ℤ)
    else
      (282475249:ℤ))
    else
      (if j.val < 7 then
      (13841287201:ℤ)
    else
      (678223072849:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (33232930569601:ℤ)
    else
      (1628413597910449:ℤ))
    else
      (if j.val < 11 then
      (4:ℤ)
    else
      (196:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (9604:ℤ)
    else
      (470596:ℤ))
    else
      (if j.val < 15 then
      (-312134860800:ℤ)
    else
      (-15294608179200:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (-749435800780800:ℤ)
    else
      (-36722354238259200:ℤ))
    else
      (if j.val < 19 then
      (-1799395357674700800:ℤ)
    else
      (-88170372526060339200:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (-4320348253776956620800:ℤ)
    else
      (-211697064435070874419200:ℤ))
    else
      (if j.val < 23 then
      (-10373156157318472846540800:ℤ)
    else
      (-1248539443200:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (-61178432716800:ℤ)
    else
      (-2997743203123200:ℤ))
    else
      (if j.val < 27 then
      (1988330027074191360000:ℤ)
    else
      (97428171326635376640000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (4773980395005133455360000:ℤ)
    else
      (233925039355251539312640000:ℤ))
    else
      (if j.val < 31 then
      (11462326928407325426319360000:ℤ)
    else
      (if j.val < 32 then
      (561654019491958945889648640000:ℤ)
    else
      (27521046955105988348592783360000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (1348531300800193429081046384640000:ℤ)
    else
      (66078033739209478024971272847360000:ℤ))
    else
      (if j.val < 36 then
      (7953320108296765440000:ℤ)
    else
      (389712685306541506560000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (19095921580020533821440000:ℤ)
    else
      (-620627116225262951426162688000000:ℤ))
    else
      (if j.val < 40 then
      (-30410728695037884619881971712000000:ℤ)
    else
      (-1490125706056856346374216613888000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (-73016159596785960972336614080512000000:ℤ)
    else
      (-3577791820242512087644494089945088000000:ℤ))
    else
      (if j.val < 44 then
      (-175311799191883092294580210407309312000000:ℤ)
    else
      (-8590278160402271522434430309958156288000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (-420923629859711304599287085187949658112000000:ℤ)
    else
      (-2482508464901051805704650752000000:ℤ))
    else
      (if j.val < 48 then
      (-121642914780151538479527886848000000:ℤ)
    else
      (3953456296564854546669437797898649600000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (193719358531677872786802452097033830400000000:ℤ)
    else
      (9492248568052215766553320152754657689600000000:ℤ))
    else
      (if j.val < 52 then
      (465120179834558572561112687484978226790400000000:ℤ)
    else
      (22790888811893370055494521686763933112729600000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (1116753551782775132719231562651432722523750400000000:ℤ)
    else
      (54720924037355981503242346569920203403663769600000000:ℤ))
    else
      (if j.val < 56 then
      (2681325277830443093658874981926089966779524710400000000:ℤ)
    else
      (15813825186259418186677751191594598400000000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (774877434126711491147209808388135321600000000:ℤ)
    else
      (-1234011530807154392096912070661353525403975680000000000:ℤ))
    else
      (if j.val < 60 then
      (-60466565009550565212748691462406322744794808320000000000:ℤ)
    else
      (-2962861685467977695424685881657909814494945607680000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (-145180222587930907075809608201237580910252334776320000000000:ℤ)
    else
      (-7113830906808614446714670801860641464602364404039680000000000:ℤ))
    else
      (if j.val < 64 then
      (-348577714433622107889018869291171431765515855797944320000000000:ℤ)
    else
      (if j.val < 65 then
      (-17080308007247483286561924595267400156510276934099271680000000000:ℤ)
    else
      (-4936046123228617568387648282645414101615902720000000000:ℤ))))))))
def rowRow33 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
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
      (0:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 11 then
      (4:ℤ)
    else
      (196:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (9604:ℤ)
    else
      (470596:ℤ))
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 23 then
      (0:ℤ)
    else
      (-624269721600:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (-30589216358400:ℤ)
    else
      (-1498871601561600:ℤ))
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (1988330027074191360000:ℤ)
    else
      (97428171326635376640000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (4773980395005133455360000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (0:ℤ)
    else
      (-310313558112631475713081344000000:ℤ))
    else
      (if j.val < 48 then
      (-15205364347518942309940985856000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 52 then
      (0:ℤ)
    else
      (0:ℤ)))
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
      (988364074141213636667359449474662400000000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (48429839632919468196700613024258457600000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 60 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 64 then
      (0:ℤ)
    else
      (if j.val < 65 then
      (0:ℤ)
    else
      (-154251441350894299012114008832669190675496960000000000:ℤ))))))))
def rowRow34 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (14:ℤ))
    else
      (if j.val < 3 then
      (1372:ℤ)
    else
      (100842:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (6588344:ℤ)
    else
      (403536070:ℤ))
    else
      (if j.val < 7 then
      (23727920916:ℤ)
    else
      (1356446145698:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (75960984159088:ℤ)
    else
      (4187349251769726:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (44590694400:ℤ)
    else
      (6554832076800:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (535311286272000:ℤ)
    else
      (36722354238259200:ℤ))
    else
      (if j.val < 19 then
      (2313508317010329600:ℤ)
    else
      (138553442540951961600:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (8023503899871490867200:ℤ)
    else
      (453636566646580445184000:ℤ))
    else
      (if j.val < 23 then
      (25191950667773434055884800:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (27836620379038679040000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (2727988797145790545920000:ℤ)
    else
      (200507176590215605125120000:ℤ))
    else
      (if j.val < 31 then
      (13099802203894086201507840000:ℤ)
    else
      (if j.val < 32 then
      (802362884988512779842355200000:ℤ)
    else
      (47178937637324551454730485760000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (2697062601600386858162092769280000:ℤ)
    else
      (151035505689621664057077195079680000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (88661016603608993060880384000000:ℤ))
    else
      (if j.val < 40 then
      (13033169440730521979949416448000000:ℤ)
    else
      (1064375504326325961695869009920000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (73016159596785960972336614080512000000:ℤ)
    else
      (4600018054597515541257206687072256000000:ℤ))
    else
      (if j.val < 44 then
      (275489970158673430748626044925771776000000:ℤ)
    else
      (15953373726461361398806799147065147392000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (901979206842238509855615182545606410240000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (55348388151907963653372129170581094400000000:ℤ)
    else
      (5424142038886980438030468658716947251200000000:ℤ))
    else
      (if j.val < 52 then
      (398674439858193062195239446415695622963200000000:ℤ)
    else
      (26046730070735280063422310499158780700262400000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (1595362216832535903884616518073475317891072000000000:ℤ)
    else
      (93807298349753111148415451262720348691995033600000000:ℤ))
    else
      (if j.val < 56 then
      (5362650555660886187317749963852179933559049420800000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (176287361543879198870987438665907646486282240000000000:ℤ))
    else
      (if j.val < 60 then
      (25914242146950242234035153483888424033483489280000000000:ℤ)
    else
      (2116329775334269782446204201184221296067818291200000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (145180222587930907075809608201237580910252334776320000000000:ℤ)
    else
      (9146354023039647145776005316677967597345897090908160000000000:ℤ))
    else
      (if j.val < 64 then
      (547764979824263312397029651743269392774382059111055360000000000:ℤ)
    else
      (if j.val < 65 then
      (31720572013459611817900717105496600290661942877612933120000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow35 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (14:ℤ))
    else
      (if j.val < 3 then
      (1372:ℤ)
    else
      (100842:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (6588344:ℤ)
    else
      (403536070:ℤ))
    else
      (if j.val < 7 then
      (23727920916:ℤ)
    else
      (1356446145698:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (75960984159088:ℤ)
    else
      (4187349251769726:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (56:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (5488:ℤ)
    else
      (403368:ℤ))
    else
      (if j.val < 15 then
      (-22295347200:ℤ)
    else
      (-3277416038400:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (-267655643136000:ℤ)
    else
      (-18361177119129600:ℤ))
    else
      (if j.val < 19 then
      (-1156754158505164800:ℤ)
    else
      (-69276721270475980800:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (-4011751949935745433600:ℤ)
    else
      (-226818283323290222592000:ℤ))
    else
      (if j.val < 23 then
      (-12595975333886717027942400:ℤ)
    else
      (-89181388800:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (-13109664153600:ℤ)
    else
      (-1070622572544000:ℤ))
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (6959155094759669760000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (681997199286447636480000:ℤ)
    else
      (50126794147553901281280000:ℤ))
    else
      (if j.val < 31 then
      (3274950550973521550376960000:ℤ)
    else
      (if j.val < 32 then
      (200590721247128194960588800000:ℤ)
    else
      (11794734409331137863682621440000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (674265650400096714540523192320000:ℤ)
    else
      (37758876422405416014269298769920000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (27836620379038679040000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (2727988797145790545920000:ℤ)
    else
      (-11082627075451124132610048000000:ℤ))
    else
      (if j.val < 40 then
      (-1629146180091315247493677056000000:ℤ)
    else
      (-133046938040790745211983626240000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (-9127019949598245121542076760064000000:ℤ)
    else
      (-575002256824689442657150835884032000000:ℤ))
    else
      (if j.val < 44 then
      (-34436246269834178843578255615721472000000:ℤ)
    else
      (-1994171715807670174850849893383143424000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (-112747400855279813731951897818200801280000000:ℤ)
    else
      (-44330508301804496530440192000000:ℤ))
    else
      (if j.val < 48 then
      (-6516584720365260989974708224000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (3459274259494247728335758073161318400000000:ℤ)
    else
      (339008877430436277376904291169809203200000000:ℤ))
    else
      (if j.val < 52 then
      (24917152491137066387202465400980976435200000000:ℤ)
    else
      (1627920629420955003963894406197423793766400000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (99710138552033493992788532379592207368192000000000:ℤ)
    else
      (5862956146859569446775965703920021793249689600000000:ℤ))
    else
      (if j.val < 56 then
      (335165659728805386707359372740761245847440588800000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (13837097037976990913343032292645273600000000:ℤ)
    else
      (-5508980048246224964718357458309613952696320000000000:ℤ))
    else
      (if j.val < 60 then
      (-809820067092195069813598546371513251046359040000000000:ℤ)
    else
      (-66135305479195930701443881287006915502119321600000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (-4536881955872840846119050256288674403445385461760000000000:ℤ)
    else
      (-285823563219988973305500166146186487417059284090880000000000:ℤ))
    else
      (if j.val < 64 then
      (-17117655619508228512407176616977168524199439347220480000000000:ℤ)
    else
      (if j.val < 65 then
      (-991267875420612869309397409546768759083185714925404160000000000:ℤ)
    else
      (-22035920192984899858873429833238455810785280000000000:ℤ))))))))
def rowRow36 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (81:ℤ))
    else
      (if j.val < 3 then
      (6561:ℤ)
    else
      (531441:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (43046721:ℤ)
    else
      (3486784401:ℤ))
    else
      (if j.val < 7 then
      (282429536481:ℤ)
    else
      (22876792454961:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (1853020188851841:ℤ)
    else
      (150094635296999121:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (-1471492915200:ℤ)
    else
      (-119190926131200:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (-9654465016627200:ℤ)
    else
      (-782011666346803200:ℤ))
    else
      (if j.val < 19 then
      (-63342944974091059200:ℤ)
    else
      (-5130778542901375795200:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (-415593061975011439411200:ℤ)
    else
      (-33663038019975926592307200:ℤ))
    else
      (if j.val < 23 then
      (-2726706079618050053976883200:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (26731992586219683840000:ℤ)
    else
      (2165291399483794391040000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (175388603358187345674240000:ℤ)
    else
      (14206476872013174999613440000:ℤ))
    else
      (if j.val < 31 then
      (1150724626633067174968688640000:ℤ)
    else
      (if j.val < 32 then
      (93208694757278441172463779840000:ℤ)
    else
      (7549904275339553734969566167040000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (611542246302503852532534859530240000:ℤ)
    else
      (49534921950502812055135323621949440000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (-39335937699801189921343930368000000:ℤ))
    else
      (if j.val < 40 then
      (-3186210953683896383628858359808000000:ℤ)
    else
      (-258083087248395607073937527144448000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (-20904730067120044172988939698700288000000:ℤ)
    else
      (-1693283135436723578012104115594723328000000:ℤ))
    else
      (if j.val < 44 then
      (-137155933970374609818980433363172589568000000:ℤ)
    else
      (-11109630651600343395337415102416979755008000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (-899880082779627815022330623295775360155648000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (714599427629704140960336281469557145600000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (57882553638006035417787238799034128793600000000:ℤ)
    else
      (4688486844678488868840766342721764432281600000000:ℤ))
    else
      (if j.val < 52 then
      (379767434418957598376102073760462919014809600000000:ℤ)
    else
      (30761162187935565468464267974597496440199577600000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (2491654137222780802945605705942397211656165785600000000:ℤ)
    else
      (201823985115045245038594062181334174144149428633600000000:ℤ))
    else
      (if j.val < 56 then
      (16347742794318664848126119036688068105676103719321600000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (-1051527994963084772495236962391966384231934853120000000000:ℤ))
    else
      (if j.val < 60 then
      (-85173767592009866572114193953749277122786723102720000000000:ℤ)
    else
      (-6899075174952799192341249710253691446945724571320320000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (-558825089171176734579641226530549007202603690276945920000000000:ℤ)
    else
      (-45264832222865315500950939348974469583410898912432619520000000000:ℤ))
    else
      (if j.val < 64 then
      (-3666451410052090555577026087266932036256282811907042181120000000000:ℤ)
    else
      (if j.val < 65 then
      (-296982564214219335001739113068621494936758907764470416670720000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow37 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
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
      (0:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (9:ℤ)
    else
      (729:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (59049:ℤ)
    else
      (4782969:ℤ))
    else
      (if j.val < 19 then
      (387420489:ℤ)
    else
      (31381059609:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (2541865828329:ℤ)
    else
      (205891132094649:ℤ))
    else
      (if j.val < 23 then
      (16677181699666569:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (-326998425600:ℤ)
    else
      (-26486872473600:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (-2145436670361600:ℤ)
    else
      (-173780370299289600:ℤ))
    else
      (if j.val < 31 then
      (-14076209994242457600:ℤ)
    else
      (if j.val < 32 then
      (-1140173009533639065600:ℤ)
    else
      (-92354013772224764313600:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (-7480675115550205909401600:ℤ)
    else
      (-605934684359566678661529600:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (721763799827931463680000:ℤ))
    else
      (if j.val < 40 then
      (58462867786062448558080000:ℤ)
    else
      (4735492290671058333204480000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (383574875544355724989562880000:ℤ)
    else
      (31069564919092813724154593280000:ℤ))
    else
      (if j.val < 44 then
      (2516634758446517911656522055680000:ℤ)
    else
      (203847415434167950844178286510080000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (16511640650167604018378441207316480000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (-17482638977689417742819524608000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (-1416093757192842837168381493248000000:ℤ)
    else
      (-114703594332620269810638900953088000000:ℤ))
    else
      (if j.val < 52 then
      (-9290991140942241854661750977200128000000:ℤ)
    else
      (-752570282416321590227601829153210368000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-60958192875722048808435748161410039808000000:ℤ)
    else
      (-4937613622933485953483295601074213224448000000:ℤ))
    else
      (if j.val < 56 then
      (-399946703457612362232146943687011271180288000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (32156974243336686343215132666130071552000000000:ℤ))
    else
      (if j.val < 60 then
      (2604714913710271593800425745956535795712000000000:ℤ)
    else
      (210981908010531999097834485422479399452672000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (17089534548853091926924593319220831355666432000000000:ℤ)
    else
      (1384252298457100446080892058856887339808980992000000000:ℤ))
    else
      (if j.val < 64 then
      (112124436175025136132552256767407874524527460352000000000:ℤ)
    else
      (if j.val < 65 then
      (9082079330177036026736732798160037836486724288512000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow38 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (81:ℤ))
    else
      (if j.val < 3 then
      (6561:ℤ)
    else
      (531441:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (43046721:ℤ)
    else
      (3486784401:ℤ))
    else
      (if j.val < 7 then
      (282429536481:ℤ)
    else
      (22876792454961:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (1853020188851841:ℤ)
    else
      (150094635296999121:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (-2942985830400:ℤ)
    else
      (-238381852262400:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (-19308930033254400:ℤ)
    else
      (-1564023332693606400:ℤ))
    else
      (if j.val < 19 then
      (-126685889948182118400:ℤ)
    else
      (-10261557085802751590400:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (-831186123950022878822400:ℤ)
    else
      (-67326076039951853184614400:ℤ))
    else
      (if j.val < 23 then
      (-5453412159236100107953766400:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (106927970344878735360000:ℤ)
    else
      (8661165597935177564160000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (701554413432749382696960000:ℤ)
    else
      (56825907488052699998453760000:ℤ))
    else
      (if j.val < 31 then
      (4602898506532268699874754560000:ℤ)
    else
      (if j.val < 32 then
      (372834779029113764689855119360000:ℤ)
    else
      (30199617101358214939878264668160000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (2446168985210015410130139438120960000:ℤ)
    else
      (198139687802011248220541294487797760000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (-314687501598409519370751442944000000:ℤ))
    else
      (if j.val < 40 then
      (-25489687629471171069030866878464000000:ℤ)
    else
      (-2064664697987164856591500217155584000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (-167237840536960353383911517589602304000000:ℤ)
    else
      (-13546265083493788624096832924757786624000000:ℤ))
    else
      (if j.val < 44 then
      (-1097247471762996878551843466905380716544000000:ℤ)
    else
      (-88877045212802747162699320819335838040064000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (-7199040662237022520178644986366202881245184000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (11433590842075266255365380503512914329600000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (926120858208096566684595820784546060697600000000:ℤ)
    else
      (75015789514855821901452261483548230916505600000000:ℤ))
    else
      (if j.val < 52 then
      (6076278950703321574017633180167406704236953600000000:ℤ)
    else
      (492178595006969047495428287593559943043193241600000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (39866466195564492847129691295078355386498652569600000000:ℤ)
    else
      (3229183761840723920617504994901346786306390858137600000000:ℤ))
    else
      (if j.val < 56 then
      (261563884709098637570017904587009089690817659509145600000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (-33648895838818712719847582796542924295421915299840000000000:ℤ))
    else
      (if j.val < 60 then
      (-2725560562944315730307654206519976867929175139287040000000000:ℤ)
    else
      (-220770405598489574154919990728118126302263186282250240000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (-17882402853477655506548519248977568230483318088862269440000000000:ℤ)
    else
      (-1448474631131690096030430059167183026669148765197843824640000000000:ℤ))
    else
      (if j.val < 64 then
      (-117326445121666897778464834792541825160201049981025349795840000000000:ℤ)
    else
      (if j.val < 65 then
      (-9503442054855018720055651618195887837976285048463053333463040000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow39 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (81:ℤ))
    else
      (if j.val < 3 then
      (6561:ℤ)
    else
      (531441:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (43046721:ℤ)
    else
      (3486784401:ℤ))
    else
      (if j.val < 7 then
      (282429536481:ℤ)
    else
      (22876792454961:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (1853020188851841:ℤ)
    else
      (150094635296999121:ℤ))
    else
      (if j.val < 11 then
      (4:ℤ)
    else
      (324:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (26244:ℤ)
    else
      (2125764:ℤ))
    else
      (if j.val < 15 then
      (735746457600:ℤ)
    else
      (59595463065600:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (4827232508313600:ℤ)
    else
      (391005833173401600:ℤ))
    else
      (if j.val < 19 then
      (31671472487045529600:ℤ)
    else
      (2565389271450687897600:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (207796530987505719705600:ℤ)
    else
      (16831519009987963296153600:ℤ))
    else
      (if j.val < 23 then
      (1363353039809025026988441600:ℤ)
    else
      (2942985830400:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (238381852262400:ℤ)
    else
      (19308930033254400:ℤ))
    else
      (if j.val < 27 then
      (6682998146554920960000:ℤ)
    else
      (541322849870948597760000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (43847150839546836418560000:ℤ)
    else
      (3551619218003293749903360000:ℤ))
    else
      (if j.val < 31 then
      (287681156658266793742172160000:ℤ)
    else
      (if j.val < 32 then
      (23302173689319610293115944960000:ℤ)
    else
      (1887476068834888433742391541760000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (152885561575625963133133714882560000:ℤ)
    else
      (12383730487625703013783830905487360000:ℤ))
    else
      (if j.val < 36 then
      (26731992586219683840000:ℤ)
    else
      (2165291399483794391040000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (175388603358187345674240000:ℤ)
    else
      (4916992212475148740167991296000000:ℤ))
    else
      (if j.val < 40 then
      (398276369210487047953607294976000000:ℤ)
    else
      (32260385906049450884242190893056000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (2613091258390005521623617462337536000000:ℤ)
    else
      (211660391929590447251513014449340416000000:ℤ))
    else
      (if j.val < 44 then
      (17144491746296826227372554170396573696000000:ℤ)
    else
      (1388703831450042924417176887802122469376000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (112485010347453476877791327911971920019456000000:ℤ)
    else
      (19667968849900594960671965184000000:ℤ))
    else
      (if j.val < 48 then
      (1593105476841948191814429179904000000:ℤ)
    else
      (44662464226856508810021017591847321600000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (3617659602375377213611702424939633049600000000:ℤ)
    else
      (293030427792405554302547896420110277017600000000:ℤ))
    else
      (if j.val < 52 then
      (23735464651184849898506379610028932438425600000000:ℤ)
    else
      (1922572636745972841779016748412343527512473600000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (155728383576423800184100356621399825728510361600000000:ℤ)
    else
      (12613999069690327814912128886333385884009339289600000000:ℤ))
    else
      (if j.val < 56 then
      (1021733924644916553007882439793004256604756482457600000000:ℤ)
    else
      (178649856907426035240084070367389286400000000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (14470638409501508854446809699758532198400000000:ℤ)
    else
      (32860249842596399140476155074748949507247964160000000000:ℤ))
    else
      (if j.val < 60 then
      (2661680237250308330378568561054664910087085096960000000000:ℤ)
    else
      (215596099217274974760664053445427857717053892853760000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (17463284036599272955613788329079656475081365321154560000000000:ℤ)
    else
      (1414526006964541109404716854655452174481590591013519360000000000:ℤ))
    else
      (if j.val < 64 then
      (114576606564127829861782065227091626133008837872095068160000000000:ℤ)
    else
      (if j.val < 65 then
      (9280705131694354218804347283394421716773715867639700520960000000000:ℤ)
    else
      (131440999370385596561904620298995798028991856640000000000:ℤ))))))))
def rowRow40 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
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
      (0:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (9:ℤ)
    else
      (729:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (59049:ℤ)
    else
      (4782969:ℤ))
    else
      (if j.val < 19 then
      (387420489:ℤ)
    else
      (31381059609:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (2541865828329:ℤ)
    else
      (205891132094649:ℤ))
    else
      (if j.val < 23 then
      (16677181699666569:ℤ)
    else
      (36:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (2916:ℤ)
    else
      (236196:ℤ))
    else
      (if j.val < 27 then
      (163499212800:ℤ)
    else
      (13243436236800:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (1072718335180800:ℤ)
    else
      (86890185149644800:ℤ))
    else
      (if j.val < 31 then
      (7038104997121228800:ℤ)
    else
      (if j.val < 32 then
      (570086504766819532800:ℤ)
    else
      (46177006886112382156800:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (3740337557775102954700800:ℤ)
    else
      (302967342179783339330764800:ℤ))
    else
      (if j.val < 36 then
      (653996851200:ℤ)
    else
      (52973744947200:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (4290873340723200:ℤ)
    else
      (180440949956982865920000:ℤ))
    else
      (if j.val < 40 then
      (14615716946515612139520000:ℤ)
    else
      (1183873072667764583301120000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (95893718886088931247390720000:ℤ)
    else
      (7767391229773203431038648320000:ℤ))
    else
      (if j.val < 44 then
      (629158689611629477914130513920000:ℤ)
    else
      (50961853858541987711044571627520000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (4127910162541901004594610301829120000:ℤ)
    else
      (721763799827931463680000:ℤ))
    else
      (if j.val < 48 then
      (58462867786062448558080000:ℤ)
    else
      (2185329872211177217852440576000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (177011719649105354646047686656000000:ℤ)
    else
      (14337949291577533726329862619136000000:ℤ))
    else
      (if j.val < 52 then
      (1161373892617780231832718872150016000000:ℤ)
    else
      (94071285302040198778450228644151296000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (7619774109465256101054468520176254976000000:ℤ)
    else
      (617201702866685744185411950134276653056000000:ℤ))
    else
      (if j.val < 56 then
      (49993337932201545279018367960876408897536000000:ℤ)
    else
      (8741319488844708871409762304000000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (708046878596421418584190746624000000:ℤ)
    else
      (2009810890208542896450945791633129472000000000:ℤ))
    else
      (if j.val < 60 then
      (162794682106891974612526609122283487232000000000:ℤ)
    else
      (13186369250658249943614655338904962465792000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (1068095909303318245432787082451301959729152000000000:ℤ)
    else
      (86515768653568777880055753678555458738061312000000000:ℤ))
    else
      (if j.val < 64 then
      (7007777260939071008284516047962992157782966272000000000:ℤ)
    else
      (if j.val < 65 then
      (567629958136064751671045799885002364780420268032000000000:ℤ)
    else
      (8039243560834171585803783166532517888000000000:ℤ))))))))
def rowRow41 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (81:ℤ))
    else
      (if j.val < 3 then
      (6561:ℤ)
    else
      (531441:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (43046721:ℤ)
    else
      (3486784401:ℤ))
    else
      (if j.val < 7 then
      (282429536481:ℤ)
    else
      (22876792454961:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (1853020188851841:ℤ)
    else
      (150094635296999121:ℤ))
    else
      (if j.val < 11 then
      (4:ℤ)
    else
      (324:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (26244:ℤ)
    else
      (2125764:ℤ))
    else
      (if j.val < 15 then
      (1471492915200:ℤ)
    else
      (119190926131200:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (9654465016627200:ℤ)
    else
      (782011666346803200:ℤ))
    else
      (if j.val < 19 then
      (63342944974091059200:ℤ)
    else
      (5130778542901375795200:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (415593061975011439411200:ℤ)
    else
      (33663038019975926592307200:ℤ))
    else
      (if j.val < 23 then
      (2726706079618050053976883200:ℤ)
    else
      (5885971660800:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (476763704524800:ℤ)
    else
      (38617860066508800:ℤ))
    else
      (if j.val < 27 then
      (26731992586219683840000:ℤ)
    else
      (2165291399483794391040000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (175388603358187345674240000:ℤ)
    else
      (14206476872013174999613440000:ℤ))
    else
      (if j.val < 31 then
      (1150724626633067174968688640000:ℤ)
    else
      (if j.val < 32 then
      (93208694757278441172463779840000:ℤ)
    else
      (7549904275339553734969566167040000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (611542246302503852532534859530240000:ℤ)
    else
      (49534921950502812055135323621949440000:ℤ))
    else
      (if j.val < 36 then
      (106927970344878735360000:ℤ)
    else
      (8661165597935177564160000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (701554413432749382696960000:ℤ)
    else
      (39335937699801189921343930368000000:ℤ))
    else
      (if j.val < 40 then
      (3186210953683896383628858359808000000:ℤ)
    else
      (258083087248395607073937527144448000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (20904730067120044172988939698700288000000:ℤ)
    else
      (1693283135436723578012104115594723328000000:ℤ))
    else
      (if j.val < 44 then
      (137155933970374609818980433363172589568000000:ℤ)
    else
      (11109630651600343395337415102416979755008000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (899880082779627815022330623295775360155648000000:ℤ)
    else
      (157343750799204759685375721472000000:ℤ))
    else
      (if j.val < 48 then
      (12744843814735585534515433439232000000:ℤ)
    else
      (714599427629704140960336281469557145600000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (57882553638006035417787238799034128793600000000:ℤ)
    else
      (4688486844678488868840766342721764432281600000000:ℤ))
    else
      (if j.val < 52 then
      (379767434418957598376102073760462919014809600000000:ℤ)
    else
      (30761162187935565468464267974597496440199577600000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (2491654137222780802945605705942397211656165785600000000:ℤ)
    else
      (201823985115045245038594062181334174144149428633600000000:ℤ))
    else
      (if j.val < 56 then
      (16347742794318664848126119036688068105676103719321600000000:ℤ)
    else
      (2858397710518816563841345125878228582400000000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (231530214552024141671148955196136515174400000000:ℤ)
    else
      (1051527994963084772495236962391966384231934853120000000000:ℤ))
    else
      (if j.val < 60 then
      (85173767592009866572114193953749277122786723102720000000000:ℤ)
    else
      (6899075174952799192341249710253691446945724571320320000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (558825089171176734579641226530549007202603690276945920000000000:ℤ)
    else
      (45264832222865315500950939348974469583410898912432619520000000000:ℤ))
    else
      (if j.val < 64 then
      (3666451410052090555577026087266932036256282811907042181120000000000:ℤ)
    else
      (if j.val < 65 then
      (296982564214219335001739113068621494936758907764470416670720000000000:ℤ)
    else
      (4206111979852339089980947849567865536927739412480000000000:ℤ))))))))
def rowRow42 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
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
      (0:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 11 then
      (4:ℤ)
    else
      (324:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (26244:ℤ)
    else
      (2125764:ℤ))
    else
      (if j.val < 15 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 23 then
      (0:ℤ)
    else
      (2942985830400:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (238381852262400:ℤ)
    else
      (19308930033254400:ℤ))
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (26731992586219683840000:ℤ)
    else
      (2165291399483794391040000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (175388603358187345674240000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (0:ℤ)
    else
      (19667968849900594960671965184000000:ℤ))
    else
      (if j.val < 48 then
      (1593105476841948191814429179904000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 52 then
      (0:ℤ)
    else
      (0:ℤ)))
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
      (178649856907426035240084070367389286400000000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (14470638409501508854446809699758532198400000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 60 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 64 then
      (0:ℤ)
    else
      (if j.val < 65 then
      (0:ℤ)
    else
      (131440999370385596561904620298995798028991856640000000000:ℤ))))))))
def rowRow43 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (18:ℤ))
    else
      (if j.val < 3 then
      (2916:ℤ)
    else
      (354294:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (38263752:ℤ)
    else
      (3874204890:ℤ))
    else
      (if j.val < 7 then
      (376572715308:ℤ)
    else
      (35586121596606:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (3294258113514384:ℤ)
    else
      (300189270593998242:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (-163499212800:ℤ)
    else
      (-39730308710400:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (-5363591675904000:ℤ)
    else
      (-608231296047513600:ℤ))
    else
      (if j.val < 19 then
      (-63342944974091059200:ℤ)
    else
      (-6270951552435014860800:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (-600301089519460968038400:ℤ)
    else
      (-56105063366626544320512000:ℤ))
    else
      (if j.val < 23 then
      (-5150444817056316768623001600:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (481175866551954309120000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (77950490381416598077440000:ℤ)
    else
      (9470984581342116666408960000:ℤ))
    else
      (if j.val < 31 then
      (1022866334784948599972167680000:ℤ)
    else
      (if j.val < 32 then
      (103565216396976045747181977600000:ℤ)
    else
      (10066539033786071646626088222720000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (951287938692783770606165337047040000:ℤ)
    else
      (88062083467560554764685019772354560000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (-4370659744422354435704881152000000:ℤ))
    else
      (if j.val < 40 then
      (-1062070317894632127876286119936000000:ℤ)
    else
      (-143379492915775337263298626191360000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (-16259234496648923245658064210100224000000:ℤ)
    else
      (-1693283135436723578012104115594723328000000:ℤ))
    else
      (if j.val < 44 then
      (-167635030408235634223198307443877609472000000:ℤ)
    else
      (-16047244274533829348820710703491192979456000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (-1499800137966046358370551038826292266926080000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (12862789697334674537286053066452028620800000000:ℤ)
    else
      (2083771930968217275040340596765228636569600000000:ℤ))
    else
      (if j.val < 52 then
      (253178289612638398917401382506975279343206400000000:ℤ)
    else
      (27343255278164947083079349310753330169066291200000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (2768504596914200892161784117713774679617961984000000000:ℤ)
    else
      (269098646820060326718125416241778898858865904844800000000:ℤ))
    else
      (if j.val < 56 then
      (25429822124495700874862851834848105942162828007833600000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (-116836443884787196943915218043551820470214983680000000000:ℤ))
    else
      (if j.val < 60 then
      (-28391255864003288857371397984583092374262241034240000000000:ℤ)
    else
      (-3832819541640443995745138727918717470525402539622400000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (-434641736022026349117498731745982561157580647993180160000000000:ℤ)
    else
      (-45264832222865315500950939348974469583410898912432619520000000000:ℤ))
    else
      (if j.val < 64 then
      (-4481218390063666234594142995548472488757678992330829332480000000000:ℤ)
    else
      (if j.val < 65 then
      (-428974814976094595002512052210231048241985088993123935191040000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow44 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (0:ℤ)
    else
      (18:ℤ))
    else
      (if j.val < 3 then
      (2916:ℤ)
    else
      (354294:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (38263752:ℤ)
    else
      (3874204890:ℤ))
    else
      (if j.val < 7 then
      (376572715308:ℤ)
    else
      (35586121596606:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (3294258113514384:ℤ)
    else
      (300189270593998242:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (72:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (11664:ℤ)
    else
      (1417176:ℤ))
    else
      (if j.val < 15 then
      (81749606400:ℤ)
    else
      (19865154355200:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (2681795837952000:ℤ)
    else
      (304115648023756800:ℤ))
    else
      (if j.val < 19 then
      (31671472487045529600:ℤ)
    else
      (3135475776217507430400:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (300150544759730484019200:ℤ)
    else
      (28052531683313272160256000:ℤ))
    else
      (if j.val < 23 then
      (2575222408528158384311500800:ℤ)
    else
      (326998425600:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (79460617420800:ℤ)
    else
      (10727183351808000:ℤ))
    else
      (if j.val < 27 then
      (0:ℤ)
    else
      (120293966637988577280000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (19487622595354149519360000:ℤ)
    else
      (2367746145335529166602240000:ℤ))
    else
      (if j.val < 31 then
      (255716583696237149993041920000:ℤ)
    else
      (if j.val < 32 then
      (25891304099244011436795494400000:ℤ)
    else
      (2516634758446517911656522055680000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (237821984673195942651541334261760000:ℤ)
    else
      (22015520866890138691171254943088640000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (481175866551954309120000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (77950490381416598077440000:ℤ)
    else
      (546332468052794304463110144000000:ℤ))
    else
      (if j.val < 40 then
      (132758789736829015984535764992000000:ℤ)
    else
      (17922436614471917157912328273920000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (2032404312081115405707258026262528000000:ℤ)
    else
      (211660391929590447251513014449340416000000:ℤ))
    else
      (if j.val < 44 then
      (20954378801029454277899788430484701184000000:ℤ)
    else
      (2005905534316728668602588837936399122432000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (187475017245755794796318879853286533365760000000:ℤ)
    else
      (2185329872211177217852440576000000:ℤ))
    else
      (if j.val < 48 then
      (531035158947316063938143059968000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (803924356083417158580378316653251788800000000:ℤ)
    else
      (130235745685513579690021287297826789785600000000:ℤ))
    else
      (if j.val < 52 then
      (15823643100789899932337586406685954958950400000000:ℤ)
    else
      (1708953454885309192692459331922083135566643200000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (173031537307137555760111507357110917476122624000000000:ℤ)
    else
      (16818665426253770419882838515111181178679119052800000000:ℤ))
    else
      (if j.val < 56 then
      (1589363882780981304678928239678006621385176750489600000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (3215697424333668634321513266613007155200000000:ℤ)
    else
      (3651138871399599904497350563860994389694218240000000000:ℤ))
    else
      (if j.val < 60 then
      (887226745750102776792856187018221636695695032320000000000:ℤ)
    else
      (119775610676263874867035585247459920953918829363200000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (13582554250688323409921835367061955036174395249786880000000000:ℤ)
    else
      (1414526006964541109404716854655452174481590591013519360000000000:ℤ))
    else
      (if j.val < 64 then
      (140038074689489569831066968610889765273677468510338416640000000000:ℤ)
    else
      (if j.val < 65 then
      (13405462968002956093828501631569720257562034031035122974720000000000:ℤ)
    else
      (14604555485598399617989402255443977558776872960000000000:ℤ))))))))
def rowRow45 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (121:ℤ))
    else
      (if j.val < 3 then
      (14641:ℤ)
    else
      (1771561:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (214358881:ℤ)
    else
      (25937424601:ℤ))
    else
      (if j.val < 7 then
      (3138428376721:ℤ)
    else
      (379749833583241:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (45949729863572161:ℤ)
    else
      (5559917313492231481:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (10790948044800:ℤ)
    else
      (1305704713420800:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (157990270323916800:ℤ)
    else
      (19116822709193932800:ℤ))
    else
      (if j.val < 19 then
      (2313135547812465868800:ℤ)
    else
      (279889401285308370124800:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (33866617555522312785100800:ℤ)
    else
      (4097860724218199846997196800:ℤ))
    else
      (if j.val < 23 then
      (495841147630402181486660812800:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (962351733103908618240000:ℤ)
    else
      (116444559705572942807040000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (14089791724374326079651840000:ℤ)
    else
      (1704864798649293455637872640000:ℤ))
    else
      (if j.val < 31 then
      (206288640636564508132182589440000:ℤ)
    else
      (if j.val < 32 then
      (24960925517024305483994093322240000:ℤ)
    else
      (3020271987559940963563285291991040000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (365452910494752856591157520330915840000:ℤ)
    else
      (44219802169865095647530059960040816640000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (10384687552747514139234797617152000000:ℤ))
    else
      (if j.val < 40 then
      (1256547193882449210847410511675392000000:ℤ)
    else
      (152042210459776354512536671912722432000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (18397107465632938896016937301439414272000000:ℤ)
    else
      (2226050003341585606418049413474169126912000000:ℤ))
    else
      (if j.val < 44 then
      (269352050404331858376583979030374464356352000000:ℤ)
    else
      (32591598098924154863566661462675310187118592000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (3943583369969822738491566036983712532641349632000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (926120858208096566684595820784546060697600000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (112060623843179684568836094314930073344409600000000:ℤ)
    else
      (13559335485024741832829167412106538874673561600000000:ℤ))
    else
      (if j.val < 52 then
      (1640679593687993761772329256864891203835500953600000000:ℤ)
    else
      (198522230836247245174451840080651835664095615385600000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (24021189931185916666108672649758872115355569461657600000000:ℤ)
    else
      (2906563981673495916599149390620823525958023904860569600000000:ℤ))
    else
      (if j.val < 56 then
      (351694241782493005908497076265119646640920892488128921600000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (9993722064129157677794732090573248515740308844052480000000000:ℤ))
    else
      (if j.val < 60 then
      (1209240369759628079013162582959363070404577370130350080000000000:ℤ)
    else
      (146318084740914997560592672538082931518953861785772359680000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (17704488253650714704831713377108034713793417276078455521280000000000:ℤ)
    else
      (2142243078691736479284637318630072200369003490405493118074880000000000:ℤ))
    else
      (if j.val < 64 then
      (259211412521700113993441115554238736244649422339064667287060480000000000:ℤ)
    else
      (if j.val < 65 then
      (31364580915125713793206374982062887085602580103026824741734318080000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow46 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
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
      (0:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (11:ℤ)
    else
      (1331:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (161051:ℤ)
    else
      (19487171:ℤ))
    else
      (if j.val < 19 then
      (2357947691:ℤ)
    else
      (285311670611:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (34522712143931:ℤ)
    else
      (4177248169415651:ℤ))
    else
      (if j.val < 23 then
      (505447028499293771:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (1961990553600:ℤ)
    else
      (237400856985600:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (28725503695257600:ℤ)
    else
      (3475785947126169600:ℤ))
    else
      (if j.val < 31 then
      (420570099602266521600:ℤ)
    else
      (if j.val < 32 then
      (50888982051874249113600:ℤ)
    else
      (6157566828276784142745600:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (745065586221490881272217600:ℤ)
    else
      (90152935932800396633938329600:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (31757607192428984401920000:ℤ))
    else
      (if j.val < 40 then
      (3842670470283907112632320000:ℤ)
    else
      (464963126904352760628510720000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (56260538355426684036049797120000:ℤ)
    else
      (6807525141006628768362025451520000:ℤ))
    else
      (if j.val < 44 then
      (823710542061802080971805079633920000:ℤ)
    else
      (99668975589478051797588414635704320000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (12059946046326844267508198170920222720000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (3776250019180914232449017315328000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (456926252320890622126331095154688000000:ℤ)
    else
      (55288076530827765277286062513717248000000:ℤ))
    else
      (if j.val < 52 then
      (6689857260230159598551613564159787008000000:ℤ)
    else
      (809472728487849311424745241263334227968000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (97946200147029766682394174192863441584128000000:ℤ)
    else
      (11851490217790601768569695077336476431679488000000:ℤ))
    else
      (if j.val < 56 then
      (1434030316352662813996933104357713648233218048000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (50936647201445311167652770143150033338368000000000:ℤ))
    else
      (if j.val < 60 then
      (6163334311374882651285985187321154033942528000000000:ℤ)
    else
      (745763451676360800805604207665859638107045888000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (90237377652839656897478109127569016210952552448000000000:ℤ)
    else
      (10918722695993598484594851204435850961525258846208000000000:ℤ))
    else
      (if j.val < 64 then
      (1321165446215225416635976995736737966344556320391168000000000:ℤ)
    else
      (if j.val < 65 then
      (159861018992042275412953216484145293927691314767331328000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow47 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (121:ℤ))
    else
      (if j.val < 3 then
      (14641:ℤ)
    else
      (1771561:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (214358881:ℤ)
    else
      (25937424601:ℤ))
    else
      (if j.val < 7 then
      (3138428376721:ℤ)
    else
      (379749833583241:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (45949729863572161:ℤ)
    else
      (5559917313492231481:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (21581896089600:ℤ)
    else
      (2611409426841600:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (315980540647833600:ℤ)
    else
      (38233645418387865600:ℤ))
    else
      (if j.val < 19 then
      (4626271095624931737600:ℤ)
    else
      (559778802570616740249600:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (67733235111044625570201600:ℤ)
    else
      (8195721448436399693994393600:ℤ))
    else
      (if j.val < 23 then
      (991682295260804362973321625600:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 27 then
      (3849406932415634472960000:ℤ)
    else
      (465778238822291771228160000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (56359166897497304318607360000:ℤ)
    else
      (6819459194597173822551490560000:ℤ))
    else
      (if j.val < 31 then
      (825154562546258032528730357760000:ℤ)
    else
      (if j.val < 32 then
      (99843702068097221935976373288960000:ℤ)
    else
      (12081087950239763854253141167964160000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (1461811641979011426364630081323663360000:ℤ)
    else
      (176879208679460382590120239840163266560000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (83077500421980113113878380937216000000:ℤ))
    else
      (if j.val < 40 then
      (10052377551059593686779284093403136000000:ℤ)
    else
      (1216337683678210836100293375301779456000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (147176859725063511168135498411515314176000000:ℤ)
    else
      (17808400026732684851344395307793353015296000000:ℤ))
    else
      (if j.val < 44 then
      (2154816403234654867012671832242995714850816000000:ℤ)
    else
      (260732784791393238908533291701402481496948736000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (31548666959758581907932528295869700261130797056000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 48 then
      (0:ℤ)
    else
      (14817933731329545066953533132552736971161600000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (1792969981490874953101377509038881173510553600000000:ℤ)
    else
      (216949367760395869325266678593704621994776985600000000:ℤ))
    else
      (if j.val < 52 then
      (26250873499007900188357268109838259261368015257600000000:ℤ)
    else
      (3176355693379955922791229441290429370625529846169600000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (384339038898974666657738762396141953845689111386521600000000:ℤ)
    else
      (46505023706775934665586390249933176415328382477769113600000000:ℤ))
    else
      (if j.val < 56 then
      (5627107868519888094535953220241914346254734279810062745600000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (0:ℤ)
    else
      (319799106052133045689431426898343952503689883009679360000000000:ℤ))
    else
      (if j.val < 60 then
      (38695691832308098528421202654699618252946475844171202560000000000:ℤ)
    else
      (4682178711709279921938965521218653808606523577144715509760000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (566543624116822870554614828067457110841389352834510576680960000000000:ℤ)
    else
      (68551778518135567337108394196162310411808111692975779778396160000000000:ℤ))
    else
      (if j.val < 64 then
      (8294765200694403647790115697735639559828781514850069353185935360000000000:ℤ)
    else
      (if j.val < 65 then
      (1003666589284022841382603999426012386739282563296858391735498178560000000000:ℤ)
    else
      (0:ℤ))))))))
def rowRow48 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
      (if j.val < 4 then
      (if j.val < 2 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (121:ℤ))
    else
      (if j.val < 3 then
      (14641:ℤ)
    else
      (1771561:ℤ)))
    else
      (if j.val < 6 then
      (if j.val < 5 then
      (214358881:ℤ)
    else
      (25937424601:ℤ))
    else
      (if j.val < 7 then
      (3138428376721:ℤ)
    else
      (379749833583241:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (45949729863572161:ℤ)
    else
      (5559917313492231481:ℤ))
    else
      (if j.val < 11 then
      (4:ℤ)
    else
      (484:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (58564:ℤ)
    else
      (7086244:ℤ))
    else
      (if j.val < 15 then
      (-5395474022400:ℤ)
    else
      (-652852356710400:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (-78995135161958400:ℤ)
    else
      (-9558411354596966400:ℤ))
    else
      (if j.val < 19 then
      (-1156567773906232934400:ℤ)
    else
      (-139944700642654185062400:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (-16933308777761156392550400:ℤ)
    else
      (-2048930362109099923498598400:ℤ))
    else
      (if j.val < 23 then
      (-247920573815201090743330406400:ℤ)
    else
      (-21581896089600:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (-2611409426841600:ℤ)
    else
      (-315980540647833600:ℤ))
    else
      (if j.val < 27 then
      (240587933275977154560000:ℤ)
    else
      (29111139926393235701760000:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (3522447931093581519912960000:ℤ)
    else
      (426216199662323363909468160000:ℤ))
    else
      (if j.val < 31 then
      (51572160159141127033045647360000:ℤ)
    else
      (if j.val < 32 then
      (6240231379256076370998523330560000:ℤ)
    else
      (755067996889985240890821322997760000:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (91363227623688214147789380082728960000:ℤ)
    else
      (11054950542466273911882514990010204160000:ℤ))
    else
      (if j.val < 36 then
      (962351733103908618240000:ℤ)
    else
      (116444559705572942807040000:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (14089791724374326079651840000:ℤ)
    else
      (-1298085944093439267404349702144000000:ℤ))
    else
      (if j.val < 40 then
      (-157068399235306151355926313959424000000:ℤ)
    else
      (-19005276307472044314067083989090304000000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (-2299638433204117362002117162679926784000000:ℤ)
    else
      (-278256250417698200802256176684271140864000000:ℤ))
    else
      (if j.val < 44 then
      (-33669006300541482297072997378796808044544000000:ℤ)
    else
      (-4073949762365519357945832682834413773389824000000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (-492947921246227842311445754622964066580168704000000:ℤ)
    else
      (-5192343776373757069617398808576000000:ℤ))
    else
      (if j.val < 48 then
      (-628273596941224605423705255837696000000:ℤ)
    else
      (57882553638006035417787238799034128793600000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (7003788990198730285552255894683129584025600000000:ℤ)
    else
      (847458467814046364551822963256658679667097600000000:ℤ))
    else
      (if j.val < 52 then
      (102542474605499610110770578554055700239718809600000000:ℤ)
    else
      (12407639427265452823403240005040739729005975961600000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (1501324370699119791631792040609929507209723091353600000000:ℤ)
    else
      (181660248854593494787446836913801470372376494053785600000000:ℤ))
    else
      (if j.val < 56 then
      (21980890111405812869281067266569977915057555780508057600000000:ℤ)
    else
      (231530214552024141671148955196136515174400000000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (28015155960794921142209023578732518336102400000000:ℤ)
    else
      (-312303814504036177431085377830414016116884651376640000000000:ℤ))
    else
      (if j.val < 60 then
      (-37788761554988377469161330717480095950143042816573440000000000:ℤ)
    else
      (-4572440148153593673768521016815091609967308180805386240000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (-553265257926584834525991043034626084806044289877451735040000000000:ℤ)
    else
      (-66945096209116764977644916207189756261531359075171659939840000000000:ℤ))
    else
      (if j.val < 64 then
      (-8100356641303128562295034861069960507645294448095770852720640000000000:ℤ)
    else
      (if j.val < 65 then
      (-980143153597678556037699218189465221425080628219588273179197440000000000:ℤ)
    else
      (-1249215258016144709724341511321656064467538605506560000000000:ℤ))))))))
def rowRow49 (j : Fin 66) : ℤ :=
  (if j.val < 33 then
      (if j.val < 16 then
      (if j.val < 8 then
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
      (0:ℤ))))
    else
      (if j.val < 12 then
      (if j.val < 10 then
      (if j.val < 9 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 11 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 14 then
      (if j.val < 13 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 15 then
      (11:ℤ)
    else
      (1331:ℤ)))))
    else
      (if j.val < 24 then
      (if j.val < 20 then
      (if j.val < 18 then
      (if j.val < 17 then
      (161051:ℤ)
    else
      (19487171:ℤ))
    else
      (if j.val < 19 then
      (2357947691:ℤ)
    else
      (285311670611:ℤ)))
    else
      (if j.val < 22 then
      (if j.val < 21 then
      (34522712143931:ℤ)
    else
      (4177248169415651:ℤ))
    else
      (if j.val < 23 then
      (505447028499293771:ℤ)
    else
      (44:ℤ))))
    else
      (if j.val < 28 then
      (if j.val < 26 then
      (if j.val < 25 then
      (5324:ℤ)
    else
      (644204:ℤ))
    else
      (if j.val < 27 then
      (-980995276800:ℤ)
    else
      (-118700428492800:ℤ)))
    else
      (if j.val < 30 then
      (if j.val < 29 then
      (-14362751847628800:ℤ)
    else
      (-1737892973563084800:ℤ))
    else
      (if j.val < 31 then
      (-210285049801133260800:ℤ)
    else
      (if j.val < 32 then
      (-25444491025937124556800:ℤ)
    else
      (-3078783414138392071372800:ℤ)))))))
    else
      (if j.val < 49 then
      (if j.val < 41 then
      (if j.val < 37 then
      (if j.val < 35 then
      (if j.val < 34 then
      (-372532793110745440636108800:ℤ)
    else
      (-45076467966400198316969164800:ℤ))
    else
      (if j.val < 36 then
      (-3923981107200:ℤ)
    else
      (-474801713971200:ℤ)))
    else
      (if j.val < 39 then
      (if j.val < 38 then
      (-57451007390515200:ℤ)
    else
      (7939401798107246100480000:ℤ))
    else
      (if j.val < 40 then
      (960667617570976778158080000:ℤ)
    else
      (116240781726088190157127680000:ℤ))))
    else
      (if j.val < 45 then
      (if j.val < 43 then
      (if j.val < 42 then
      (14065134588856671009012449280000:ℤ)
    else
      (1701881285251657192090506362880000:ℤ))
    else
      (if j.val < 44 then
      (205927635515450520242951269908480000:ℤ)
    else
      (24917243897369512949397103658926080000:ℤ)))
    else
      (if j.val < 47 then
      (if j.val < 46 then
      (3014986511581711066877049542730055680000:ℤ)
    else
      (31757607192428984401920000:ℤ))
    else
      (if j.val < 48 then
      (3842670470283907112632320000:ℤ)
    else
      (-472031252397614279056127164416000000:ℤ)))))
    else
      (if j.val < 57 then
      (if j.val < 53 then
      (if j.val < 51 then
      (if j.val < 50 then
      (-57115781540111327765791386894336000000:ℤ)
    else
      (-6911009566353470659660757814214656000000:ℤ))
    else
      (if j.val < 52 then
      (-836232157528769949818951695519973376000000:ℤ)
    else
      (-101184091060981163928093155157916778496000000:ℤ)))
    else
      (if j.val < 55 then
      (if j.val < 54 then
      (-12243275018378720835299271774107930198016000000:ℤ)
    else
      (-1481436277223825221071211884667059553959936000000:ℤ))
    else
      (if j.val < 56 then
      (-179253789544082851749616638044714206029152256000000:ℤ)
    else
      (-1888125009590457116224508657664000000:ℤ))))
    else
      (if j.val < 61 then
      (if j.val < 59 then
      (if j.val < 58 then
      (-228463126160445311063165547577344000000:ℤ)
    else
      (3183540450090331947978298133946877083648000000000:ℤ))
    else
      (if j.val < 60 then
      (385208394460930165705374074207572127121408000000000:ℤ)
    else
      (46610215729772550050350262979116227381690368000000000:ℤ)))
    else
      (if j.val < 63 then
      (if j.val < 62 then
      (5639836103302478556092381820473063513184534528000000000:ℤ)
    else
      (682420168499599905287178200277240685095328677888000000000:ℤ))
    else
      (if j.val < 64 then
      (82572840388451588539748562233546122896534770024448000000000:ℤ)
    else
      (if j.val < 65 then
      (9991313687002642213309576030259080870480707172958208000000000:ℤ)
    else
      (12734161800361327791913192535787508334592000000000:ℤ))))))))
end
end Conjectures.Erdos.P931.IntegerK14L3D6
