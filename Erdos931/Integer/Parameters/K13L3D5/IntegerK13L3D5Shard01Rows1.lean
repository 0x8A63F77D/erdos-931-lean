module
public import Erdos931.Integer.Parameters.K13L3D5.IntegerK13L3D5Shard00Rows0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK13L3D5
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift IntegerOrdinarySmallChecks
open IntegerFastChecks
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩
local instance : NeZero 1009 := ⟨by decide⟩

def rowRow25 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (6:ℤ)
    else
      (if j.val < 2 then
      (216:ℤ)
    else
      (7776:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (279936:ℤ)
    else
      (10077696:ℤ))
    else
      (if j.val < 6 then
      (362797056:ℤ)
    else
      (13060694016:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (470184984576:ℤ)
    else
      (16926659444736:ℤ))
    else
      (if j.val < 10 then
      (609359740010496:ℤ)
    else
      (24:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (864:ℤ)
    else
      (31104:ℤ))
    else
      (if j.val < 14 then
      (1119744:ℤ)
    else
      (40310784:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-13377208320:ℤ)
    else
      (if j.val < 17 then
      (-481579499520:ℤ)
    else
      (-17336861982720:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-624127031377920:ℤ)
    else
      (-22468573129605120:ℤ))
    else
      (if j.val < 21 then
      (-808868632665784320:ℤ)
    else
      (-29119270775968235520:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-1048293747934856478720:ℤ)
    else
      (-37738574925654833233920:ℤ))
    else
      (if j.val < 25 then
      (-53508833280:ℤ)
    else
      (-1926317998080:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-69347447930880:ℤ)
    else
      (-2496508125511680:ℤ))
    else
      (if j.val < 29 then
      (29824950406112870400:ℤ)
    else
      (1073698214620063334400:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (38653135726322280038400:ℤ)
    else
      (if j.val < 32 then
      (1391512886147602081382400:ℤ)
    else
      (50094463901313674929766400:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (1803400700447292297471590400:ℤ)
    else
      (64922425216102522708977254400:ℤ))
    else
      (if j.val < 36 then
      (2337207307779690817523181158400:ℤ)
    else
      (119299801624451481600:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (4294792858480253337600:ℤ)
    else
      (154612542905289120153600:ℤ))
    else
      (if j.val < 40 then
      (-66495762452706744795660288000:ℤ)
    else
      (-2393847448297442812643770368000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-86178508138707941255175733248000:ℤ)
    else
      (-3102426292993485885186326396928000:ℤ))
    else
      (if j.val < 44 then
      (-111687346547765491866707750289408000:ℤ)
    else
      (-4020744475719557707201479010418688000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-144746801125904077459253244375072768000:ℤ)
    else
      (if j.val < 47 then
      (-265983049810826979182641152000:ℤ)
    else
      (-9575389793189771250575081472000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (148254611121182045500103917421199360000:ℤ)
    else
      (5337166000362553638003741027163176960000:ℤ))
    else
      (if j.val < 51 then
      (192137976013051930968134676977874370560000:ℤ)
    else
      (6916967136469869514852848371203477340160000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (249010816912915302534702541363325184245760000:ℤ)
    else
      (8964389408864950891249291489079706632847360000:ℤ))
    else
      (if j.val < 55 then
      (593018444484728182000415669684797440000:ℤ)
    else
      (-330538802894773497883101447498576837161779200000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-11899396904211845923791652109948766137824051200000:ℤ)
    else
      (-428378288551626453256499475958155580961665843200000:ℤ))
    else
      (if j.val < 59 then
      (-15421618387858552317233981134493600914619970355200000:ℤ)
    else
      (-555178261962907883420423320841769632926318932787200000:ℤ)))))))
def rowRow26 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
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
      (24:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (864:ℤ)
    else
      (31104:ℤ))
    else
      (if j.val < 14 then
      (1119744:ℤ)
    else
      (40310784:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 21 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 25 then
      (-26754416640:ℤ)
    else
      (-963158999040:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-34673723965440:ℤ)
    else
      (-1248254062755840:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (29824950406112870400:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (1073698214620063334400:ℤ)
    else
      (38653135726322280038400:ℤ))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (-33247881226353372397830144000:ℤ)
    else
      (-1196923724148721406321885184000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (37063652780295511375025979355299840000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow27 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (108:ℤ)
    else
      (6480:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (326592:ℤ)
    else
      (15116544:ℤ))
    else
      (if j.val < 6 then
      (665127936:ℤ)
    else
      (28298170368:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1175462461440:ℤ)
    else
      (47958868426752:ℤ))
    else
      (if j.val < 10 then
      (1929639176699904:ℤ)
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
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (2229534720:ℤ)
    else
      (if j.val < 17 then
      (240789749760:ℤ)
    else
      (14447384985600:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (728148203274240:ℤ)
    else
      (33702859694407680:ℤ))
    else
      (if j.val < 21 then
      (1482925826553937920:ℤ)
    else
      (63091753347931176960:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (2620734369837141196800:ℤ)
    else
      (106925962289355360829440:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (4970825067685478400:ℤ)
    else
      (536849107310031667200:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (32210946438601900032000:ℤ)
    else
      (if j.val < 32 then
      (1623431700505535761612800:ℤ)
    else
      (75141695851970512394649600:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (3306234617486702545364582400:ℤ)
    else
      (140665254634888799202784051200:ℤ))
    else
      (if j.val < 36 then
      (5843018269449227043807952896000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 40 then
      (11082627075451124132610048000:ℤ)
    else
      (1196923724148721406321885184000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (71815423448923284379313111040000:ℤ)
    else
      (3619497341825733532717380796416000:ℤ))
    else
      (if j.val < 44 then
      (167531019821648237800061625434112000:ℤ)
    else
      (7371364872152522463202711519100928000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (313618069106125501161715362812657664000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (24709101853530340916683986236866560000:ℤ)
    else
      (2668583000181276819001870513581588480000:ℤ))
    else
      (if j.val < 51 then
      (160114980010876609140112230814895308800000:ℤ)
    else
      (8069794992548181100661656433070723563520000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (373516225369372953802053812044987776368640000:ℤ)
    else
      (16434713916252409967290367729979462160220160000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (55089800482462249647183574583096139526963200000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (5949698452105922961895826054974383068912025600000:ℤ)
    else
      (356981907126355377713749563298462984134721536000000:ℤ))
    else
      (if j.val < 59 then
      (17991888119168311036772977990242534400389965414400000:ℤ)
    else
      (832767392944361825130634981262654449389478399180800000:ℤ)))))))
def rowRow28 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (108:ℤ)
    else
      (6480:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (326592:ℤ)
    else
      (15116544:ℤ))
    else
      (if j.val < 6 then
      (665127936:ℤ)
    else
      (28298170368:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1175462461440:ℤ)
    else
      (47958868426752:ℤ))
    else
      (if j.val < 10 then
      (1929639176699904:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (432:ℤ)
    else
      (25920:ℤ))
    else
      (if j.val < 14 then
      (1306368:ℤ)
    else
      (60466176:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-1114767360:ℤ)
    else
      (if j.val < 17 then
      (-120394874880:ℤ)
    else
      (-7223692492800:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-364074101637120:ℤ)
    else
      (-16851429847203840:ℤ))
    else
      (if j.val < 21 then
      (-741462913276968960:ℤ)
    else
      (-31545876673965588480:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-1310367184918570598400:ℤ)
    else
      (-53462981144677680414720:ℤ))
    else
      (if j.val < 25 then
      (-4459069440:ℤ)
    else
      (-481579499520:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-28894769971200:ℤ)
    else
      (-1456296406548480:ℤ))
    else
      (if j.val < 29 then
      (1242706266921369600:ℤ)
    else
      (134212276827507916800:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (8052736609650475008000:ℤ)
    else
      (if j.val < 32 then
      (405857925126383940403200:ℤ)
    else
      (18785423962992628098662400:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (826558654371675636341145600:ℤ)
    else
      (35166313658722199800696012800:ℤ))
    else
      (if j.val < 36 then
      (1460754567362306760951988224000:ℤ)
    else
      (4970825067685478400:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (536849107310031667200:ℤ)
    else
      (32210946438601900032000:ℤ))
    else
      (if j.val < 40 then
      (-1385328384431390516576256000:ℤ)
    else
      (-149615465518590175790235648000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-8976927931115410547414138880000:ℤ)
    else
      (-452437167728216691589672599552000:ℤ))
    else
      (if j.val < 44 then
      (-20941377477706029725007703179264000:ℤ)
    else
      (-921420609019065307900338939887616000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-39202258638265687645214420351582208000:ℤ)
    else
      (if j.val < 47 then
      (-5541313537725562066305024000:ℤ)
    else
      (-598461862074360703160942592000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (1544318865845646307292749139804160000:ℤ)
    else
      (166786437511329801187616907098849280000:ℤ))
    else
      (if j.val < 51 then
      (10007186250679788071257014425930956800000:ℤ)
    else
      (504362187034261318791353527066920222720000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (23344764085585809612628363252811736023040000:ℤ)
    else
      (1027169619765775622955647983123716385013760000:ℤ))
    else
      (if j.val < 55 then
      (6177275463382585229170996559216640000:ℤ)
    else
      (-1721556265076945301474486705721754360217600000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-185928076628310092559244564217949470903500800000:ℤ)
    else
      (-11155684597698605553554673853076968254210048000000:ℤ))
    else
      (if j.val < 59 then
      (-562246503724009719899155562195079200012186419200000:ℤ)
    else
      (-26023981029511307035332343164457951543421199974400000:ℤ)))))))
def rowRow29 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (8:ℤ)
    else
      (if j.val < 2 then
      (512:ℤ)
    else
      (32768:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (2097152:ℤ)
    else
      (134217728:ℤ))
    else
      (if j.val < 6 then
      (8589934592:ℤ)
    else
      (549755813888:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (35184372088832:ℤ)
    else
      (2251799813685248:ℤ))
    else
      (if j.val < 10 then
      (144115188075855872:ℤ)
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
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-59454259200:ℤ)
    else
      (if j.val < 17 then
      (-3805072588800:ℤ)
    else
      (-243524645683200:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-15585577323724800:ℤ)
    else
      (-997476948718387200:ℤ))
    else
      (if j.val < 21 then
      (-63838524717976780800:ℤ)
    else
      (-4085665581950513971200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-261482597244832894156800:ℤ)
    else
      (-16734886223669305226035200:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (441851117127598080000:ℤ)
    else
      (28278471496166277120000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (1809822175754641735680000:ℤ)
    else
      (if j.val < 32 then
      (115828619248297071083520000:ℤ)
    else
      (7413031631891012549345280000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (474434024441024803158097920000:ℤ)
    else
      (30363777564225587402118266880000:ℤ))
    else
      (if j.val < 36 then
      (1943281764110437593735569080320000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 40 then
      (-3283741355689221965217792000000:ℤ)
    else
      (-210159446764110205773938688000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-13450204592903053169532076032000000:ℤ)
    else
      (-860813093945795402850052866048000000:ℤ))
    else
      (if j.val < 44 then
      (-55092038012530905782403383427072000000:ℤ)
    else
      (-3525890432801977970073816539332608000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-225656987699326590084724258517286912000000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (24404051213363299670798998752460800000000:ℤ)
    else
      (1561859277655251178931135920157491200000000:ℤ))
    else
      (if j.val < 51 then
      (99958993769936075451592698890079436800000000:ℤ)
    else
      (6397375601275908828901932728965083955200000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (409432038481658165049723694653765373132800000000:ℤ)
    else
      (26203650462826122563182316457840983880499200000000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (-181365598296172015299369792866160130129920000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-11607398290955008979159666743434248328314880000000000:ℤ)
    else
      (-742873490621120574666218671579791893012152320000000000:ℤ))
    else
      (if j.val < 59 then
      (-47543903399751716778637994981106681152777748480000000000:ℤ)
    else
      (-3042809817584109873832831678790827593777775902720000000000:ℤ)))))))
def rowRow30 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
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
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (8:ℤ)
    else
      (if j.val < 17 then
      (512:ℤ)
    else
      (32768:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (2097152:ℤ)
    else
      (134217728:ℤ))
    else
      (if j.val < 21 then
      (8589934592:ℤ)
    else
      (549755813888:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (35184372088832:ℤ)
    else
      (2251799813685248:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (-118908518400:ℤ)
    else
      (-7610145177600:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (-487049291366400:ℤ)
    else
      (if j.val < 32 then
      (-31171154647449600:ℤ)
    else
      (-1994953897436774400:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (-127677049435953561600:ℤ)
    else
      (-8171331163901027942400:ℤ))
    else
      (if j.val < 36 then
      (-522965194489665788313600:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 40 then
      (1325553351382794240000:ℤ)
    else
      (84835414488498831360000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (5429466527263925207040000:ℤ)
    else
      (347485857744891213250560000:ℤ))
    else
      (if j.val < 44 then
      (22239094895673037648035840000:ℤ)
    else
      (1423302073323074409474293760000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (91091332692676762206354800640000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (-13134965422756887860871168000000:ℤ)
    else
      (-840637787056440823095754752000000:ℤ))
    else
      (if j.val < 51 then
      (-53800818371612212678128304128000000:ℤ)
    else
      (-3443252375783181611400211464192000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-220368152050123623129613533708288000000:ℤ)
    else
      (-14103561731207911880295266157330432000000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (122020256066816498353994993762304000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (7809296388276255894655679600787456000000000:ℤ)
    else
      (499794968849680377257963494450397184000000000:ℤ))
    else
      (if j.val < 59 then
      (31986878006379544144509663644825419776000000000:ℤ)
    else
      (2047160192408290825248618473268826865664000000000:ℤ)))))))
def rowRow31 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (8:ℤ)
    else
      (if j.val < 2 then
      (512:ℤ)
    else
      (32768:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (2097152:ℤ)
    else
      (134217728:ℤ))
    else
      (if j.val < 6 then
      (8589934592:ℤ)
    else
      (549755813888:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (35184372088832:ℤ)
    else
      (2251799813685248:ℤ))
    else
      (if j.val < 10 then
      (144115188075855872:ℤ)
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
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-118908518400:ℤ)
    else
      (if j.val < 17 then
      (-7610145177600:ℤ)
    else
      (-487049291366400:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-31171154647449600:ℤ)
    else
      (-1994953897436774400:ℤ))
    else
      (if j.val < 21 then
      (-127677049435953561600:ℤ)
    else
      (-8171331163901027942400:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-522965194489665788313600:ℤ)
    else
      (-33469772447338610452070400:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (1767404468510392320000:ℤ)
    else
      (113113885984665108480000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (7239288703018566942720000:ℤ)
    else
      (if j.val < 32 then
      (463314476993188284334080000:ℤ)
    else
      (29652126527564050197381120000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (1897736097764099212632391680000:ℤ)
    else
      (121455110256902349608473067520000:ℤ))
    else
      (if j.val < 36 then
      (7773127056441750374942276321280000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 40 then
      (-26269930845513775721742336000000:ℤ)
    else
      (-1681275574112881646191509504000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-107601636743224425356256608256000000:ℤ)
    else
      (-6886504751566363222800422928384000000:ℤ))
    else
      (if j.val < 44 then
      (-440736304100247246259227067416576000000:ℤ)
    else
      (-28207123462415823760590532314660864000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-1805255901594612720677794068138295296000000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (390464819413812794732783980039372800000000:ℤ)
    else
      (24989748442484018862898174722519859200000000:ℤ))
    else
      (if j.val < 51 then
      (1599343900318977207225483182241270988800000000:ℤ)
    else
      (102358009620414541262430923663441343283200000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (6550912615706530640795579114460245970124800000000:ℤ)
    else
      (419258407405217961010917063325455742087987200000000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (-5803699145477504489579833371717124164157440000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-371436745310560287333109335789895946506076160000000000:ℤ)
    else
      (-23771951699875858389318997490553340576388874240000000000:ℤ))
    else
      (if j.val < 59 then
      (-1521404908792054936916415839395413796888887951360000000000:ℤ)
    else
      (-97369914162691515962650613721306483000888828887040000000000:ℤ)))))))
def rowRow32 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (8:ℤ)
    else
      (if j.val < 2 then
      (512:ℤ)
    else
      (32768:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (2097152:ℤ)
    else
      (134217728:ℤ))
    else
      (if j.val < 6 then
      (8589934592:ℤ)
    else
      (549755813888:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (35184372088832:ℤ)
    else
      (2251799813685248:ℤ))
    else
      (if j.val < 10 then
      (144115188075855872:ℤ)
    else
      (32:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (2048:ℤ)
    else
      (131072:ℤ))
    else
      (if j.val < 14 then
      (8388608:ℤ)
    else
      (536870912:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (29727129600:ℤ)
    else
      (if j.val < 17 then
      (1902536294400:ℤ)
    else
      (121762322841600:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (7792788661862400:ℤ)
    else
      (498738474359193600:ℤ))
    else
      (if j.val < 21 then
      (31919262358988390400:ℤ)
    else
      (2042832790975256985600:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (130741298622416447078400:ℤ)
    else
      (8367443111834652613017600:ℤ))
    else
      (if j.val < 25 then
      (118908518400:ℤ)
    else
      (7610145177600:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (487049291366400:ℤ)
    else
      (31171154647449600:ℤ))
    else
      (if j.val < 29 then
      (110462779281899520000:ℤ)
    else
      (7069617874041569280000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (452455543938660433920000:ℤ)
    else
      (if j.val < 32 then
      (28957154812074267770880000:ℤ)
    else
      (1853257907972753137336320000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (118608506110256200789524480000:ℤ)
    else
      (7590944391056396850529566720000:ℤ))
    else
      (if j.val < 36 then
      (485820441027609398433892270080000:ℤ)
    else
      (441851117127598080000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (28278471496166277120000:ℤ)
    else
      (1809822175754641735680000:ℤ))
    else
      (if j.val < 40 then
      (410467669461152745652224000000:ℤ)
    else
      (26269930845513775721742336000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (1681275574112881646191509504000000:ℤ)
    else
      (107601636743224425356256608256000000:ℤ))
    else
      (if j.val < 44 then
      (6886504751566363222800422928384000000:ℤ)
    else
      (440736304100247246259227067416576000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (28207123462415823760590532314660864000000:ℤ)
    else
      (if j.val < 47 then
      (1641870677844610982608896000000:ℤ)
    else
      (105079723382055102886969344000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (1525253200835206229424937422028800000000:ℤ)
    else
      (97616204853453198683195995009843200000000:ℤ))
    else
      (if j.val < 51 then
      (6247437110621004715724543680629964800000000:ℤ)
    else
      (399835975079744301806370795560317747200000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (25589502405103635315607730915860335820800000000:ℤ)
    else
      (1637728153926632660198894778615061492531200000000:ℤ))
    else
      (if j.val < 55 then
      (6101012803340824917699749688115200000000:ℤ)
    else
      (5667674946755375478105306027067504066560000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (362731196592344030598739585732320260259840000000000:ℤ)
    else
      (23214796581910017958319333486868496656629760000000000:ℤ))
    else
      (if j.val < 59 then
      (1485746981242241149332437343159583786024304640000000000:ℤ)
    else
      (95087806799503433557275989962213362305555496960000000000:ℤ)))))))
def rowRow33 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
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
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (8:ℤ)
    else
      (if j.val < 17 then
      (512:ℤ)
    else
      (32768:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (2097152:ℤ)
    else
      (134217728:ℤ))
    else
      (if j.val < 21 then
      (8589934592:ℤ)
    else
      (549755813888:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (35184372088832:ℤ)
    else
      (2251799813685248:ℤ))
    else
      (if j.val < 25 then
      (32:ℤ)
    else
      (2048:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (131072:ℤ)
    else
      (8388608:ℤ))
    else
      (if j.val < 29 then
      (59454259200:ℤ)
    else
      (3805072588800:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (243524645683200:ℤ)
    else
      (if j.val < 32 then
      (15585577323724800:ℤ)
    else
      (997476948718387200:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (63838524717976780800:ℤ)
    else
      (4085665581950513971200:ℤ))
    else
      (if j.val < 36 then
      (261482597244832894156800:ℤ)
    else
      (237817036800:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (15220290355200:ℤ)
    else
      (974098582732800:ℤ))
    else
      (if j.val < 40 then
      (331388337845698560000:ℤ)
    else
      (21208853622124707840000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (1357366631815981301760000:ℤ)
    else
      (86871464436222803312640000:ℤ))
    else
      (if j.val < 44 then
      (5559773723918259412008960000:ℤ)
    else
      (355825518330768602368573440000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (22772833173169190551588700160000:ℤ)
    else
      (if j.val < 47 then
      (1325553351382794240000:ℤ)
    else
      (84835414488498831360000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (1641870677844610982608896000000:ℤ)
    else
      (105079723382055102886969344000000:ℤ))
    else
      (if j.val < 51 then
      (6725102296451526584766038016000000:ℤ)
    else
      (430406546972897701425026433024000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (27546019006265452891201691713536000000:ℤ)
    else
      (1762945216400988985036908269666304000000:ℤ))
    else
      (if j.val < 55 then
      (6567482711378443930435584000000:ℤ)
    else
      (7626266004176031147124687110144000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (488081024267265993415979975049216000000000:ℤ)
    else
      (31237185553105023578622718403149824000000000:ℤ))
    else
      (if j.val < 59 then
      (1999179875398721509031853977801588736000000000:ℤ)
    else
      (127947512025518176578038654579301679104000000000:ℤ)))))))
def rowRow34 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (8:ℤ)
    else
      (if j.val < 2 then
      (512:ℤ)
    else
      (32768:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (2097152:ℤ)
    else
      (134217728:ℤ))
    else
      (if j.val < 6 then
      (8589934592:ℤ)
    else
      (549755813888:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (35184372088832:ℤ)
    else
      (2251799813685248:ℤ))
    else
      (if j.val < 10 then
      (144115188075855872:ℤ)
    else
      (32:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (2048:ℤ)
    else
      (131072:ℤ))
    else
      (if j.val < 14 then
      (8388608:ℤ)
    else
      (536870912:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (59454259200:ℤ)
    else
      (if j.val < 17 then
      (3805072588800:ℤ)
    else
      (243524645683200:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (15585577323724800:ℤ)
    else
      (997476948718387200:ℤ))
    else
      (if j.val < 21 then
      (63838524717976780800:ℤ)
    else
      (4085665581950513971200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (261482597244832894156800:ℤ)
    else
      (16734886223669305226035200:ℤ))
    else
      (if j.val < 25 then
      (237817036800:ℤ)
    else
      (15220290355200:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (974098582732800:ℤ)
    else
      (62342309294899200:ℤ))
    else
      (if j.val < 29 then
      (441851117127598080000:ℤ)
    else
      (28278471496166277120000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (1809822175754641735680000:ℤ)
    else
      (if j.val < 32 then
      (115828619248297071083520000:ℤ)
    else
      (7413031631891012549345280000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (474434024441024803158097920000:ℤ)
    else
      (30363777564225587402118266880000:ℤ))
    else
      (if j.val < 36 then
      (1943281764110437593735569080320000:ℤ)
    else
      (1767404468510392320000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (113113885984665108480000:ℤ)
    else
      (7239288703018566942720000:ℤ))
    else
      (if j.val < 40 then
      (3283741355689221965217792000000:ℤ)
    else
      (210159446764110205773938688000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (13450204592903053169532076032000000:ℤ)
    else
      (860813093945795402850052866048000000:ℤ))
    else
      (if j.val < 44 then
      (55092038012530905782403383427072000000:ℤ)
    else
      (3525890432801977970073816539332608000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (225656987699326590084724258517286912000000:ℤ)
    else
      (if j.val < 47 then
      (13134965422756887860871168000000:ℤ)
    else
      (840637787056440823095754752000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (24404051213363299670798998752460800000000:ℤ)
    else
      (1561859277655251178931135920157491200000000:ℤ))
    else
      (if j.val < 51 then
      (99958993769936075451592698890079436800000000:ℤ)
    else
      (6397375601275908828901932728965083955200000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (409432038481658165049723694653765373132800000000:ℤ)
    else
      (26203650462826122563182316457840983880499200000000:ℤ))
    else
      (if j.val < 55 then
      (97616204853453198683195995009843200000000:ℤ)
    else
      (181365598296172015299369792866160130129920000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (11607398290955008979159666743434248328314880000000000:ℤ)
    else
      (742873490621120574666218671579791893012152320000000000:ℤ))
    else
      (if j.val < 59 then
      (47543903399751716778637994981106681152777748480000000000:ℤ)
    else
      (3042809817584109873832831678790827593777775902720000000000:ℤ)))))))
def rowRow35 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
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
      (32:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (2048:ℤ)
    else
      (131072:ℤ))
    else
      (if j.val < 14 then
      (8388608:ℤ)
    else
      (536870912:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 21 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 25 then
      (118908518400:ℤ)
    else
      (7610145177600:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (487049291366400:ℤ)
    else
      (31171154647449600:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (441851117127598080000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (28278471496166277120000:ℤ)
    else
      (1809822175754641735680000:ℤ))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (1641870677844610982608896000000:ℤ)
    else
      (105079723382055102886969344000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (6101012803340824917699749688115200000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow36 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (192:ℤ)
    else
      (20480:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (1835008:ℤ)
    else
      (150994944:ℤ))
    else
      (if j.val < 6 then
      (11811160064:ℤ)
    else
      (893353197568:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (65970697666560:ℤ)
    else
      (4785074604081152:ℤ))
    else
      (if j.val < 10 then
      (342273571680157696:ℤ)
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
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-7431782400:ℤ)
    else
      (if j.val < 17 then
      (-1426902220800:ℤ)
    else
      (-152202903552000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-13637380158259200:ℤ)
    else
      (-1122161567308185600:ℤ))
    else
      (if j.val < 21 then
      (-87777971487218073600:ℤ)
    else
      (-6639206570669585203200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-490279869834061676544000:ℤ)
    else
      (-35561633225297273605324800:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (55231389640949760000:ℤ)
    else
      (10604426811062353920000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (1131138859846651084800000:ℤ)
    else
      (if j.val < 32 then
      (101350041842259937198080000:ℤ)
    else
      (8339660585877389118013440000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (652346783606409104342384640000:ℤ)
    else
      (49341138541866579528442183680000:ℤ))
    else
      (if j.val < 36 then
      (3643653307707070488254192025600000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 40 then
      (-410467669461152745652224000000:ℤ)
    else
      (-78809792536541327165227008000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-8406377870564408230957547520000000:ℤ)
    else
      (-753211457202570977493796257792000000:ℤ))
    else
      (if j.val < 44 then
      (-61978542764097269005203806355456000000:ℤ)
    else
      (-4848099345102719708851497741582336000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-366692605011405708887676920090591232000000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (3050506401670412458849874844057600000000:ℤ)
    else
      (585697229120719192099175970059059200000000:ℤ))
    else
      (if j.val < 51 then
      (62474371106210047157245436806299648000000000:ℤ)
    else
      (5597703651116420225289191137844448460800000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (460611043291865435680939156485486044774400000000:ℤ)
    else
      (36030019386385918524375685129531352835686400000000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (-22670699787021501912421224108270016266240000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-4352774359108128367184875028787843123118080000000000:ℤ)
    else
      (-464295931638200359166386669737369933132595200000000000:ℤ))
    else
      (if j.val < 59 then
      (-41600915474782752181308245608468346008680529920000000000:ℤ)
    else
      (-3423161044782123608061935638639681042999997890560000000000:ℤ)))))))
def rowRow37 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (192:ℤ)
    else
      (20480:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (1835008:ℤ)
    else
      (150994944:ℤ))
    else
      (if j.val < 6 then
      (11811160064:ℤ)
    else
      (893353197568:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (65970697666560:ℤ)
    else
      (4785074604081152:ℤ))
    else
      (if j.val < 10 then
      (342273571680157696:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (768:ℤ)
    else
      (81920:ℤ))
    else
      (if j.val < 14 then
      (7340032:ℤ)
    else
      (603979776:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (3715891200:ℤ)
    else
      (if j.val < 17 then
      (713451110400:ℤ)
    else
      (76101451776000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (6818690079129600:ℤ)
    else
      (561080783654092800:ℤ))
    else
      (if j.val < 21 then
      (43888985743609036800:ℤ)
    else
      (3319603285334792601600:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (245139934917030838272000:ℤ)
    else
      (17780816612648636802662400:ℤ))
    else
      (if j.val < 25 then
      (14863564800:ℤ)
    else
      (2853804441600:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (304405807104000:ℤ)
    else
      (27274760316518400:ℤ))
    else
      (if j.val < 29 then
      (13807847410237440000:ℤ)
    else
      (2651106702765588480000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (282784714961662771200000:ℤ)
    else
      (if j.val < 32 then
      (25337510460564984299520000:ℤ)
    else
      (2084915146469347279503360000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (163086695901602276085596160000:ℤ)
    else
      (12335284635466644882110545920000:ℤ))
    else
      (if j.val < 36 then
      (910913326926767622063548006400000:ℤ)
    else
      (55231389640949760000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (10604426811062353920000:ℤ)
    else
      (1131138859846651084800000:ℤ))
    else
      (if j.val < 40 then
      (51308458682644093206528000000:ℤ)
    else
      (9851224067067665895653376000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (1050797233820551028869693440000000:ℤ)
    else
      (94151432150321372186724532224000000:ℤ))
    else
      (if j.val < 44 then
      (7747317845512158625650475794432000000:ℤ)
    else
      (606012418137839963606437217697792000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (45836575626425713610959615011323904000000:ℤ)
    else
      (if j.val < 47 then
      (205233834730576372826112000000:ℤ)
    else
      (39404896268270663582613504000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (190656650104400778678117177753600000000:ℤ)
    else
      (36606076820044949506198498128691200000000:ℤ))
    else
      (if j.val < 51 then
      (3904648194138127947327839800393728000000000:ℤ)
    else
      (349856478194776264080574446115278028800000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (28788190205741589730058697280342877798400000000:ℤ)
    else
      (2251876211649119907773480320595709552230400000000:ℤ))
    else
      (if j.val < 55 then
      (762626600417603114712468711014400000000:ℤ)
    else
      (708459368344421934763163253383438008320000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (136024198722129011474527344649620097597440000000000:ℤ)
    else
      (14509247863693761223949583429292810410393600000000000:ℤ))
    else
      (if j.val < 59 then
      (1300028608586961005665882675264635812771266560000000000:ℤ)
    else
      (106973782649441362751935488707490032593749934080000000000:ℤ)))))))
def rowRow38 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (10:ℤ)
    else
      (if j.val < 2 then
      (1000:ℤ)
    else
      (100000:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (10000000:ℤ)
    else
      (1000000000:ℤ))
    else
      (if j.val < 6 then
      (100000000000:ℤ)
    else
      (10000000000000:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1000000000000000:ℤ)
    else
      (100000000000000000:ℤ))
    else
      (if j.val < 10 then
      (10000000000000000000:ℤ)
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
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (408748032000:ℤ)
    else
      (if j.val < 17 then
      (40874803200000:ℤ)
    else
      (4087480320000000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (408748032000000000:ℤ)
    else
      (40874803200000000000:ℤ))
    else
      (if j.val < 21 then
      (4087480320000000000000:ℤ)
    else
      (408748032000000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (40874803200000000000000000:ℤ)
    else
      (4087480320000000000000000000:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (16707495366387302400000:ℤ)
    else
      (1670749536638730240000000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (167074953663873024000000000:ℤ)
    else
      (if j.val < 32 then
      (16707495366387302400000000000:ℤ)
    else
      (1670749536638730240000000000000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (167074953663873024000000000000000:ℤ)
    else
      (16707495366387302400000000000000000:ℤ))
    else
      (if j.val < 36 then
      (1670749536638730240000000000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 40 then
      (682915585065992880578887680000000:ℤ)
    else
      (68291558506599288057888768000000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (6829155850659928805788876800000000000:ℤ)
    else
      (682915585065992880578887680000000000000:ℤ))
    else
      (if j.val < 44 then
      (68291558506599288057888768000000000000000:ℤ)
    else
      (6829155850659928805788876800000000000000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (682915585065992880578887680000000000000000000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (27914040141785318006263135994904576000000000:ℤ)
    else
      (2791404014178531800626313599490457600000000000:ℤ))
    else
      (if j.val < 51 then
      (279140401417853180062631359949045760000000000000:ℤ)
    else
      (27914040141785318006263135994904576000000000000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (2791404014178531800626313599490457600000000000000000:ℤ)
    else
      (279140401417853180062631359949045760000000000000000000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (1140980897312374970155422051206560746779443200000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (114098089731237497015542205120656074677944320000000000000:ℤ)
    else
      (11409808973123749701554220512065607467794432000000000000000:ℤ))
    else
      (if j.val < 59 then
      (1140980897312374970155422051206560746779443200000000000000000:ℤ)
    else
      (114098089731237497015542205120656074677944320000000000000000000:ℤ)))))))
def rowRow39 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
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
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (10:ℤ)
    else
      (if j.val < 17 then
      (1000:ℤ)
    else
      (100000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (10000000:ℤ)
    else
      (1000000000:ℤ))
    else
      (if j.val < 21 then
      (100000000000:ℤ)
    else
      (10000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (1000000000000000:ℤ)
    else
      (100000000000000000:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (817496064000:ℤ)
    else
      (81749606400000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (8174960640000000:ℤ)
    else
      (if j.val < 32 then
      (817496064000000000:ℤ)
    else
      (81749606400000000000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (8174960640000000000000:ℤ)
    else
      (817496064000000000000000:ℤ))
    else
      (if j.val < 36 then
      (81749606400000000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 40 then
      (50122486099161907200000:ℤ)
    else
      (5012248609916190720000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (501224860991619072000000000:ℤ)
    else
      (50122486099161907200000000000:ℤ))
    else
      (if j.val < 44 then
      (5012248609916190720000000000000:ℤ)
    else
      (501224860991619072000000000000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (50122486099161907200000000000000000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (2731662340263971522315550720000000:ℤ)
    else
      (273166234026397152231555072000000000:ℤ))
    else
      (if j.val < 51 then
      (27316623402639715223155507200000000000:ℤ)
    else
      (2731662340263971522315550720000000000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (273166234026397152231555072000000000000000:ℤ)
    else
      (27316623402639715223155507200000000000000000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (139570200708926590031315679974522880000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (13957020070892659003131567997452288000000000000:ℤ)
    else
      (1395702007089265900313156799745228800000000000000:ℤ))
    else
      (if j.val < 59 then
      (139570200708926590031315679974522880000000000000000:ℤ)
    else
      (13957020070892659003131567997452288000000000000000000:ℤ)))))))
def rowRow40 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (10:ℤ)
    else
      (if j.val < 2 then
      (1000:ℤ)
    else
      (100000:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (10000000:ℤ)
    else
      (1000000000:ℤ))
    else
      (if j.val < 6 then
      (100000000000:ℤ)
    else
      (10000000000000:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1000000000000000:ℤ)
    else
      (100000000000000000:ℤ))
    else
      (if j.val < 10 then
      (10000000000000000000:ℤ)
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
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (817496064000:ℤ)
    else
      (if j.val < 17 then
      (81749606400000:ℤ)
    else
      (8174960640000000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (817496064000000000:ℤ)
    else
      (81749606400000000000:ℤ))
    else
      (if j.val < 21 then
      (8174960640000000000000:ℤ)
    else
      (817496064000000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (81749606400000000000000000:ℤ)
    else
      (8174960640000000000000000000:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (66829981465549209600000:ℤ)
    else
      (6682998146554920960000000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (668299814655492096000000000:ℤ)
    else
      (if j.val < 32 then
      (66829981465549209600000000000:ℤ)
    else
      (6682998146554920960000000000000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (668299814655492096000000000000000:ℤ)
    else
      (66829981465549209600000000000000000:ℤ))
    else
      (if j.val < 36 then
      (6682998146554920960000000000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 40 then
      (5463324680527943044631101440000000:ℤ)
    else
      (546332468052794304463110144000000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (54633246805279430446311014400000000000:ℤ)
    else
      (5463324680527943044631101440000000000000:ℤ))
    else
      (if j.val < 44 then
      (546332468052794304463110144000000000000000:ℤ)
    else
      (54633246805279430446311014400000000000000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (5463324680527943044631101440000000000000000000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (446624642268565088100210175918473216000000000:ℤ)
    else
      (44662464226856508810021017591847321600000000000:ℤ))
    else
      (if j.val < 51 then
      (4466246422685650881002101759184732160000000000000:ℤ)
    else
      (446624642268565088100210175918473216000000000000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (44662464226856508810021017591847321600000000000000000:ℤ)
    else
      (4466246422685650881002101759184732160000000000000000000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (36511388713995999044973505638609943896942182400000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (3651138871399599904497350563860994389694218240000000000000:ℤ)
    else
      (365113887139959990449735056386099438969421824000000000000000:ℤ))
    else
      (if j.val < 59 then
      (36511388713995999044973505638609943896942182400000000000000000:ℤ)
    else
      (3651138871399599904497350563860994389694218240000000000000000000:ℤ)))))))
def rowRow41 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (10:ℤ)
    else
      (if j.val < 2 then
      (1000:ℤ)
    else
      (100000:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (10000000:ℤ)
    else
      (1000000000:ℤ))
    else
      (if j.val < 6 then
      (100000000000:ℤ)
    else
      (10000000000000:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1000000000000000:ℤ)
    else
      (100000000000000000:ℤ))
    else
      (if j.val < 10 then
      (10000000000000000000:ℤ)
    else
      (40:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (4000:ℤ)
    else
      (400000:ℤ))
    else
      (if j.val < 14 then
      (40000000:ℤ)
    else
      (4000000000:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-204374016000:ℤ)
    else
      (if j.val < 17 then
      (-20437401600000:ℤ)
    else
      (-2043740160000000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-204374016000000000:ℤ)
    else
      (-20437401600000000000:ℤ))
    else
      (if j.val < 21 then
      (-2043740160000000000000:ℤ)
    else
      (-204374016000000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-20437401600000000000000000:ℤ)
    else
      (-2043740160000000000000000000:ℤ))
    else
      (if j.val < 25 then
      (-817496064000:ℤ)
    else
      (-81749606400000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-8174960640000000:ℤ)
    else
      (-817496064000000000:ℤ))
    else
      (if j.val < 29 then
      (4176873841596825600000:ℤ)
    else
      (417687384159682560000000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (41768738415968256000000000:ℤ)
    else
      (if j.val < 32 then
      (4176873841596825600000000000:ℤ)
    else
      (417687384159682560000000000000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (41768738415968256000000000000000:ℤ)
    else
      (4176873841596825600000000000000000:ℤ))
    else
      (if j.val < 36 then
      (417687384159682560000000000000000000:ℤ)
    else
      (16707495366387302400000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (1670749536638730240000000:ℤ)
    else
      (167074953663873024000000000:ℤ))
    else
      (if j.val < 40 then
      (-85364448133249110072360960000000:ℤ)
    else
      (-8536444813324911007236096000000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-853644481332491100723609600000000000:ℤ)
    else
      (-85364448133249110072360960000000000000:ℤ))
    else
      (if j.val < 44 then
      (-8536444813324911007236096000000000000000:ℤ)
    else
      (-853644481332491100723609600000000000000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-85364448133249110072360960000000000000000000:ℤ)
    else
      (if j.val < 47 then
      (-341457792532996440289443840000000:ℤ)
    else
      (-34145779253299644028944384000000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (1744627508861582375391445999681536000000000:ℤ)
    else
      (174462750886158237539144599968153600000000000:ℤ))
    else
      (if j.val < 51 then
      (17446275088615823753914459996815360000000000000:ℤ)
    else
      (1744627508861582375391445999681536000000000000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (174462750886158237539144599968153600000000000000000:ℤ)
    else
      (17446275088615823753914459996815360000000000000000000:ℤ))
    else
      (if j.val < 55 then
      (6978510035446329501565783998726144000000000:ℤ)
    else
      (-35655653041011717817356939100205023336857600000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-3565565304101171781735693910020502333685760000000000000:ℤ)
    else
      (-356556530410117178173569391002050233368576000000000000000:ℤ))
    else
      (if j.val < 59 then
      (-35655653041011717817356939100205023336857600000000000000000:ℤ)
    else
      (-3565565304101171781735693910020502333685760000000000000000000:ℤ)))))))
def rowRow42 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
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
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (10:ℤ)
    else
      (if j.val < 17 then
      (1000:ℤ)
    else
      (100000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (10000000:ℤ)
    else
      (1000000000:ℤ))
    else
      (if j.val < 21 then
      (100000000000:ℤ)
    else
      (10000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (1000000000000000:ℤ)
    else
      (100000000000000000:ℤ))
    else
      (if j.val < 25 then
      (40:ℤ)
    else
      (4000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (400000:ℤ)
    else
      (40000000:ℤ))
    else
      (if j.val < 29 then
      (-408748032000:ℤ)
    else
      (-40874803200000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (-4087480320000000:ℤ)
    else
      (if j.val < 32 then
      (-408748032000000000:ℤ)
    else
      (-40874803200000000000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (-4087480320000000000000:ℤ)
    else
      (-408748032000000000000000:ℤ))
    else
      (if j.val < 36 then
      (-40874803200000000000000000:ℤ)
    else
      (-1634992128000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (-163499212800000:ℤ)
    else
      (-16349921280000000:ℤ))
    else
      (if j.val < 40 then
      (12530621524790476800000:ℤ)
    else
      (1253062152479047680000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (125306215247904768000000000:ℤ)
    else
      (12530621524790476800000000000:ℤ))
    else
      (if j.val < 44 then
      (1253062152479047680000000000000:ℤ)
    else
      (125306215247904768000000000000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (12530621524790476800000000000000000:ℤ)
    else
      (if j.val < 47 then
      (50122486099161907200000:ℤ)
    else
      (5012248609916190720000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (-341457792532996440289443840000000:ℤ)
    else
      (-34145779253299644028944384000000000:ℤ))
    else
      (if j.val < 51 then
      (-3414577925329964402894438400000000000:ℤ)
    else
      (-341457792532996440289443840000000000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-34145779253299644028944384000000000000000:ℤ)
    else
      (-3414577925329964402894438400000000000000000:ℤ))
    else
      (if j.val < 55 then
      (-1365831170131985761157775360000000:ℤ)
    else
      (8723137544307911876957229998407680000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (872313754430791187695722999840768000000000000:ℤ)
    else
      (87231375443079118769572299984076800000000000000:ℤ))
    else
      (if j.val < 59 then
      (8723137544307911876957229998407680000000000000000:ℤ)
    else
      (872313754430791187695722999840768000000000000000000:ℤ)))))))
def rowRow43 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (10:ℤ)
    else
      (if j.val < 2 then
      (1000:ℤ)
    else
      (100000:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (10000000:ℤ)
    else
      (1000000000:ℤ))
    else
      (if j.val < 6 then
      (100000000000:ℤ)
    else
      (10000000000000:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1000000000000000:ℤ)
    else
      (100000000000000000:ℤ))
    else
      (if j.val < 10 then
      (10000000000000000000:ℤ)
    else
      (40:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (4000:ℤ)
    else
      (400000:ℤ))
    else
      (if j.val < 14 then
      (40000000:ℤ)
    else
      (4000000000:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-408748032000:ℤ)
    else
      (if j.val < 17 then
      (-40874803200000:ℤ)
    else
      (-4087480320000000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-408748032000000000:ℤ)
    else
      (-40874803200000000000:ℤ))
    else
      (if j.val < 21 then
      (-4087480320000000000000:ℤ)
    else
      (-408748032000000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-40874803200000000000000000:ℤ)
    else
      (-4087480320000000000000000000:ℤ))
    else
      (if j.val < 25 then
      (-1634992128000:ℤ)
    else
      (-163499212800000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-16349921280000000:ℤ)
    else
      (-1634992128000000000:ℤ))
    else
      (if j.val < 29 then
      (16707495366387302400000:ℤ)
    else
      (1670749536638730240000000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (167074953663873024000000000:ℤ)
    else
      (if j.val < 32 then
      (16707495366387302400000000000:ℤ)
    else
      (1670749536638730240000000000000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (167074953663873024000000000000000:ℤ)
    else
      (16707495366387302400000000000000000:ℤ))
    else
      (if j.val < 36 then
      (1670749536638730240000000000000000000:ℤ)
    else
      (66829981465549209600000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (6682998146554920960000000:ℤ)
    else
      (668299814655492096000000000:ℤ))
    else
      (if j.val < 40 then
      (-682915585065992880578887680000000:ℤ)
    else
      (-68291558506599288057888768000000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-6829155850659928805788876800000000000:ℤ)
    else
      (-682915585065992880578887680000000000000:ℤ))
    else
      (if j.val < 44 then
      (-68291558506599288057888768000000000000000:ℤ)
    else
      (-6829155850659928805788876800000000000000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-682915585065992880578887680000000000000000000:ℤ)
    else
      (if j.val < 47 then
      (-2731662340263971522315550720000000:ℤ)
    else
      (-273166234026397152231555072000000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (27914040141785318006263135994904576000000000:ℤ)
    else
      (2791404014178531800626313599490457600000000000:ℤ))
    else
      (if j.val < 51 then
      (279140401417853180062631359949045760000000000000:ℤ)
    else
      (27914040141785318006263135994904576000000000000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (2791404014178531800626313599490457600000000000000000:ℤ)
    else
      (279140401417853180062631359949045760000000000000000000:ℤ))
    else
      (if j.val < 55 then
      (111656160567141272025052543979618304000000000:ℤ)
    else
      (-1140980897312374970155422051206560746779443200000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-114098089731237497015542205120656074677944320000000000000:ℤ)
    else
      (-11409808973123749701554220512065607467794432000000000000000:ℤ))
    else
      (if j.val < 59 then
      (-1140980897312374970155422051206560746779443200000000000000000:ℤ)
    else
      (-114098089731237497015542205120656074677944320000000000000000000:ℤ)))))))
def rowRow44 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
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
      (40:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (4000:ℤ)
    else
      (400000:ℤ))
    else
      (if j.val < 14 then
      (40000000:ℤ)
    else
      (4000000000:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (0:ℤ)
    else
      (if j.val < 17 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 21 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 25 then
      (-817496064000:ℤ)
    else
      (-81749606400000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-8174960640000000:ℤ)
    else
      (-817496064000000000:ℤ))
    else
      (if j.val < 29 then
      (0:ℤ)
    else
      (0:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (0:ℤ)
    else
      (if j.val < 32 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
    else
      (16707495366387302400000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (1670749536638730240000000:ℤ)
    else
      (167074953663873024000000000:ℤ))
    else
      (if j.val < 40 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (-341457792532996440289443840000000:ℤ)
    else
      (-34145779253299644028944384000000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 51 then
      (0:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (6978510035446329501565783998726144000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 59 then
      (0:ℤ)
    else
      (0:ℤ)))))))
def rowRow45 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (300:ℤ)
    else
      (50000:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (7000000:ℤ)
    else
      (900000000:ℤ))
    else
      (if j.val < 6 then
      (110000000000:ℤ)
    else
      (13000000000000:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1500000000000000:ℤ)
    else
      (170000000000000000:ℤ))
    else
      (if j.val < 10 then
      (19000000000000000000:ℤ)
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
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (40874803200:ℤ)
    else
      (if j.val < 17 then
      (12262440960000:ℤ)
    else
      (2043740160000000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (286123622400000000:ℤ)
    else
      (36787322880000000000:ℤ))
    else
      (if j.val < 21 then
      (4496228352000000000000:ℤ)
    else
      (531372441600000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (61312204800000000000000000:ℤ)
    else
      (6948716544000000000000000000:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (1670749536638730240000:ℤ)
    else
      (501224860991619072000000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (83537476831936512000000000:ℤ)
    else
      (if j.val < 32 then
      (11695246756471111680000000000:ℤ)
    else
      (1503674582974857216000000000000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (183782449030260326400000000000000:ℤ)
    else
      (21719743976303493120000000000000000:ℤ))
    else
      (if j.val < 36 then
      (2506124304958095360000000000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 40 then
      (68291558506599288057888768000000:ℤ)
    else
      (20487467551979786417366630400000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (3414577925329964402894438400000000000:ℤ)
    else
      (478040909546195016405221376000000000000:ℤ))
    else
      (if j.val < 44 then
      (61462402655939359252099891200000000000000:ℤ)
    else
      (7512071435725921686367764480000000000000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (887790260585790744752553984000000000000000000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (2791404014178531800626313599490457600000000:ℤ)
    else
      (837421204253559540187894079847137280000000000:ℤ))
    else
      (if j.val < 51 then
      (139570200708926590031315679974522880000000000000:ℤ)
    else
      (19539828099249722604384195196433203200000000000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (2512263612760678620563682239541411840000000000000000:ℤ)
    else
      (307054441559638498068894495943950336000000000000000000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (114098089731237497015542205120656074677944320000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (34229426919371249104662661536196822403383296000000000000:ℤ)
    else
      (5704904486561874850777110256032803733897216000000000000000:ℤ))
    else
      (if j.val < 59 then
      (798686628118662479108795435844592522745610240000000000000000:ℤ)
    else
      (102688280758113747313987984608590467210149888000000000000000000:ℤ)))))))
def rowRow46 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (300:ℤ)
    else
      (50000:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (7000000:ℤ)
    else
      (900000000:ℤ))
    else
      (if j.val < 6 then
      (110000000000:ℤ)
    else
      (13000000000000:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (1500000000000000:ℤ)
    else
      (170000000000000000:ℤ))
    else
      (if j.val < 10 then
      (19000000000000000000:ℤ)
    else
      (4:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (1200:ℤ)
    else
      (200000:ℤ))
    else
      (if j.val < 14 then
      (28000000:ℤ)
    else
      (3600000000:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-20437401600:ℤ)
    else
      (if j.val < 17 then
      (-6131220480000:ℤ)
    else
      (-1021870080000000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-143061811200000000:ℤ)
    else
      (-18393661440000000000:ℤ))
    else
      (if j.val < 21 then
      (-2248114176000000000000:ℤ)
    else
      (-265686220800000000000000:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-30656102400000000000000000:ℤ)
    else
      (-3474358272000000000000000000:ℤ))
    else
      (if j.val < 25 then
      (-81749606400:ℤ)
    else
      (-24524881920000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-4087480320000000:ℤ)
    else
      (-572247244800000000:ℤ))
    else
      (if j.val < 29 then
      (417687384159682560000:ℤ)
    else
      (125306215247904768000000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (20884369207984128000000000:ℤ)
    else
      (if j.val < 32 then
      (2923811689117777920000000000:ℤ)
    else
      (375918645743714304000000000000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (45945612257565081600000000000000:ℤ)
    else
      (5429935994075873280000000000000000:ℤ))
    else
      (if j.val < 36 then
      (626531076239523840000000000000000000:ℤ)
    else
      (1670749536638730240000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (501224860991619072000000:ℤ)
    else
      (83537476831936512000000000:ℤ))
    else
      (if j.val < 40 then
      (-8536444813324911007236096000000:ℤ)
    else
      (-2560933443997473302170828800000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-426822240666245550361804800000000000:ℤ)
    else
      (-59755113693274377050652672000000000000:ℤ))
    else
      (if j.val < 44 then
      (-7682800331992419906512486400000000000000:ℤ)
    else
      (-939008929465740210795970560000000000000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-110973782573223843094069248000000000000000000:ℤ)
    else
      (if j.val < 47 then
      (-34145779253299644028944384000000:ℤ)
    else
      (-10243733775989893208683315200000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (174462750886158237539144599968153600000000:ℤ)
    else
      (52338825265847471261743379990446080000000000:ℤ))
    else
      (if j.val < 51 then
      (8723137544307911876957229998407680000000000000:ℤ)
    else
      (1221239256203107662774012199777075200000000000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (157016475797542413785230139971338240000000000000000:ℤ)
    else
      (19190902597477406129305905996496896000000000000000000:ℤ))
    else
      (if j.val < 55 then
      (697851003544632950156578399872614400000000:ℤ)
    else
      (-3565565304101171781735693910020502333685760000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-1069669591230351534520708173006150700105728000000000000:ℤ)
    else
      (-178278265205058589086784695501025116684288000000000000000:ℤ))
    else
      (if j.val < 59 then
      (-24958957128708202472149857370143516335800320000000000000000:ℤ)
    else
      (-3209008773691054603562124519018452100317184000000000000000000:ℤ)))))))
def rowRow47 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (12:ℤ)
    else
      (if j.val < 2 then
      (1728:ℤ)
    else
      (248832:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (35831808:ℤ)
    else
      (5159780352:ℤ))
    else
      (if j.val < 6 then
      (743008370688:ℤ)
    else
      (106993205379072:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (15407021574586368:ℤ)
    else
      (2218611106740436992:ℤ))
    else
      (if j.val < 10 then
      (319479999370622926848:ℤ)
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
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-5885971660800:ℤ)
    else
      (if j.val < 17 then
      (-847579919155200:ℤ)
    else
      (-122051508358348800:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-17575417203602227200:ℤ)
    else
      (-2530860077318720716800:ℤ))
    else
      (if j.val < 21 then
      (-364443851133895783219200:ℤ)
    else
      (-52479914563280992783564800:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-7557107697112462960833331200:ℤ)
    else
      (-1088223508384194666359999692800:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (2887055199311725854720000:ℤ)
    else
      (415735948700888523079680000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (59865976612927947323473920000:ℤ)
    else
      (if j.val < 32 then
      (8620700632261624414580244480000:ℤ)
    else
      (1241380891045673915699555205120000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (178758848310577043860735949537280000:ℤ)
    else
      (25741274156723094315945976733368320000:ℤ))
    else
      (if j.val < 36 then
      (3706743478568125581496220649605038080000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 40 then
      (-1416093757192842837168381493248000000:ℤ)
    else
      (-203917501035769368552246935027712000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-29364120149150789071523558643990528000000:ℤ)
    else
      (-4228433301477713626299392444734636032000000:ℤ))
    else
      (if j.val < 44 then
      (-608894395412790762187112512041787588608000000:ℤ)
    else
      (-87680792939441869754944201734017412759552000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-12626034183279629244711965049698507437375488000000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (694590643656072425013446865588409545523200000000:ℤ)
    else
      (100021052686474429201936348644730974555340800000000:ℤ))
    else
      (if j.val < 51 then
      (14403031586852317805078834204841260335969075200000000:ℤ)
    else
      (2074036548506733763931352125497141488379546828800000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (298661262984969662006114706071588374326654743347200000000:ℤ)
    else
      (43007221869835631328880517674308725903038283041996800000000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (-340695070368039466288456775814997108491146892410880000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-49060090132997683145537775717359583622725152507166720000000000:ℤ)
    else
      (-7064652979151666372957439703299780041672421961032007680000000000:ℤ))
    else
      (if j.val < 59 then
      (-1017310028997839957705871317275168326000828762388609105920000000000:ℤ)
    else
      (-146492644175688953909645469687624238944119341783959711252480000000000:ℤ)))))))
def rowRow48 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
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
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (12:ℤ)
    else
      (if j.val < 17 then
      (1728:ℤ)
    else
      (248832:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (35831808:ℤ)
    else
      (5159780352:ℤ))
    else
      (if j.val < 21 then
      (743008370688:ℤ)
    else
      (106993205379072:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (15407021574586368:ℤ)
    else
      (2218611106740436992:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (-11771943321600:ℤ)
    else
      (-1695159838310400:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (-244103016716697600:ℤ)
    else
      (if j.val < 32 then
      (-35150834407204454400:ℤ)
    else
      (-5061720154637441433600:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (-728887702267791566438400:ℤ)
    else
      (-104959829126561985567129600:ℤ))
    else
      (if j.val < 36 then
      (-15114215394224925921666662400:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 40 then
      (8661165597935177564160000:ℤ)
    else
      (1247207846102665569239040000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (179597929838783841970421760000:ℤ)
    else
      (25862101896784873243740733440000:ℤ))
    else
      (if j.val < 44 then
      (3724142673137021747098665615360000:ℤ)
    else
      (536276544931731131582207848611840000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (77223822470169282947837930200104960000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (-5664375028771371348673525972992000000:ℤ)
    else
      (-815670004143077474208987740110848000000:ℤ))
    else
      (if j.val < 51 then
      (-117456480596603156286094234575962112000000:ℤ)
    else
      (-16913733205910854505197569778938544128000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-2435577581651163048748450048167150354432000000:ℤ)
    else
      (-350723171757767479019776806936069651038208000000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (3472953218280362125067234327942047727616000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (500105263432372146009681743223654872776704000000000:ℤ)
    else
      (72015157934261589025394171024206301679845376000000000:ℤ))
    else
      (if j.val < 59 then
      (10370182742533668819656760627485707441897734144000000000:ℤ)
    else
      (1493306314924848310030573530357941871633273716736000000000:ℤ)))))))
def rowRow49 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (12:ℤ)
    else
      (if j.val < 2 then
      (1728:ℤ)
    else
      (248832:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (35831808:ℤ)
    else
      (5159780352:ℤ))
    else
      (if j.val < 6 then
      (743008370688:ℤ)
    else
      (106993205379072:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (15407021574586368:ℤ)
    else
      (2218611106740436992:ℤ))
    else
      (if j.val < 10 then
      (319479999370622926848:ℤ)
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
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-11771943321600:ℤ)
    else
      (if j.val < 17 then
      (-1695159838310400:ℤ)
    else
      (-244103016716697600:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-35150834407204454400:ℤ)
    else
      (-5061720154637441433600:ℤ))
    else
      (if j.val < 21 then
      (-728887702267791566438400:ℤ)
    else
      (-104959829126561985567129600:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-15114215394224925921666662400:ℤ)
    else
      (-2176447016768389332719999385600:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 29 then
      (11548220797246903418880000:ℤ)
    else
      (1662943794803554092318720000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (239463906451711789293895680000:ℤ)
    else
      (if j.val < 32 then
      (34482802529046497658320977920000:ℤ)
    else
      (4965523564182695662798220820480000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (715035393242308175442943798149120000:ℤ)
    else
      (102965096626892377263783906933473280000:ℤ))
    else
      (if j.val < 36 then
      (14826973914272502325984882598420152320000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (0:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 40 then
      (-11328750057542742697347051945984000000:ℤ)
    else
      (-1631340008286154948417975480221696000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-234912961193206312572188469151924224000000:ℤ)
    else
      (-33827466411821709010395139557877088256000000:ℤ))
    else
      (if j.val < 44 then
      (-4871155163302326097496900096334300708864000000:ℤ)
    else
      (-701446343515534958039553613872139302076416000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-101008273466237033957695720397588059499003904000000:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (11113450298497158800215149849414552728371200000000:ℤ)
    else
      (1600336842983590867230981578315695592885452800000000:ℤ))
    else
      (if j.val < 51 then
      (230448505389637084881261347277460165375505203200000000:ℤ)
    else
      (33184584776107740222901634007954263814072749260800000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (4778580207759514592097835297145413989226475893555200000000:ℤ)
    else
      (688115549917370101262088282788939614448612528671948800000000:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
    else
      (-10902242251777262921230616826079907471716700557148160000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-1569922884255925860657208822955506675927204880229335040000000000:ℤ)
    else
      (-226068895332853323934638070505592961333517502753024245760000000000:ℤ))
    else
      (if j.val < 59 then
      (-32553920927930878646587882152805386432026520396435491389440000000000:ℤ)
    else
      (-4687764613622046525108655030003975646211818937086710760079360000000000:ℤ)))))))
end
end Conjectures.Erdos.P931.IntegerK13L3D5
