module
public import Erdos931.Integer.Parameters.K12L3D5.IntegerK12L3D5Shard00Rows0

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerK12L3D5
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
      (488281250000:ℤ))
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
      (123863040:ℤ)
    else
      (9289728000:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (387072000000:ℤ)
    else
      (if j.val < 17 then
      (13547520000000:ℤ)
    else
      (435456000000000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (13305600000000000:ℤ)
    else
      (393120000000000000:ℤ))
    else
      (if j.val < 21 then
      (11340000000000000000:ℤ)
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
      (0:ℤ)
    else
      (153420526780416000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (7671026339020800000:ℤ)
    else
      (287663487713280000000:ℤ))
    else
      (if j.val < 29 then
      (9588782923776000000000:ℤ)
    else
      (299649466368000000000000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (8989483991040000000000000:ℤ)
    else
      (if j.val < 32 then
      (262193283072000000000000000:ℤ)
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
      (1900313284542373822464000:ℤ)
    else
      (142523496340678036684800000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (5938479014194918195200000000:ℤ)
    else
      (207846765496822136832000000000:ℤ))
    else
      (if j.val < 40 then
      (6680788890969282969600000000000:ℤ)
    else
      (204135216112950312960000000000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (6031267748791713792000000000000000:ℤ)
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
      (2353785803758034304668113305600000:ℤ)
    else
      (if j.val < 47 then
      (117689290187901715233405665280000000:ℤ)
    else
      (4413348382046314321252712448000000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (147111612734877144041757081600000000000:ℤ)
    else
      (4597237897964910751304908800000000000000:ℤ))
    else
      (if j.val < 51 then
      (137917136938947322539147264000000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (29154706516231355340047870509606502400000:ℤ))
    else
      (if j.val < 55 then
      (2186602988717351650503590288220487680000000:ℤ)
    else
      (91108457863222985437649595342520320000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (3188796025212804490317735836988211200000000000:ℤ)
    else
      (102497015096125858617355794760335360000000000000:ℤ))
    else
      (if j.val < 59 then
      (3131853239048290124419204839899136000000000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow26 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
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
      (488281250000:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (40:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (2000:ℤ)
    else
      (75000:ℤ))
    else
      (if j.val < 14 then
      (-61931520:ℤ)
    else
      (-4644864000:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-193536000000:ℤ)
    else
      (if j.val < 17 then
      (-6773760000000:ℤ)
    else
      (-217728000000000:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-6652800000000000:ℤ)
    else
      (-196560000000000000:ℤ))
    else
      (if j.val < 21 then
      (-5670000000000000000:ℤ)
    else
      (-247726080:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-18579456000:ℤ)
    else
      (-774144000000:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (38355131695104000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (1917756584755200000:ℤ)
    else
      (71915871928320000000:ℤ))
    else
      (if j.val < 29 then
      (2397195730944000000000:ℤ)
    else
      (74912366592000000000000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (2247370997760000000000000:ℤ)
    else
      (if j.val < 32 then
      (65548320768000000000000000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (153420526780416000:ℤ)
    else
      (7671026339020800000:ℤ))
    else
      (if j.val < 36 then
      (-237539160567796727808000:ℤ)
    else
      (-17815437042584754585600000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (-742309876774364774400000000:ℤ)
    else
      (-25980845687102767104000000000:ℤ))
    else
      (if j.val < 40 then
      (-835098611371160371200000000000:ℤ)
    else
      (-25516902014118789120000000000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-753908468598964224000000000000000:ℤ)
    else
      (-950156642271186911232000:ℤ))
    else
      (if j.val < 44 then
      (-71261748170339018342400000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (147111612734877144041757081600000:ℤ)
    else
      (if j.val < 47 then
      (7355580636743857202087854080000000:ℤ)
    else
      (275834273877894645078294528000000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (9194475795929821502609817600000000000:ℤ)
    else
      (287327368622806921956556800000000000000:ℤ))
    else
      (if j.val < 51 then
      (8619821058684207658696704000000000000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (588446450939508576167028326400000:ℤ)
    else
      (-911084578632229854376495953425203200000:ℤ))
    else
      (if j.val < 55 then
      (-68331343397417239078237196506890240000000:ℤ)
    else
      (-2847139308225718294926549854453760000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-99649875787900140322429244905881600000000000:ℤ)
    else
      (-3203031721753933081792368586260480000000000000:ℤ))
    else
      (if j.val < 59 then
      (-97870413720259066388100151246848000000000000000:ℤ)
    else
      (-3644338314528919417505983813700812800000:ℤ)))))))
def rowRow27 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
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
      (33232930569601:ℤ))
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
      (-2601123840:ℤ)
    else
      (-127455068160:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-6245298339840:ℤ)
    else
      (if j.val < 17 then
      (-306019618652160:ℤ)
    else
      (-14994961313955840:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-734753104383836160:ℤ)
    else
      (-36002902114807971840:ℤ))
    else
      (if j.val < 21 then
      (-1764142203625590620160:ℤ)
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
      (138078474102374400:ℤ)
    else
      (6765845231016345600:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (331526416319800934400:ℤ)
    else
      (16244794399670245785600:ℤ))
    else
      (if j.val < 29 then
      (795994925583842043494400:ℤ)
    else
      (39003751353608260131225600:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (1911183816326804746430054400:ℤ)
    else
      (if j.val < 32 then
      (93648007000013432575072665600:ℤ)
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
      (-359159210778508652445696000:ℤ)
    else
      (-17598801328146923969839104000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (-862341265079199274522116096000:ℤ)
    else
      (-42254721988880764451583688704000:ℤ))
    else
      (if j.val < 40 then
      (-2070481377455157458127600746496000:ℤ)
    else
      (-101453587495302715448252436578304000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-4971225787269833056964369392336896000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (19065665010440077867811717775360000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (934217585511563815522774170992640000:ℤ)
    else
      (if j.val < 47 then
      (45776661690066626960615934378639360000:ℤ)
    else
      (2243056422813264721070180784553328640000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (109909764717849971332438858443113103360000:ℤ)
    else
      (5385578471174648595289504063712542064640000:ℤ))
    else
      (if j.val < 51 then
      (263893345087557781169185699121914561167360000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (-49592155784109535433421427736840660582400000:ℤ))
    else
      (if j.val < 55 then
      (-2430015633421367236237649959105192368537600000:ℤ)
    else
      (-119070766037646994575644847996154426058342400000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-5834467535844702734206597551811566876858777600000:ℤ)
    else
      (-285888909256390433976123280038766776966080102400000:ℤ))
    else
      (if j.val < 59 then
      (-14008556553563131264830040721899572071337925017600000:ℤ)
    else
      (0:ℤ)))))))
def rowRow28 (j : Fin 60) : ℤ :=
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
      (7:ℤ)
    else
      (343:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (16807:ℤ)
    else
      (if j.val < 17 then
      (823543:ℤ)
    else
      (40353607:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (1977326743:ℤ)
    else
      (96889010407:ℤ))
    else
      (if j.val < 21 then
      (4747561509943:ℤ)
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
      (-743178240:ℤ)
    else
      (-36415733760:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-1784370954240:ℤ)
    else
      (-87434176757760:ℤ))
    else
      (if j.val < 29 then
      (-4284274661130240:ℤ)
    else
      (-209929458395381760:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (-10286543461373706240:ℤ)
    else
      (if j.val < 32 then
      (-504040629607311605760:ℤ)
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
      (2899647956149862400:ℤ)
    else
      (142082749851343257600:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (6962054742715819622400:ℤ)
    else
      (341140682393075161497600:ℤ))
    else
      (if j.val < 40 then
      (16715893437260682913382400:ℤ)
    else
      (819078778425773462755737600:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (40134860142862899675031142400:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (-205233834730576372826112000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-10056457901798242268479488000:ℤ)
    else
      (if j.val < 47 then
      (-492766437188113871155494912000:ℤ)
    else
      (-24145555422217579686619250688000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (-1183132215688661404644343283712000:ℤ)
    else
      (-57973478568744408827572820901888000:ℤ))
    else
      (if j.val < 51 then
      (-2840700449868476032551068224192512000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (667298275365402725373410122137600000:ℤ))
    else
      (if j.val < 55 then
      (32697615492904733543297095984742400000:ℤ)
    else
      (1602183159152331943621557703252377600000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (78506974798464265237456327459366502400000:ℤ)
    else
      (3846841765124748996635360045508958617600000:ℤ))
    else
      (if j.val < 59 then
      (188495246491112700835132642229938972262400000:ℤ)
    else
      (0:ℤ)))))))
def rowRow29 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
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
      (33232930569601:ℤ))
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
      (-5202247680:ℤ)
    else
      (-254910136320:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-12490596679680:ℤ)
    else
      (if j.val < 17 then
      (-612039237304320:ℤ)
    else
      (-29989922627911680:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-1469506208767672320:ℤ)
    else
      (-72005804229615943680:ℤ))
    else
      (if j.val < 21 then
      (-3528284407251181240320:ℤ)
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
      (552313896409497600:ℤ)
    else
      (27063380924065382400:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (1326105665279203737600:ℤ)
    else
      (64979177598680983142400:ℤ))
    else
      (if j.val < 29 then
      (3183979702335368173977600:ℤ)
    else
      (156015005414433040524902400:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (7644735265307218985720217600:ℤ)
    else
      (if j.val < 32 then
      (374592028000053730300290662400:ℤ)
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
      (-2873273686228069219565568000:ℤ)
    else
      (-140790410625175391758712832000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (-6898730120633594196176928768000:ℤ)
    else
      (-338037775911046115612669509632000:ℤ))
    else
      (if j.val < 40 then
      (-16563851019641259665020805971968000:ℤ)
    else
      (-811628699962421723586019492626432000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-39769806298158664455714955138695168000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (305050640167041245884987484405760000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (14947481368185021048364386735882240000:ℤ)
    else
      (if j.val < 47 then
      (732426587041066031369854950058229760000:ℤ)
    else
      (35888902765012235537122892552853258240000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (1758556235485599541319021735089809653760000:ℤ)
    else
      (86169255538794377524632065019400673034240000:ℤ))
    else
      (if j.val < 51 then
      (4222293521400924498706971185950632978677760000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (-1586948985091505133869485687578901138636800000:ℤ))
    else
      (if j.val < 55 then
      (-77760500269483751559604798691366155793203200000:ℤ)
    else
      (-3810264513204703826420635135876941633866956800000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-186702961147030487494611121657970140059480883200000:ℤ)
    else
      (-9148445096204493887235944961240536862914563276800000:ℤ))
    else
      (if j.val < 59 then
      (-448273809714020200474561303100786306282813600563200000:ℤ)
    else
      (0:ℤ)))))))
def rowRow30 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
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
      (33232930569601:ℤ))
    else
      (if j.val < 10 then
      (4:ℤ)
    else
      (196:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (9604:ℤ)
    else
      (470596:ℤ))
    else
      (if j.val < 14 then
      (1300561920:ℤ)
    else
      (63727534080:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (3122649169920:ℤ)
    else
      (if j.val < 17 then
      (153009809326080:ℤ)
    else
      (7497480656977920:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (367376552191918080:ℤ)
    else
      (18001451057403985920:ℤ))
    else
      (if j.val < 21 then
      (882071101812795310080:ℤ)
    else
      (5202247680:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (254910136320:ℤ)
    else
      (12490596679680:ℤ))
    else
      (if j.val < 25 then
      (34519618525593600:ℤ)
    else
      (1691461307754086400:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (82881604079950233600:ℤ)
    else
      (4061198599917561446400:ℤ))
    else
      (if j.val < 29 then
      (198998731395960510873600:ℤ)
    else
      (9750937838402065032806400:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (477795954081701186607513600:ℤ)
    else
      (if j.val < 32 then
      (23412001750003358143768166400:ℤ)
    else
      (138078474102374400:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (6765845231016345600:ℤ)
    else
      (331526416319800934400:ℤ))
    else
      (if j.val < 36 then
      (44894901347313581555712000:ℤ)
    else
      (2199850166018365496229888000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (107792658134899909315264512000:ℤ)
    else
      (5281840248610095556447961088000:ℤ))
    else
      (if j.val < 40 then
      (258810172181894682265950093312000:ℤ)
    else
      (12681698436912839431031554572288000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (621403223408729132120546174042112000:ℤ)
    else
      (179579605389254326222848000:ℤ))
    else
      (if j.val < 44 then
      (8799400664073461984919552000:ℤ)
    else
      (1191604063152504866738232360960000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (58388599094472738470173385687040000:ℤ)
    else
      (if j.val < 47 then
      (2861041355629164185038495898664960000:ℤ)
    else
      (140191026425829045066886299034583040000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (6869360294865623208277428652694568960000:ℤ)
    else
      (336598654448415537205594003982033879040000:ℤ))
    else
      (if j.val < 51 then
      (16493334067972361323074106195119660072960000:ℤ)
    else
      (4766416252610019466952929443840000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (233554396377890953880693542748160000:ℤ)
    else
      (1549754868253422982294419616776270643200000:ℤ))
    else
      (if j.val < 55 then
      (75937988544417726132426561222037261516800000:ℤ)
    else
      (3720961438676468580488901499879825814323200000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (182327110495146960443956173494111464901836800000:ℤ)
    else
      (8934028414262201061753852501211461780190003200000:ℤ))
    else
      (if j.val < 59 then
      (437767392298847852025938772559361627229310156800000:ℤ)
    else
      (6199019473013691929177678467105082572800000:ℤ)))))))
def rowRow31 (j : Fin 60) : ℤ :=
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
      (7:ℤ)
    else
      (343:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (16807:ℤ)
    else
      (if j.val < 17 then
      (823543:ℤ)
    else
      (40353607:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (1977326743:ℤ)
    else
      (96889010407:ℤ))
    else
      (if j.val < 21 then
      (4747561509943:ℤ)
    else
      (28:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (1372:ℤ)
    else
      (67228:ℤ))
    else
      (if j.val < 25 then
      (371589120:ℤ)
    else
      (18207866880:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (892185477120:ℤ)
    else
      (43717088378880:ℤ))
    else
      (if j.val < 29 then
      (2142137330565120:ℤ)
    else
      (104964729197690880:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (5143271730686853120:ℤ)
    else
      (if j.val < 32 then
      (252020314803655802880:ℤ)
    else
      (1486356480:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (72831467520:ℤ)
    else
      (3568741908480:ℤ))
    else
      (if j.val < 36 then
      (724911989037465600:ℤ)
    else
      (35520687462835814400:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (1740513685678954905600:ℤ)
    else
      (85285170598268790374400:ℤ))
    else
      (if j.val < 40 then
      (4178973359315170728345600:ℤ)
    else
      (204769694606443365688934400:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (10033715035715724918757785600:ℤ)
    else
      (2899647956149862400:ℤ))
    else
      (if j.val < 44 then
      (142082749851343257600:ℤ)
    else
      (25654229341322046603264000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (1257057237724780283559936000:ℤ)
    else
      (if j.val < 47 then
      (61595804648514233894436864000:ℤ)
    else
      (3018194427777197460827406336000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (147891526961082675580542910464000:ℤ)
    else
      (7246684821093051103446602612736000:ℤ))
    else
      (if j.val < 51 then
      (355087556233559504068883528024064000:ℤ)
    else
      (102616917365288186413056000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (5028228950899121134239744000:ℤ)
    else
      (41706142210337670335838132633600000:ℤ))
    else
      (if j.val < 55 then
      (2043600968306545846456068499046400000:ℤ)
    else
      (100136447447020746476347356453273600000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (4906685924904016577341020466210406400000:ℤ)
    else
      (240427610320296812289710002844309913600000:ℤ))
    else
      (if j.val < 59 then
      (11780952905694543802195790139371185766400000:ℤ)
    else
      (166824568841350681343352530534400000:ℤ)))))))
def rowRow32 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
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
      (33232930569601:ℤ))
    else
      (if j.val < 10 then
      (4:ℤ)
    else
      (196:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (9604:ℤ)
    else
      (470596:ℤ))
    else
      (if j.val < 14 then
      (2601123840:ℤ)
    else
      (127455068160:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (6245298339840:ℤ)
    else
      (if j.val < 17 then
      (306019618652160:ℤ)
    else
      (14994961313955840:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (734753104383836160:ℤ)
    else
      (36002902114807971840:ℤ))
    else
      (if j.val < 21 then
      (1764142203625590620160:ℤ)
    else
      (10404495360:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (509820272640:ℤ)
    else
      (24981193359360:ℤ))
    else
      (if j.val < 25 then
      (138078474102374400:ℤ)
    else
      (6765845231016345600:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (331526416319800934400:ℤ)
    else
      (16244794399670245785600:ℤ))
    else
      (if j.val < 29 then
      (795994925583842043494400:ℤ)
    else
      (39003751353608260131225600:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (1911183816326804746430054400:ℤ)
    else
      (if j.val < 32 then
      (93648007000013432575072665600:ℤ)
    else
      (552313896409497600:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (27063380924065382400:ℤ)
    else
      (1326105665279203737600:ℤ))
    else
      (if j.val < 36 then
      (359159210778508652445696000:ℤ)
    else
      (17598801328146923969839104000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (862341265079199274522116096000:ℤ)
    else
      (42254721988880764451583688704000:ℤ))
    else
      (if j.val < 40 then
      (2070481377455157458127600746496000:ℤ)
    else
      (101453587495302715448252436578304000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (4971225787269833056964369392336896000:ℤ)
    else
      (1436636843114034609782784000:ℤ))
    else
      (if j.val < 44 then
      (70395205312587695879356416000:ℤ)
    else
      (19065665010440077867811717775360000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (934217585511563815522774170992640000:ℤ)
    else
      (if j.val < 47 then
      (45776661690066626960615934378639360000:ℤ)
    else
      (2243056422813264721070180784553328640000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (109909764717849971332438858443113103360000:ℤ)
    else
      (5385578471174648595289504063712542064640000:ℤ))
    else
      (if j.val < 51 then
      (263893345087557781169185699121914561167360000:ℤ)
    else
      (76262660041760311471246871101440000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (3736870342046255262091096683970560000:ℤ)
    else
      (49592155784109535433421427736840660582400000:ℤ))
    else
      (if j.val < 55 then
      (2430015633421367236237649959105192368537600000:ℤ)
    else
      (119070766037646994575644847996154426058342400000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (5834467535844702734206597551811566876858777600000:ℤ)
    else
      (285888909256390433976123280038766776966080102400000:ℤ))
    else
      (if j.val < 59 then
      (14008556553563131264830040721899572071337925017600000:ℤ)
    else
      (198368623136438141733685710947362642329600000:ℤ)))))))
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
      (4:ℤ)
    else
      (196:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (9604:ℤ)
    else
      (470596:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))))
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
      (5202247680:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (254910136320:ℤ)
    else
      (12490596679680:ℤ))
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
      (138078474102374400:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (6765845231016345600:ℤ)
    else
      (331526416319800934400:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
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
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (0:ℤ)
    else
      (179579605389254326222848000:ℤ))
    else
      (if j.val < 44 then
      (8799400664073461984919552000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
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
      (4766416252610019466952929443840000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (233554396377890953880693542748160000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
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
      (6199019473013691929177678467105082572800000:ℤ)))))))
def rowRow34 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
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
      (75960984159088:ℤ))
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
      (-371589120:ℤ)
    else
      (-54623600640:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-4460927385600:ℤ)
    else
      (if j.val < 17 then
      (-306019618652160:ℤ)
    else
      (-19279235975086080:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-1154612021174599680:ℤ)
    else
      (-66862532498929090560:ℤ))
    else
      (if j.val < 21 then
      (-3780304722054837043200:ℤ)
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
      (0:ℤ)
    else
      (1933098637433241600:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (189443666468457676800:ℤ)
    else
      (13924109485431639244800:ℤ))
    else
      (if j.val < 29 then
      (909708486381533763993600:ℤ)
    else
      (55719644790868943044608000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (3276315113703093851022950400:ℤ)
    else
      (if j.val < 32 then
      (187296014000026865150145331200:ℤ)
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
      (-51308458682644093206528000:ℤ)
    else
      (-7542343426348681701359616000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (-615958046485142338944368640000:ℤ)
    else
      (-42254721988880764451583688704000:ℤ))
    else
      (if j.val < 40 then
      (-2662047485299488160449772388352000:ℤ)
    else
      (-159427066064047124275825257480192000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-9232276462072547105790971728625664000:ℤ)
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
      (266919310146161090149364048855040000:ℤ)
    else
      (if j.val < 47 then
      (26158092394323786834637676787793920000:ℤ)
    else
      (1922619790982798332345869243902853120000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (125611159677542824379930123934986403840000:ℤ)
    else
      (7693683530249497993270720091017917235200000:ℤ))
    else
      (if j.val < 51 then
      (452388591578670482004318341351853533429760000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (-7084593683444219347631632533834380083200000:ℤ))
    else
      (if j.val < 55 then
      (-1041435271466300244101849982473653872230400000:ℤ)
    else
      (-85050547169747853268317748568681732898816000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-5834467535844702734206597551811566876858777600000:ℤ)
    else
      (-367571454758216272255015645764128713242102988800000:ℤ))
    else
      (if j.val < 59 then
      (-22013446012742063416161492562985041826388167884800000:ℤ)
    else
      (0:ℤ)))))))
def rowRow35 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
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
      (75960984159088:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (56:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (5488:ℤ)
    else
      (403368:ℤ))
    else
      (if j.val < 14 then
      (185794560:ℤ)
    else
      (27311800320:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (2230463692800:ℤ)
    else
      (if j.val < 17 then
      (153009809326080:ℤ)
    else
      (9639617987543040:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (577306010587299840:ℤ)
    else
      (33431266249464545280:ℤ))
    else
      (if j.val < 21 then
      (1890152361027418521600:ℤ)
    else
      (743178240:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (109247201280:ℤ)
    else
      (8921854771200:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (483274659358310400:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (47360916617114419200:ℤ)
    else
      (3481027371357909811200:ℤ))
    else
      (if j.val < 29 then
      (227427121595383440998400:ℤ)
    else
      (13929911197717235761152000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (819078778425773462755737600:ℤ)
    else
      (if j.val < 32 then
      (46824003500006716287536332800:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (1933098637433241600:ℤ)
    else
      (189443666468457676800:ℤ))
    else
      (if j.val < 36 then
      (6413557335330511650816000:ℤ)
    else
      (942792928293585212669952000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (76994755810642792368046080000:ℤ)
    else
      (5281840248610095556447961088000:ℤ))
    else
      (if j.val < 40 then
      (332755935662436020056221548544000:ℤ)
    else
      (19928383258005890534478157185024000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (1154034557759068388223871466078208000:ℤ)
    else
      (25654229341322046603264000:ℤ))
    else
      (if j.val < 44 then
      (3771171713174340850679808000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (16682456884135068134335253053440000:ℤ)
    else
      (if j.val < 47 then
      (1634880774645236677164854799237120000:ℤ)
    else
      (120163736936424895771616827743928320000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (7850697479846426523745632745936650240000:ℤ)
    else
      (480855220640593624579420005688619827200000:ℤ))
    else
      (if j.val < 51 then
      (28274286973666905125269896334490845839360000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (66729827536540272537341012213760000:ℤ)
    else
      (221393552607631854613488516682324377600000:ℤ))
    else
      (if j.val < 55 then
      (32544852233321882628182811952301683507200000:ℤ)
    else
      (2657829599054620414634929642771304153088000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (182327110495146960443956173494111464901836800000:ℤ)
    else
      (11486607961194258507969238930129022288815718400000:ℤ))
    else
      (if j.val < 59 then
      (687920187898189481755046642593282557074630246400000:ℤ)
    else
      (885574210430527418453954066729297510400000:ℤ)))))))
def rowRow36 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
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
      (1853020188851841:ℤ))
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
      (16721510400:ℤ)
    else
      (1354442342400:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (109709829734400:ℤ)
    else
      (if j.val < 17 then
      (8886496208486400:ℤ)
    else
      (719806192887398400:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (58304301623879270400:ℤ)
    else
      (4722648431534220902400:ℤ))
    else
      (if j.val < 21 then
      (382534522954271893094400:ℤ)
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
      (3451961852559360000:ℤ)
    else
      (279608910057308160000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (22648321714641960960000:ℤ)
    else
      (1834514058885998837760000:ℤ))
    else
      (if j.val < 29 then
      (148595638769765905858560000:ℤ)
    else
      (12036246740351038374543360000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (974935985968434108338012160000:ℤ)
    else
      (if j.val < 32 then
      (78969814863443162775378984960000:ℤ)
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
      (57722016017974604857344000000:ℤ)
    else
      (4675483297455942993444864000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (378714147093931382469033984000000:ℤ)
    else
      (30675845914608441979991752704000000:ℤ))
    else
      (if j.val < 40 then
      (2484743519083283800379331969024000000:ℤ)
    else
      (201264225045745987830725889490944000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (16302402228705425014288797048766464000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (11916040631525048667382323609600000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (965199291153528942057968212377600000000:ℤ)
    else
      (if j.val < 47 then
      (78181142583435844306695425202585600000000:ℤ)
    else
      (6332672549258303388842329441409433600000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (512946476489922574496228684754164121600000000:ℤ)
    else
      (41548664595683728534194523465087293849600000000:ℤ))
    else
      (if j.val < 51 then
      (3365441832250382011269756400672070801817600000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (199254197346868669152139665014091939840000000000:ℤ))
    else
      (if j.val < 55 then
      (16139589985096362201323312866141447127040000000000:ℤ)
    else
      (1307306788792805338307188342157457217290240000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (105891849892217232402882255714754034600509440000000000:ℤ)
    else
      (8577239841269595824633462712895076802641264640000000000:ℤ))
    else
      (if j.val < 59 then
      (694756427142837261795310479744501221013942435840000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow37 (j : Fin 60) : ℤ :=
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
      (9:ℤ)
    else
      (729:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (59049:ℤ)
    else
      (if j.val < 17 then
      (4782969:ℤ)
    else
      (387420489:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (31381059609:ℤ)
    else
      (2541865828329:ℤ))
    else
      (if j.val < 21 then
      (205891132094649:ℤ)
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
      (3715891200:ℤ)
    else
      (300987187200:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (24379962163200:ℤ)
    else
      (1974776935219200:ℤ))
    else
      (if j.val < 29 then
      (159956931752755200:ℤ)
    else
      (12956511471973171200:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (1049477429229826867200:ℤ)
    else
      (if j.val < 32 then
      (85007671767615976243200:ℤ)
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
      (93202970019102720000:ℤ)
    else
      (7549440571547320320000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (611504686295332945920000:ℤ)
    else
      (49531879589921968619520000:ℤ))
    else
      (if j.val < 40 then
      (4012082246783679458181120000:ℤ)
    else
      (324978661989478036112670720000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (26323271621147720925126328320000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (25654229341322046603264000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (2077992576647085774864384000000:ℤ)
    else
      (if j.val < 47 then
      (168317398708413947764015104000000:ℤ)
    else
      (13633709295381529768885223424000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (1104330452925903911279703097344000000:ℤ)
    else
      (89450766686998216813655950884864000000:ℤ))
    else
      (if j.val < 51 then
      (7245512101646855561906132021673984000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (536221828418627190032204562432000000000:ℤ))
    else
      (if j.val < 55 then
      (43433968101908802392608569556992000000000:ℤ)
    else
      (3518151416254612993801294134116352000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (284970264716623652497904824863424512000000000:ℤ)
    else
      (23082591442046515852330290813937385472000000000:ℤ))
    else
      (if j.val < 59 then
      (1869689906805767784038753555928928223232000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow38 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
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
      (1853020188851841:ℤ))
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
      (33443020800:ℤ)
    else
      (2708884684800:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (219419659468800:ℤ)
    else
      (if j.val < 17 then
      (17772992416972800:ℤ)
    else
      (1439612385774796800:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (116608603247758540800:ℤ)
    else
      (9445296863068441804800:ℤ))
    else
      (if j.val < 21 then
      (765069045908543786188800:ℤ)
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
      (13807847410237440000:ℤ)
    else
      (1118435640229232640000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (90593286858567843840000:ℤ)
    else
      (7338056235543995351040000:ℤ))
    else
      (if j.val < 29 then
      (594382555079063623434240000:ℤ)
    else
      (48144986961404153498173440000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (3899743943873736433352048640000:ℤ)
    else
      (if j.val < 32 then
      (315879259453772651101515939840000:ℤ)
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
      (461776128143796838858752000000:ℤ)
    else
      (37403866379647543947558912000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (3029713176751451059752271872000000:ℤ)
    else
      (245406767316867535839934021632000000:ℤ))
    else
      (if j.val < 40 then
      (19877948152666270403034655752192000000:ℤ)
    else
      (1610113800365967902645807115927552000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (130419217829643400114310376390131712000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (190656650104400778678117177753600000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (15443188658456463072927491398041600000000:ℤ)
    else
      (if j.val < 47 then
      (1250898281334973508907126803241369600000000:ℤ)
    else
      (101322760788132854221477271062550937600000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (8207143623838761191939658956066625945600000000:ℤ)
    else
      (664778633530939656547112375441396701593600000000:ℤ))
    else
      (if j.val < 51 then
      (53847069316006112180316102410753132829081600000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (6376134315099797412868469280450942074880000000000:ℤ))
    else
      (if j.val < 55 then
      (516466879523083590442346011716526308065280000000000:ℤ)
    else
      (41833817241369770825830026949038630953287680000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (3388539196550951436892232182872129107216302080000000000:ℤ)
    else
      (274471674920627066388270806812642457684520468480000000000:ℤ))
    else
      (if j.val < 59 then
      (22232205668570792377449935351824039072446157946880000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow39 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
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
      (1853020188851841:ℤ))
    else
      (if j.val < 10 then
      (4:ℤ)
    else
      (324:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (26244:ℤ)
    else
      (2125764:ℤ))
    else
      (if j.val < 14 then
      (-8360755200:ℤ)
    else
      (-677221171200:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-54854914867200:ℤ)
    else
      (if j.val < 17 then
      (-4443248104243200:ℤ)
    else
      (-359903096443699200:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-29152150811939635200:ℤ)
    else
      (-2361324215767110451200:ℤ))
    else
      (if j.val < 21 then
      (-191267261477135946547200:ℤ)
    else
      (-33443020800:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-2708884684800:ℤ)
    else
      (-219419659468800:ℤ))
    else
      (if j.val < 25 then
      (862990463139840000:ℤ)
    else
      (69902227514327040000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (5662080428660490240000:ℤ)
    else
      (458628514721499709440000:ℤ))
    else
      (if j.val < 29 then
      (37148909692441476464640000:ℤ)
    else
      (3009061685087759593635840000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (243733996492108527084503040000:ℤ)
    else
      (if j.val < 32 then
      (19742453715860790693844746240000:ℤ)
    else
      (3451961852559360000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (279608910057308160000:ℤ)
    else
      (22648321714641960960000:ℤ))
    else
      (if j.val < 36 then
      (-7215252002246825607168000000:ℤ)
    else
      (-584435412181992874180608000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (-47339268386741422808629248000000:ℤ)
    else
      (-3834480739326055247498969088000000:ℤ))
    else
      (if j.val < 40 then
      (-310592939885410475047416496128000000:ℤ)
    else
      (-25158028130718248478840736186368000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-2037800278588178126786099631095808000000:ℤ)
    else
      (-28861008008987302428672000000:ℤ))
    else
      (if j.val < 44 then
      (-2337741648727971496722432000000:ℤ)
    else
      (744752539470315541711395225600000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (60324955697095558878623013273600000000:ℤ)
    else
      (if j.val < 47 then
      (4886321411464740269168464075161600000000:ℤ)
    else
      (395792034328643961802645590088089600000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (32059154780620160906014292797135257600000000:ℤ)
    else
      (2596791537230233033387157716567955865600000000:ℤ))
    else
      (if j.val < 51 then
      (210340114515648875704359775042004425113600000000:ℤ)
    else
      (2979010157881262166845580902400000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (241299822788382235514492053094400000000:ℤ)
    else
      (-6226693667089645911004364531690373120000000000:ℤ))
    else
      (if j.val < 55 then
      (-504362187034261318791353527066920222720000000000:ℤ)
    else
      (-40853337149775166822099635692420538040320000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-3309120309131788512590070491086063581265920000000000:ℤ)
    else
      (-268038745039674869519795709777971150082539520000000000:ℤ))
    else
      (if j.val < 59 then
      (-21711138348213664431103452492015663156685701120000000000:ℤ)
    else
      (-24906774668358583644017458126761492480000000000:ℤ)))))))
def rowRow40 (j : Fin 60) : ℤ :=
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
      (9:ℤ)
    else
      (729:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (59049:ℤ)
    else
      (if j.val < 17 then
      (4782969:ℤ)
    else
      (387420489:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (31381059609:ℤ)
    else
      (2541865828329:ℤ))
    else
      (if j.val < 21 then
      (205891132094649:ℤ)
    else
      (36:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (2916:ℤ)
    else
      (236196:ℤ))
    else
      (if j.val < 25 then
      (-1857945600:ℤ)
    else
      (-150493593600:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-12189981081600:ℤ)
    else
      (-987388467609600:ℤ))
    else
      (if j.val < 29 then
      (-79978465876377600:ℤ)
    else
      (-6478255735986585600:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (-524738714614913433600:ℤ)
    else
      (if j.val < 32 then
      (-42503835883807988121600:ℤ)
    else
      (-7431782400:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (-601974374400:ℤ)
    else
      (-48759924326400:ℤ))
    else
      (if j.val < 36 then
      (23300742504775680000:ℤ)
    else
      (1887360142886830080000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (152876171573833236480000:ℤ)
    else
      (12382969897480492154880000:ℤ))
    else
      (if j.val < 40 then
      (1003020561695919864545280000:ℤ)
    else
      (81244665497369509028167680000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (6580817905286930231281582080000:ℤ)
    else
      (93202970019102720000:ℤ))
    else
      (if j.val < 44 then
      (7549440571547320320000:ℤ)
    else
      (-3206778667665255825408000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-259749072080885721858048000000:ℤ)
    else
      (if j.val < 47 then
      (-21039674838551743470501888000000:ℤ)
    else
      (-1704213661922691221110652928000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (-138041306615737988909962887168000000:ℤ)
    else
      (-11181345835874777101706993860608000000:ℤ))
    else
      (if j.val < 51 then
      (-905689012705856945238266502709248000000:ℤ)
    else
      (-12827114670661023301632000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (-1038996288323542887432192000000:ℤ)
    else
      (33513864276164199377012785152000000000:ℤ))
    else
      (if j.val < 55 then
      (2714623006369300149538035597312000000000:ℤ)
    else
      (219884463515913312112580883382272000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (17810641544788978281119051553964032000000000:ℤ)
    else
      (1442661965127907240770643175871086592000000000:ℤ))
    else
      (if j.val < 59 then
      (116855619175360486502422097245558013952000000000:ℤ)
    else
      (134055457104656797508051140608000000000:ℤ)))))))
def rowRow41 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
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
      (1853020188851841:ℤ))
    else
      (if j.val < 10 then
      (4:ℤ)
    else
      (324:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (26244:ℤ)
    else
      (2125764:ℤ))
    else
      (if j.val < 14 then
      (-16721510400:ℤ)
    else
      (-1354442342400:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-109709829734400:ℤ)
    else
      (if j.val < 17 then
      (-8886496208486400:ℤ)
    else
      (-719806192887398400:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-58304301623879270400:ℤ)
    else
      (-4722648431534220902400:ℤ))
    else
      (if j.val < 21 then
      (-382534522954271893094400:ℤ)
    else
      (-66886041600:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-5417769369600:ℤ)
    else
      (-438839318937600:ℤ))
    else
      (if j.val < 25 then
      (3451961852559360000:ℤ)
    else
      (279608910057308160000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (22648321714641960960000:ℤ)
    else
      (1834514058885998837760000:ℤ))
    else
      (if j.val < 29 then
      (148595638769765905858560000:ℤ)
    else
      (12036246740351038374543360000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (974935985968434108338012160000:ℤ)
    else
      (if j.val < 32 then
      (78969814863443162775378984960000:ℤ)
    else
      (13807847410237440000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (1118435640229232640000:ℤ)
    else
      (90593286858567843840000:ℤ))
    else
      (if j.val < 36 then
      (-57722016017974604857344000000:ℤ)
    else
      (-4675483297455942993444864000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (-378714147093931382469033984000000:ℤ)
    else
      (-30675845914608441979991752704000000:ℤ))
    else
      (if j.val < 40 then
      (-2484743519083283800379331969024000000:ℤ)
    else
      (-201264225045745987830725889490944000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-16302402228705425014288797048766464000000:ℤ)
    else
      (-230888064071898419429376000000:ℤ))
    else
      (if j.val < 44 then
      (-18701933189823771973779456000000:ℤ)
    else
      (11916040631525048667382323609600000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (965199291153528942057968212377600000000:ℤ)
    else
      (if j.val < 47 then
      (78181142583435844306695425202585600000000:ℤ)
    else
      (6332672549258303388842329441409433600000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (512946476489922574496228684754164121600000000:ℤ)
    else
      (41548664595683728534194523465087293849600000000:ℤ))
    else
      (if j.val < 51 then
      (3365441832250382011269756400672070801817600000000:ℤ)
    else
      (47664162526100194669529294438400000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (3860797164614115768231872849510400000000:ℤ)
    else
      (-199254197346868669152139665014091939840000000000:ℤ))
    else
      (if j.val < 55 then
      (-16139589985096362201323312866141447127040000000000:ℤ)
    else
      (-1307306788792805338307188342157457217290240000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-105891849892217232402882255714754034600509440000000000:ℤ)
    else
      (-8577239841269595824633462712895076802641264640000000000:ℤ))
    else
      (if j.val < 59 then
      (-694756427142837261795310479744501221013942435840000000000:ℤ)
    else
      (-797016789387474676608558660056367759360000000000:ℤ)))))))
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
      (4:ℤ)
    else
      (324:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (26244:ℤ)
    else
      (2125764:ℤ))
    else
      (if j.val < 14 then
      (0:ℤ)
    else
      (0:ℤ)))))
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
      (-33443020800:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-2708884684800:ℤ)
    else
      (-219419659468800:ℤ))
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
      (3451961852559360000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (279608910057308160000:ℤ)
    else
      (22648321714641960960000:ℤ))
    else
      (if j.val < 36 then
      (0:ℤ)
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
      (0:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (0:ℤ)
    else
      (-28861008008987302428672000000:ℤ))
    else
      (if j.val < 44 then
      (-2337741648727971496722432000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (0:ℤ)
    else
      (if j.val < 47 then
      (0:ℤ)
    else
      (0:ℤ)))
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
      (2979010157881262166845580902400000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (241299822788382235514492053094400000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 55 then
      (0:ℤ)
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
      (-24906774668358583644017458126761492480000000000:ℤ)))))))
def rowRow43 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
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
      (3294258113514384:ℤ))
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
      (1857945600:ℤ)
    else
      (451480780800:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (60949905408000:ℤ)
    else
      (if j.val < 17 then
      (6911719273267200:ℤ)
    else
      (719806192887398400:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (71260813095852441600:ℤ)
    else
      (6821603289993874636800:ℤ))
    else
      (if j.val < 21 then
      (637557538257119821824000:ℤ)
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
      (0:ℤ)
    else
      (62135313346068480000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (10065920762063093760000:ℤ)
    else
      (1223009372590665891840000:ℤ))
    else
      (if j.val < 29 then
      (132085012239791916318720000:ℤ)
    else
      (13373607489278931527270400000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (1299914647957912144450682880000:ℤ)
    else
      (if j.val < 32 then
      (122841934232022697650589532160000:ℤ)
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
      (6413557335330511650816000000:ℤ)
    else
      (1558494432485314331148288000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (210396748385517434705018880000000:ℤ)
    else
      (23858991266917677095549140992000000:ℤ))
    else
      (if j.val < 40 then
      (2484743519083283800379331969024000000:ℤ)
    else
      (245989608389245096237553864933376000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (23547914330352280576194929070440448000000:ℤ)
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
      (214488731367450876012881824972800000000:ℤ)
    else
      (if j.val < 47 then
      (34747174481527041914086855645593600000000:ℤ)
    else
      (4221781699505535592561552960939622400000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (455952423546597843996647719781479219200000000:ℤ)
    else
      (46165182884093031704660581627874770944000000000:ℤ))
    else
      (if j.val < 51 then
      (4487255776333842681693008534229427735756800000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (22139355260763185461348851668232437760000000000:ℤ))
    else
      (if j.val < 55 then
      (5379863328365454067107770955380482375680000000000:ℤ)
    else
      (726281549329336299059549078976365120716800000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (82360327693946736313352865555919804689285120000000000:ℤ)
    else
      (8577239841269595824633462712895076802641264640000000000:ℤ))
    else
      (if j.val < 59 then
      (849146744285689986638712808576612603461485199360000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow44 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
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
      (3294258113514384:ℤ))
    else
      (if j.val < 10 then
      (0:ℤ)
    else
      (72:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (11664:ℤ)
    else
      (1417176:ℤ))
    else
      (if j.val < 14 then
      (-928972800:ℤ)
    else
      (-225740390400:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-30474952704000:ℤ)
    else
      (if j.val < 17 then
      (-3455859636633600:ℤ)
    else
      (-359903096443699200:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-35630406547926220800:ℤ)
    else
      (-3410801644996937318400:ℤ))
    else
      (if j.val < 21 then
      (-318778769128559910912000:ℤ)
    else
      (-3715891200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (-902961561600:ℤ)
    else
      (-121899810816000:ℤ))
    else
      (if j.val < 25 then
      (0:ℤ)
    else
      (15533828336517120000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (2516480190515773440000:ℤ)
    else
      (305752343147666472960000:ℤ))
    else
      (if j.val < 29 then
      (33021253059947979079680000:ℤ)
    else
      (3343401872319732881817600000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (324978661989478036112670720000:ℤ)
    else
      (if j.val < 32 then
      (30710483558005674412647383040000:ℤ)
    else
      (0:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (62135313346068480000:ℤ)
    else
      (10065920762063093760000:ℤ))
    else
      (if j.val < 36 then
      (-801694666916313956352000000:ℤ)
    else
      (-194811804060664291393536000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (-26299593548189679338127360000000:ℤ)
    else
      (-2982373908364709636943642624000000:ℤ))
    else
      (if j.val < 40 then
      (-310592939885410475047416496128000000:ℤ)
    else
      (-30748701048655637029694233116672000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-2943489291294035072024366133805056000000:ℤ)
    else
      (-3206778667665255825408000000:ℤ))
    else
      (if j.val < 44 then
      (-779247216242657165574144000000:ℤ)
    else
      (0:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (13405545710465679750805114060800000000:ℤ)
    else
      (if j.val < 47 then
      (2171698405095440119630428477849600000000:ℤ)
    else
      (263861356219095974535097060058726400000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (28497026471662365249790482486342451200000000:ℤ)
    else
      (2885323930255814481541286351742173184000000000:ℤ))
    else
      (if j.val < 51 then
      (280453486020865167605813033389339233484800000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (53622182841862719003220456243200000000:ℤ)
    else
      (-691854851898849545667151614632263680000000000:ℤ))
    else
      (if j.val < 55 then
      (-168120729011420439597117842355640074240000000000:ℤ)
    else
      (-22696298416541759345610908718011410022400000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-2573760240435835509792277048622493896540160000000000:ℤ)
    else
      (-268038745039674869519795709777971150082539520000000000:ℤ))
    else
      (if j.val < 59 then
      (-26535835758927812082459775268019143858171412480000000000:ℤ)
    else
      (-2767419407595398182668606458529054720000000000:ℤ)))))))
def rowRow45 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (121:ℤ)
    else
      (14641:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (1771561:ℤ)
    else
      (214358881:ℤ))
    else
      (if j.val < 6 then
      (25937424601:ℤ)
    else
      (3138428376721:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (379749833583241:ℤ)
    else
      (45949729863572161:ℤ))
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
      (-224811417600:ℤ)
    else
      (-27202181529600:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-3291463965081600:ℤ)
    else
      (if j.val < 17 then
      (-398267139774873600:ℤ)
    else
      (-48190323912759705600:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-5831029193443924377600:ℤ)
    else
      (-705554532406714849689600:ℤ))
    else
      (if j.val < 21 then
      (-85372098421212496812441600:ℤ)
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
      (417687384159682560000:ℤ)
    else
      (50540173483321589760000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (6115360991481912360960000:ℤ)
    else
      (739958679969311395676160000:ℤ))
    else
      (if j.val < 29 then
      (89535000276286678876815360000:ℤ)
    else
      (10833735033430688144094658560000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (1310881939045113265435453685760000:ℤ)
    else
      (if j.val < 32 then
      (158616714624458705117689895976960000:ℤ)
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
      (-93900892946574021079597056000000:ℤ)
    else
      (-11362008046535456550631243776000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (-1374802973630790242626380496896000000:ℤ)
    else
      (-166351159809325619357792040124416000000:ℤ))
    else
      (if j.val < 40 then
      (-20128490336928399942292836855054336000000:ℤ)
    else
      (-2435547330768336393017433259461574656000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-294701227022968703555109424394850533376000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (174462750886158237539144599968153600000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (21109992857225146742236496596146585600000000:ℤ)
    else
      (if j.val < 47 then
      (2554309135724242755810616088133736857600000000:ℤ)
    else
      (309071405422633373453084546664182159769600000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (37397640056138638187823230146366041332121600000000:ℤ)
    else
      (4525114446792775220726610847710291001186713600000000:ℤ))
    else
      (if j.val < 51 then
      (547538848061925801707919912572945211143592345600000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (-39221218345112889599092633010225525670543360000000000:ℤ))
    else
      (if j.val < 55 then
      (-4745767419758659641490208594237288606135746560000000000:ℤ)
    else
      (-574237857790797816620315239902711921342425333760000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-69482780792686535811058144028228142482433465384960000000000:ℤ)
    else
      (-8407416475915070833138035427415605240374449311580160000000000:ℤ))
    else
      (if j.val < 59 then
      (-1017297393585723570809702286717288234085308366701199360000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow46 (j : Fin 60) : ℤ :=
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
      (11:ℤ)
    else
      (1331:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (161051:ℤ)
    else
      (if j.val < 17 then
      (19487171:ℤ)
    else
      (2357947691:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (285311670611:ℤ)
    else
      (34522712143931:ℤ))
    else
      (if j.val < 21 then
      (4177248169415651:ℤ)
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
      (-40874803200:ℤ)
    else
      (-4945851187200:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (-598447993651200:ℤ)
    else
      (-72412207231795200:ℤ))
    else
      (if j.val < 29 then
      (-8761877075047219200:ℤ)
    else
      (-1060187126080713523200:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (-128282642255766336307200:ℤ)
    else
      (if j.val < 32 then
      (-15522199712947726693171200:ℤ)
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
      (13783683677269524480000:ℤ)
    else
      (1667825724949612462080000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (201806912718903107911680000:ℤ)
    else
      (24418636438987276057313280000:ℤ))
    else
      (if j.val < 40 then
      (2954655009117460402934906880000:ℤ)
    else
      (357513256103212708755123732480000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (43259103988488737759369971630080000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (-34145779253299644028944384000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (-4131639289649256927502270464000000:ℤ)
    else
      (if j.val < 47 then
      (-499928354047560088227774726144000000:ℤ)
    else
      (-60491330839754770675560741863424000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (-7319451031610327251742849765474304000000:ℤ)
    else
      (-885653574824849597460884821622390784000000:ℤ))
    else
      (if j.val < 51 then
      (-107164082553806801292767063416309284864000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (9595451298738703064652952998248448000000000:ℤ))
    else
      (if j.val < 55 then
      (1161049607147383070823007312788062208000000000:ℤ)
    else
      (140487002464833351569583884847355527168000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (16998927298244835539919650066530018787328000000000:ℤ)
    else
      (2056870203087625100330277658050132273266688000000000:ℤ))
    else
      (if j.val < 59 then
      (248881294573602637139963596624066005065269248000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow47 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (121:ℤ)
    else
      (14641:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (1771561:ℤ)
    else
      (214358881:ℤ))
    else
      (if j.val < 6 then
      (25937424601:ℤ)
    else
      (3138428376721:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (379749833583241:ℤ)
    else
      (45949729863572161:ℤ))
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
      (-449622835200:ℤ)
    else
      (-54404363059200:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (-6582927930163200:ℤ)
    else
      (if j.val < 17 then
      (-796534279549747200:ℤ)
    else
      (-96380647825519411200:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (-11662058386887848755200:ℤ)
    else
      (-1411109064813429699379200:ℤ))
    else
      (if j.val < 21 then
      (-170744196842424993624883200:ℤ)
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
      (1670749536638730240000:ℤ)
    else
      (202160693933286359040000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (24461443965927649443840000:ℤ)
    else
      (2959834719877245582704640000:ℤ))
    else
      (if j.val < 29 then
      (358140001105146715507261440000:ℤ)
    else
      (43334940133722752576378634240000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (5243527756180453061741814743040000:ℤ)
    else
      (if j.val < 32 then
      (634466858497834820470759583907840000:ℤ)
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
      (-751207143572592168636776448000000:ℤ)
    else
      (-90896064372283652405049950208000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (-10998423789046321941011043975168000000:ℤ)
    else
      (-1330809278474604954862336320995328000000:ℤ))
    else
      (if j.val < 40 then
      (-161027922695427199538342694840434688000000:ℤ)
    else
      (-19484378646146691144139466075692597248000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (-2357609816183749628440875395158804267008000000:ℤ)
    else
      (0:ℤ))
    else
      (if j.val < 44 then
      (0:ℤ)
    else
      (2791404014178531800626313599490457600000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (337759885715602347875783945538345369600000000:ℤ)
    else
      (if j.val < 47 then
      (40868946171587884092969857410139789721600000000:ℤ)
    else
      (4945142486762133975249352746626914556313600000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (598362240898218211005171682341856661313945600000000:ℤ)
    else
      (72401831148684403531625773563364656018987417600000000:ℤ))
    else
      (if j.val < 51 then
      (8760621568990812827326718601167123378297477529600000000:ℤ)
    else
      (0:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (0:ℤ)
    else
      (-1255078987043612467170964256327216821457387520000000000:ℤ))
    else
      (if j.val < 55 then
      (-151864557432277108527686675015593235396343889920000000000:ℤ)
    else
      (-18375611449305530131850087676886781482957610680320000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (-2223448985365969145953860608903300559437870892318720000000000:ℤ)
    else
      (-269037327229282266660417133677299367691982377970565120000000000:ℤ))
    else
      (if j.val < 59 then
      (-32553516594743154265910473174953223490729867734438379520000000000:ℤ)
    else
      (0:ℤ)))))))
def rowRow48 (j : Fin 60) : ℤ :=
  (if j.val < 30 then
      (if j.val < 15 then
      (if j.val < 7 then
      (if j.val < 3 then
      (if j.val < 1 then
      (1:ℤ)
    else
      (if j.val < 2 then
      (121:ℤ)
    else
      (14641:ℤ)))
    else
      (if j.val < 5 then
      (if j.val < 4 then
      (1771561:ℤ)
    else
      (214358881:ℤ))
    else
      (if j.val < 6 then
      (25937424601:ℤ)
    else
      (3138428376721:ℤ))))
    else
      (if j.val < 11 then
      (if j.val < 9 then
      (if j.val < 8 then
      (379749833583241:ℤ)
    else
      (45949729863572161:ℤ))
    else
      (if j.val < 10 then
      (4:ℤ)
    else
      (484:ℤ)))
    else
      (if j.val < 13 then
      (if j.val < 12 then
      (58564:ℤ)
    else
      (7086244:ℤ))
    else
      (if j.val < 14 then
      (112405708800:ℤ)
    else
      (13601090764800:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (1645731982540800:ℤ)
    else
      (if j.val < 17 then
      (199133569887436800:ℤ)
    else
      (24095161956379852800:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (2915514596721962188800:ℤ)
    else
      (352777266203357424844800:ℤ))
    else
      (if j.val < 21 then
      (42686049210606248406220800:ℤ)
    else
      (449622835200:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (54404363059200:ℤ)
    else
      (6582927930163200:ℤ))
    else
      (if j.val < 25 then
      (104421846039920640000:ℤ)
    else
      (12635043370830397440000:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (1528840247870478090240000:ℤ)
    else
      (184989669992327848919040000:ℤ))
    else
      (if j.val < 29 then
      (22383750069071669719203840000:ℤ)
    else
      (2708433758357672036023664640000:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (327720484761278316358863421440000:ℤ)
    else
      (if j.val < 32 then
      (39654178656114676279422473994240000:ℤ)
    else
      (417687384159682560000:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (50540173483321589760000:ℤ)
    else
      (6115360991481912360960000:ℤ))
    else
      (if j.val < 36 then
      (11737611618321752634949632000000:ℤ)
    else
      (1420251005816932068828905472000000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (171850371703848780328297562112000000:ℤ)
    else
      (20793894976165702419724005015552000000:ℤ))
    else
      (if j.val < 40 then
      (2516061292116049992786604606881792000000:ℤ)
    else
      (304443416346042049127179157432696832000000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (36837653377871087944388678049356316672000000:ℤ)
    else
      (46950446473287010539798528000000:ℤ))
    else
      (if j.val < 44 then
      (5681004023267728275315621888000000:ℤ)
    else
      (10903921930384889846196537498009600000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (1319374553576571671389781037259161600000000:ℤ)
    else
      (if j.val < 47 then
      (159644320982765172238163505508358553600000000:ℤ)
    else
      (19316962838914585840817784166511384985600000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (2337352503508664886738951884147877583257600000000:ℤ)
    else
      (282819652924548451295413177981893187574169600000000:ℤ))
    else
      (if j.val < 51 then
      (34221178003870362606744994535809075696474521600000000:ℤ)
    else
      (43615687721539559384786149992038400000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (5277498214306286685559124149036646400000000:ℤ)
    else
      (1225663073284777799971644781569547677204480000000000:ℤ))
    else
      (if j.val < 55 then
      (148305231867458113796569018569915268941742080000000000:ℤ)
    else
      (17944933055962431769384851246959747541950791680000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (2171336899771454244095567000882129452576045793280000000000:ℤ)
    else
      (262731764872345963535563607106737663761701540986880000000000:ℤ))
    else
      (if j.val < 59 then
      (31790543549553861587803196459915257315165886459412480000000000:ℤ)
    else
      (4902652293139111199886579126278190708817920000000000:ℤ)))))))
def rowRow49 (j : Fin 60) : ℤ :=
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
      (11:ℤ)
    else
      (1331:ℤ)))))
    else
      (if j.val < 22 then
      (if j.val < 18 then
      (if j.val < 16 then
      (161051:ℤ)
    else
      (if j.val < 17 then
      (19487171:ℤ)
    else
      (2357947691:ℤ)))
    else
      (if j.val < 20 then
      (if j.val < 19 then
      (285311670611:ℤ)
    else
      (34522712143931:ℤ))
    else
      (if j.val < 21 then
      (4177248169415651:ℤ)
    else
      (44:ℤ))))
    else
      (if j.val < 26 then
      (if j.val < 24 then
      (if j.val < 23 then
      (5324:ℤ)
    else
      (644204:ℤ))
    else
      (if j.val < 25 then
      (20437401600:ℤ)
    else
      (2472925593600:ℤ)))
    else
      (if j.val < 28 then
      (if j.val < 27 then
      (299223996825600:ℤ)
    else
      (36206103615897600:ℤ))
    else
      (if j.val < 29 then
      (4380938537523609600:ℤ)
    else
      (530093563040356761600:ℤ))))))
    else
      (if j.val < 45 then
      (if j.val < 37 then
      (if j.val < 33 then
      (if j.val < 31 then
      (64141321127883168153600:ℤ)
    else
      (if j.val < 32 then
      (7761099856473863346585600:ℤ)
    else
      (81749606400:ℤ)))
    else
      (if j.val < 35 then
      (if j.val < 34 then
      (9891702374400:ℤ)
    else
      (1196895987302400:ℤ))
    else
      (if j.val < 36 then
      (3445920919317381120000:ℤ)
    else
      (416956431237403115520000:ℤ))))
    else
      (if j.val < 41 then
      (if j.val < 39 then
      (if j.val < 38 then
      (50451728179725776977920000:ℤ)
    else
      (6104659109746819014328320000:ℤ))
    else
      (if j.val < 40 then
      (738663752279365100733726720000:ℤ)
    else
      (89378314025803177188780933120000:ℤ)))
    else
      (if j.val < 43 then
      (if j.val < 42 then
      (10814775997122184439842492907520000:ℤ)
    else
      (13783683677269524480000:ℤ))
    else
      (if j.val < 44 then
      (1667825724949612462080000:ℤ)
    else
      (4268222406662455503618048000000:ℤ)))))
    else
      (if j.val < 52 then
      (if j.val < 48 then
      (if j.val < 46 then
      (516454911206157115937783808000000:ℤ)
    else
      (if j.val < 47 then
      (62491044255945011028471840768000000:ℤ)
    else
      (7561416354969346334445092732928000000:ℤ)))
    else
      (if j.val < 50 then
      (if j.val < 49 then
      (914931378951290906467856220684288000000:ℤ)
    else
      (110706696853106199682610602702798848000000:ℤ))
    else
      (if j.val < 51 then
      (13395510319225850161595882927038660608000000:ℤ)
    else
      (17072889626649822014472192000000:ℤ))))
    else
      (if j.val < 56 then
      (if j.val < 54 then
      (if j.val < 53 then
      (2065819644824628463751135232000000:ℤ)
    else
      (599715706171168941540809562390528000000000:ℤ))
    else
      (if j.val < 55 then
      (72565600446711441926437957049253888000000000:ℤ)
    else
      (8780437654052084473098992802959720448000000000:ℤ)))
    else
      (if j.val < 58 then
      (if j.val < 57 then
      (1062432956140302221244978129158126174208000000000:ℤ)
    else
      (128554387692976568770642353628133267079168000000000:ℤ))
    else
      (if j.val < 59 then
      (15555080910850164821247724789004125316579328000000000:ℤ)
    else
      (2398862824684675766163238249562112000000000:ℤ)))))))
end
end Conjectures.Erdos.P931.IntegerK12L3D5
