module
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2BaseCover

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerBernsteinK5L3D2
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks IntegerBernsteinChecks
open scoped BigOperators
noncomputable section

local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

def pivL : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,466,467,468]
def freeL : List Nat := [465,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489]
def invPivL : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,468,465,466,467,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489]
private theorem pivotMap_fast_ok : checkPivotMapFast 490 468 22 pivL freeL invPivL = true := by decide +kernel
theorem pivotMap_ok : checkPivotMap 490 468 22 pivL freeL invPivL = true := checkPivotMap_of_fast 490 468 22 (by decide) pivL freeL invPivL pivotMap_fast_ok
def pivot : Fin 468 ⊕ Fin 22 ≃ Fin 490 := pivotEquivOfLists 490 468 22 pivL freeL invPivL pivotMap_ok

def rpermL : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,47,48,49,50,51,52,53,54,55,56,57,58,59,60,748,744,745,746,747,17,35,36,37,38,39,40,41,42,43,44,45,46,14,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,480,481,482,484,485,486,500,501,502,504,505,506,520,524,483,487,503,507,521,525,522,526,540,541,544,545,523,527,560,564,542,543,546,547,561,562,565,566,563,567,755,61,62,63,64,65,66,67,68,69,70,474,477,494,497,514,517,580,581,584,585,600,604,762,767,475,478,495,498,582,583,586,587,476,479,496,499,534,537,601,602,605,606,85,86,87,88,89,90,91,92,93,515,518,516,519,554,557,603,607,470,472,490,492,510,512,620,621,624,625,640,641,644,645,660,661,664,665,680,684,535,536,538,539,555,558,530,532,622,623,626,627,642,643,646,647,662,666,468,469,488,489,508,509,574,577,471,473,491,493,556,559,550,552,681,682,685,686,511,513,528,529,531,533,594,597,663,667,683,687,700,701,702,703,704,705,706,707,720,721,724,725,740,741,750,759,751,760,752,761,753,734,754,737,71,72,73,74,75,80,81,82,83,84,575,576,578,579,595,598,749,758,548,549,614,617,570,572,76,77,78,79,634,637,654,657,722,723,726,727,730,732,735,738,742,765,766,596,599,551,553,571,573,590,592,568,569,674,677,729,731,733,736,739,743,728,615,616,618,619,635,636,638,639,655,658,675,678,610,612,756,630,632,650,652,588,589,591,593,611,613,631,633,656,659,676,679,694,695,696,697,698,699,714,717,757,763,94,95,96,97,102,103,104,105,608,609,670,672,628,629,648,649,690,692,100,101,764,715,716,718,719,768,98,668,669,99,710,712,651,653,671,673,691,693,711,713,769,688,689,708,709,106,107,112,113,109,173,110,111,174,114,175,115,156,170,289,292,353,116,117,118,179,157,127,171,290,159,293,354,307,176,119,178,180,177,148,158,172,291,350,120,181,160,351,294,355,298,359,155,339,352,299,360,295,356,296,357,300,361,340,164,161,134,135,136,297,358,165,345,143,323,341,126,162,166,163,336,346,167,347,137,124,125,123,344,108,342,343,337,338,128,138,130,129,131,146,326,309,310,311,139,204,217,317,319,207,387,149,145,325,121,168,348,182,301,362,213,215,395,393,214,394,328,150,151,152,153,329,208,388,397,318,147,327,218,154,142,322,209,389,140,320,141,321,212,392,220,400,349,269,398,210,390,211,391,330,331,332,219,399,132,333,312,169,216,334,308,384,205,385,206,386,249,281,258,231,457,420,415,196,203,240,144,377,250,430,251,431,188,368,252,432,221,222,223,224,225,401,402,403,195,375,404,253,433,372,192,191,412,316,234,405,189,369,241,421,242,422,243,423,306,187,198,378,197,236,199,379,270,254,271,272,429,282,396,286,288,466,434,462,449,450,451,452,461,244,424,247,245,248,246,268,417,425,427,448,464,235,263,447,265,264,280,266,278,267,277,279,446,284,285,460,287,444,335,383,426,428,443,445,458,459,465,467,194,374,380,200,367,230,410,407,122,273,371,185,133,411,232,233,313,302,186,363,373,190,226,366,257,274,201,381,283,184,365,439,183,440,262,202,193,409,414,227,256,228,229,237,238,370,239,255,259,260,408,276,261,275,303,304,305,314,315,324,364,376,382,406,413,416,418,419,435,436,437,438,441,442,453,454,455,456,463]
def invRpermL : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,46,47,48,33,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,34,35,36,37,38,39,40,41,42,43,44,45,14,15,16,17,18,19,20,21,22,23,24,25,26,27,107,108,109,110,111,112,113,114,115,116,260,261,262,263,264,284,285,286,287,265,266,267,268,269,149,150,151,152,153,154,155,156,157,363,364,365,366,389,392,381,382,367,368,369,370,408,409,492,412,414,415,410,411,417,419,425,426,427,438,447,517,699,490,488,489,479,430,497,500,499,501,567,703,469,470,471,487,498,507,547,549,543,476,589,515,502,539,442,514,530,531,532,533,542,455,420,429,443,433,449,468,480,482,467,474,481,485,518,570,421,431,444,413,416,418,437,441,439,428,440,448,520,723,720,702,709,628,595,619,712,614,613,727,691,607,586,631,629,633,694,717,726,587,508,575,577,512,535,545,558,560,551,523,527,524,571,509,541,565,553,599,600,601,602,603,713,730,732,733,696,582,705,706,617,664,632,734,735,737,588,621,623,625,652,655,657,654,656,579,591,593,597,610,636,738,731,715,581,739,740,743,725,665,668,667,670,672,658,556,635,637,638,700,716,744,742,673,671,674,669,580,640,719,676,677,642,679,643,422,432,445,423,434,451,460,462,472,453,458,464,521,708,745,746,747,627,436,573,504,505,506,569,707,748,749,616,510,538,511,548,550,544,477,750,516,503,540,529,534,562,563,564,568,572,681,483,495,496,456,466,478,493,494,491,475,484,486,519,555,446,450,457,424,435,452,461,463,473,454,459,465,522,710,751,721,714,695,596,620,736,701,612,711,692,608,752,590,630,634,693,718,753,682,574,576,578,513,536,546,559,561,552,526,528,525,641,537,557,566,554,604,605,606,609,618,754,698,741,728,697,704,615,755,729,585,756,659,757,758,584,622,624,626,653,660,683,661,684,639,592,594,598,611,645,759,760,761,762,722,724,763,764,685,680,686,675,666,662,647,648,649,650,765,766,767,768,583,687,688,678,651,646,769,663,689,644,690,204,205,166,212,167,213,117,131,139,118,132,140,66,67,68,80,69,70,71,81,206,207,168,214,169,215,119,133,141,120,134,142,72,73,74,82,75,76,77,83,208,209,170,224,171,225,121,158,160,122,159,161,78,84,86,92,79,85,87,93,226,227,192,228,193,229,143,186,187,144,188,189,88,89,96,97,90,91,98,99,278,279,218,305,219,306,162,190,216,163,191,217,94,100,101,104,95,102,103,105,311,312,282,307,283,308,210,270,271,211,272,273,123,124,135,136,125,126,137,138,341,342,309,343,310,344,230,274,303,231,275,304,127,145,146,164,128,147,148,165,371,372,334,345,335,346,280,322,323,281,324,325,172,173,194,195,174,175,196,197,375,376,337,347,338,348,288,326,327,289,328,329,176,177,198,199,178,179,200,201,377,378,339,395,340,396,290,330,349,291,331,350,180,181,202,232,182,183,203,233,390,391,373,397,374,398,313,332,351,314,333,352,184,220,221,234,185,222,223,235,404,405,379,399,380,400,353,354,355,356,357,358,236,237,238,239,240,241,242,243,406,407,393,401,394,402,359,384,385,360,386,387,244,245,292,293,246,247,294,295,321,315,296,316,297,317,257,298,318,259,299,319,248,249,300,320,29,30,31,32,28,276,250,252,254,256,258,106,336,361,277,251,253,255,129,362,383,301,302,130,388,403]
def cpermL : List Nat := [0,11,22,33,44,55,66,77,88,99,110,121,132,143,616,627,638,649,660,671,682,693,704,715,726,737,748,759,153,307,461,615,769,187,462,473,484,495,506,517,528,539,550,561,572,583,154,165,176,198,209,220,231,242,253,264,308,319,330,341,352,363,374,385,396,407,163,317,471,164,318,472,174,328,482,175,329,483,185,186,625,626,636,637,339,340,493,494,196,350,197,351,647,648,207,208,504,658,505,659,361,515,362,516,669,670,451,1,12,23,34,45,56,67,78,89,100,161,162,172,173,183,184,64,372,65,373,229,230,605,297,469,470,480,481,526,680,527,681,623,624,634,635,194,195,383,537,384,538,617,628,639,650,661,672,683,694,705,491,492,645,646,205,206,691,692,159,160,170,171,181,182,86,394,87,395,97,405,98,406,108,416,109,417,273,274,502,656,503,657,513,514,192,193,548,702,549,703,559,713,560,714,570,571,157,158,168,169,179,180,370,371,621,622,632,633,667,668,203,204,427,581,428,582,643,644,190,191,654,655,227,228,724,725,735,736,130,438,592,746,131,439,593,747,141,449,142,450,152,460,147,455,148,456,149,457,150,458,151,459,155,166,177,188,199,463,474,485,496,507,524,678,525,679,535,536,146,454,201,202,392,393,368,369,309,320,331,342,403,404,414,415,603,757,604,758,610,611,612,613,614,608,609,689,690,665,666,676,677,225,226,366,367,271,272,763,764,765,766,767,768,762,546,700,547,701,557,711,558,712,568,569,579,580,390,391,452,401,402,412,413,223,224,687,688,698,699,709,710,722,723,733,734,436,590,744,437,591,745,447,448,453,606,2,13,24,35,618,629,640,651,388,389,269,270,399,400,410,411,588,589,464,475,607,601,755,602,756,760,156,267,268,310,445,446,720,721,731,732,742,743,753,754,761,586,587,443,444,3,619,48,59,15,47,26,37,58,70,69,81,631,16,17,49,50,92,103,114,113,642,275,27,28,664,60,61,286,80,125,102,124,91,594,653,38,39,18,136,135,675,29,71,72,115,116,620,663,36,126,127,82,83,93,94,137,138,674,719,686,321,332,343,104,105,730,729,465,466,685,200,697,741,708,478,740,752,751,354,178,189,167,718,4,696,707,641,652,222,365,244,233,255,498,499,232,243,254,376,479,19,353,375,511,512,530,487,488,145,298,299,144,305,303,728,291,292,577,739,280,519,541,552,563,574,531,215,214,14,364,509,510,30,585,409,408,379,380,387,386,398,397,258,259,51,52,5,6,25,236,237,247,248,540,551,562,40,41,266,573,265,7,8,584,221,630,489,490,500,501,9,10,311,312,313,314,467,468,315,316,476,477,20,21,31,32,276,210,42,43,57,68,79,90,101,219,73,240,431,430,95,53,54,333,334,322,323,344,345,106,277,287,326,327,337,338,348,349,288,211,335,336,324,325,346,347,46,74,75,76,96,251,252,62,129,63,218,306,84,107,117,128,263,359,360,695,673,706,684,381,486,717,750,382,662,497,716,749,300,239,118,293,301,260,241,294,262,217,140,296,261,133,216,738,283,424,304,284,282,302,120,285,419,420,358,357,377,256,213,212,429,234,290,235,418,355,356,378,421,442,245,246,441,422,257,289,440,508,518,520,727,119,238,595,249,426,598,553,578,534,523,423,295,533,250,279,566,599,600,278,425,522,529,432,122,521,433,555,111,112,576,281,123,542,532,575,434,543,544,545,134,139,596,435,554,556,85,564,565,567,597]
def invCpermTree : BTree ℕ :=
  BTree.node
  (BTree.node
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 0) (BTree.leaf 107)) (BTree.node (BTree.leaf 363) (BTree.leaf 408))) (BTree.node (BTree.node (BTree.leaf 492) (BTree.leaf 555)) (BTree.node (BTree.leaf 556) (BTree.leaf 570))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 571) (BTree.leaf 579)) (BTree.node (BTree.leaf 580) (BTree.leaf 1))) (BTree.node (BTree.node (BTree.leaf 108) (BTree.leaf 364)) (BTree.node (BTree.leaf 537) (BTree.leaf 412)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 421) (BTree.leaf 422)) (BTree.node (BTree.leaf 446) (BTree.leaf 509))) (BTree.node (BTree.node (BTree.leaf 591) (BTree.leaf 592)) (BTree.node (BTree.leaf 2) (BTree.leaf 109))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 365) (BTree.leaf 557)) (BTree.node (BTree.leaf 414) (BTree.leaf 431))) (BTree.node (BTree.node (BTree.leaf 432) (BTree.leaf 450)) (BTree.node (BTree.leaf 541) (BTree.leaf 593))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 594) (BTree.leaf 3)) (BTree.node (BTree.leaf 110) (BTree.leaf 366))) (BTree.node (BTree.node (BTree.leaf 457) (BTree.leaf 415)) (BTree.node (BTree.leaf 444) (BTree.leaf 445))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 565) (BTree.leaf 566)) (BTree.node (BTree.leaf 597) (BTree.leaf 598))) (BTree.node (BTree.node (BTree.leaf 4) (BTree.leaf 111)) (BTree.node (BTree.leaf 635) (BTree.leaf 413)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 410) (BTree.leaf 423)) (BTree.node (BTree.leaf 424) (BTree.leaf 553))) (BTree.node (BTree.node (BTree.leaf 554) (BTree.leaf 610)) (BTree.node (BTree.leaf 611) (BTree.leaf 5))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 112) (BTree.leaf 599)) (BTree.node (BTree.leaf 416) (BTree.leaf 411))) (BTree.node (BTree.node (BTree.leaf 434) (BTree.leaf 435)) (BTree.node (BTree.leaf 642) (BTree.leaf 644)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 123) (BTree.leaf 125)) (BTree.node (BTree.leaf 6) (BTree.leaf 113))) (BTree.node (BTree.node (BTree.leaf 600) (BTree.leaf 418)) (BTree.node (BTree.leaf 417) (BTree.leaf 451))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 452) (BTree.leaf 605)) (BTree.node (BTree.leaf 636) (BTree.leaf 637))) (BTree.node (BTree.node (BTree.leaf 638) (BTree.leaf 7)) (BTree.node (BTree.leaf 114) (BTree.leaf 601)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 437) (BTree.leaf 419)) (BTree.node (BTree.leaf 460) (BTree.leaf 461))) (BTree.node (BTree.node (BTree.leaf 647) (BTree.leaf 765)) (BTree.node (BTree.leaf 172) (BTree.leaf 174))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 8) (BTree.leaf 115)) (BTree.node (BTree.leaf 602) (BTree.leaf 441))) (BTree.node (BTree.node (BTree.leaf 425) (BTree.leaf 462)) (BTree.node (BTree.leaf 463) (BTree.leaf 609))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 639) (BTree.leaf 176)) (BTree.node (BTree.leaf 178) (BTree.leaf 9))) (BTree.node (BTree.node (BTree.leaf 116) (BTree.leaf 603)) (BTree.node (BTree.leaf 439) (BTree.leaf 426))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 472) (BTree.leaf 473)) (BTree.node (BTree.leaf 618) (BTree.leaf 648))) (BTree.node (BTree.node (BTree.leaf 180) (BTree.leaf 182)) (BTree.node (BTree.leaf 10) (BTree.leaf 747)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 748) (BTree.leaf 428)) (BTree.node (BTree.leaf 427) (BTree.leaf 453))) (BTree.node (BTree.node (BTree.leaf 454) (BTree.leaf 649)) (BTree.node (BTree.leaf 669) (BTree.leaf 720))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 689) (BTree.leaf 11)) (BTree.node (BTree.leaf 743) (BTree.leaf 751))) (BTree.node (BTree.node (BTree.leaf 440) (BTree.leaf 438)) (BTree.node (BTree.leaf 458) (BTree.leaf 459))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 650) (BTree.leaf 643)) (BTree.node (BTree.leaf 236) (BTree.leaf 240))) (BTree.node (BTree.node (BTree.leaf 12) (BTree.leaf 680)) (BTree.node (BTree.leaf 759) (BTree.leaf 448))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 447) (BTree.leaf 464)) (BTree.node (BTree.leaf 465) (BTree.leaf 760))) (BTree.node (BTree.node (BTree.leaf 677) (BTree.leaf 244)) (BTree.node (BTree.leaf 246) (BTree.leaf 13)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 520) (BTree.leaf 517)) (BTree.node (BTree.leaf 276) (BTree.leaf 250))) (BTree.node (BTree.node (BTree.leaf 252) (BTree.leaf 254)) (BTree.node (BTree.leaf 256) (BTree.leaf 258))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 248) (BTree.leaf 28)) (BTree.node (BTree.leaf 46) (BTree.leaf 260))) (BTree.node (BTree.node (BTree.leaf 389) (BTree.leaf 204)) (BTree.node (BTree.leaf 205) (BTree.leaf 166))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 167) (BTree.leaf 117)) (BTree.node (BTree.leaf 118) (BTree.leaf 66))) (BTree.node (BTree.node (BTree.leaf 69) (BTree.leaf 47)) (BTree.node (BTree.leaf 261) (BTree.leaf 490))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 206) (BTree.leaf 207)) (BTree.node (BTree.leaf 168) (BTree.leaf 169))) (BTree.node (BTree.node (BTree.leaf 119) (BTree.leaf 120)) (BTree.node (BTree.leaf 72) (BTree.leaf 75)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 48) (BTree.leaf 262)) (BTree.node (BTree.leaf 488) (BTree.leaf 208))) (BTree.node (BTree.node (BTree.leaf 209) (BTree.leaf 170)) (BTree.node (BTree.leaf 171) (BTree.leaf 121))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 122) (BTree.leaf 78)) (BTree.node (BTree.leaf 79) (BTree.leaf 33))) (BTree.node (BTree.node (BTree.leaf 263) (BTree.leaf 489)) (BTree.node (BTree.leaf 226) (BTree.leaf 227)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 192) (BTree.leaf 193)) (BTree.node (BTree.leaf 143) (BTree.leaf 144))) (BTree.node (BTree.node (BTree.leaf 88) (BTree.leaf 90)) (BTree.node (BTree.leaf 49) (BTree.leaf 264))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 479) (BTree.leaf 278)) (BTree.node (BTree.leaf 279) (BTree.leaf 218))) (BTree.node (BTree.node (BTree.leaf 219) (BTree.leaf 162)) (BTree.node (BTree.leaf 163) (BTree.leaf 94)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 95) (BTree.leaf 50)) (BTree.node (BTree.leaf 596) (BTree.leaf 628))) (BTree.node (BTree.node (BTree.leaf 698) (BTree.leaf 697)) (BTree.node (BTree.leaf 536) (BTree.leaf 535))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 681) (BTree.leaf 676)) (BTree.node (BTree.leaf 645) (BTree.leaf 604))) (BTree.node (BTree.node (BTree.leaf 51) (BTree.leaf 573)) (BTree.node (BTree.leaf 497) (BTree.leaf 341))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 342) (BTree.leaf 309)) (BTree.node (BTree.leaf 310) (BTree.leaf 230))) (BTree.node (BTree.node (BTree.leaf 231) (BTree.leaf 127)) (BTree.node (BTree.leaf 128) (BTree.leaf 52))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 504) (BTree.leaf 500)) (BTree.node (BTree.leaf 700) (BTree.leaf 702))) (BTree.node (BTree.node (BTree.leaf 558) (BTree.leaf 559)) (BTree.node (BTree.leaf 721) (BTree.leaf 668)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 606) (BTree.leaf 673)) (BTree.node (BTree.leaf 53) (BTree.leaf 505))) (BTree.node (BTree.node (BTree.leaf 499) (BTree.leaf 709)) (BTree.node (BTree.leaf 710) (BTree.leaf 560))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 561) (BTree.leaf 723)) (BTree.node (BTree.leaf 733) (BTree.leaf 640))) (BTree.node (BTree.node (BTree.leaf 641) (BTree.leaf 54)) (BTree.node (BTree.leaf 506) (BTree.leaf 501)))))))))
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 696) (BTree.leaf 713)) (BTree.node (BTree.leaf 551) (BTree.leaf 552))) (BTree.node (BTree.node (BTree.leaf 672) (BTree.leaf 679)) (BTree.node (BTree.leaf 675) (BTree.leaf 651))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 55) (BTree.leaf 569)) (BTree.node (BTree.leaf 567) (BTree.leaf 390))) (BTree.node (BTree.node (BTree.leaf 391) (BTree.leaf 373)) (BTree.node (BTree.leaf 374) (BTree.leaf 313)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 314) (BTree.leaf 184)) (BTree.node (BTree.leaf 185) (BTree.leaf 430))) (BTree.node (BTree.node (BTree.leaf 595) (BTree.leaf 619)) (BTree.node (BTree.leaf 738) (BTree.leaf 734))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 528) (BTree.leaf 750)) (BTree.node (BTree.leaf 687) (BTree.leaf 683))) (BTree.node (BTree.node (BTree.leaf 686) (BTree.leaf 690)) (BTree.node (BTree.leaf 436) (BTree.leaf 620))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 627) (BTree.leaf 714)) (BTree.node (BTree.leaf 701) (BTree.leaf 524))) (BTree.node (BTree.node (BTree.leaf 525) (BTree.leaf 670)) (BTree.node (BTree.leaf 674) (BTree.leaf 731))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 678) (BTree.leaf 130)) (BTree.node (BTree.leaf 518) (BTree.leaf 519))) (BTree.node (BTree.node (BTree.leaf 667) (BTree.leaf 671)) (BTree.node (BTree.leaf 688) (BTree.leaf 522)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 685) (BTree.leaf 521)) (BTree.node (BTree.leaf 646) (BTree.leaf 29))) (BTree.node (BTree.node (BTree.leaf 56) (BTree.leaf 284)) (BTree.node (BTree.leaf 392) (BTree.leaf 581))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 582) (BTree.leaf 583)) (BTree.node (BTree.leaf 584) (BTree.leaf 587))) (BTree.node (BTree.node (BTree.leaf 588) (BTree.leaf 67)) (BTree.node (BTree.leaf 70) (BTree.leaf 57)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 285) (BTree.leaf 469)) (BTree.node (BTree.leaf 614) (BTree.leaf 615))) (BTree.node (BTree.node (BTree.leaf 631) (BTree.leaf 632)) (BTree.node (BTree.leaf 621) (BTree.leaf 622))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 73) (BTree.leaf 76)) (BTree.node (BTree.leaf 58) (BTree.leaf 286))) (BTree.node (BTree.node (BTree.leaf 470) (BTree.leaf 612)) (BTree.node (BTree.leaf 613) (BTree.leaf 629)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 630) (BTree.leaf 623)) (BTree.node (BTree.leaf 624) (BTree.leaf 84))) (BTree.node (BTree.node (BTree.leaf 85) (BTree.leaf 59)) (BTree.node (BTree.leaf 287) (BTree.leaf 471))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 616) (BTree.leaf 617)) (BTree.node (BTree.leaf 633) (BTree.leaf 634))) (BTree.node (BTree.node (BTree.leaf 625) (BTree.leaf 626)) (BTree.node (BTree.leaf 89) (BTree.leaf 91))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 60) (BTree.leaf 510)) (BTree.node (BTree.leaf 487) (BTree.leaf 704))) (BTree.node (BTree.node (BTree.leaf 705) (BTree.leaf 694)) (BTree.node (BTree.leaf 693) (BTree.leaf 652))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 653) (BTree.leaf 100)) (BTree.node (BTree.leaf 102) (BTree.leaf 61))) (BTree.node (BTree.node (BTree.leaf 538) (BTree.leaf 498)) (BTree.node (BTree.leaf 311) (BTree.leaf 312)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 282) (BTree.leaf 283)) (BTree.node (BTree.leaf 210) (BTree.leaf 211))) (BTree.node (BTree.node (BTree.leaf 124) (BTree.leaf 126)) (BTree.node (BTree.leaf 62) (BTree.leaf 511))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 507) (BTree.leaf 695)) (BTree.node (BTree.leaf 706) (BTree.leaf 545))) (BTree.node (BTree.node (BTree.leaf 546) (BTree.leaf 658)) (BTree.node (BTree.leaf 662) (BTree.leaf 145))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 147) (BTree.leaf 63)) (BTree.node (BTree.leaf 548) (BTree.leaf 547))) (BTree.node (BTree.node (BTree.leaf 371) (BTree.leaf 372)) (BTree.node (BTree.leaf 334) (BTree.leaf 335))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 280) (BTree.leaf 281)) (BTree.node (BTree.leaf 173) (BTree.leaf 175))) (BTree.node (BTree.node (BTree.leaf 64) (BTree.leaf 550)) (BTree.node (BTree.leaf 549) (BTree.leaf 375)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 376) (BTree.leaf 337)) (BTree.node (BTree.leaf 338) (BTree.leaf 288))) (BTree.node (BTree.node (BTree.leaf 289) (BTree.leaf 177)) (BTree.node (BTree.leaf 179) (BTree.leaf 65))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 544) (BTree.leaf 543)) (BTree.node (BTree.leaf 377) (BTree.leaf 378))) (BTree.node (BTree.node (BTree.leaf 339) (BTree.leaf 340)) (BTree.node (BTree.leaf 290) (BTree.leaf 291))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 181) (BTree.leaf 183)) (BTree.node (BTree.leaf 703) (BTree.leaf 691))) (BTree.node (BTree.node (BTree.leaf 692) (BTree.leaf 707)) (BTree.node (BTree.leaf 712) (BTree.leaf 730))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 684) (BTree.leaf 739)) (BTree.node (BTree.leaf 724) (BTree.leaf 220))) (BTree.node (BTree.node (BTree.leaf 222) (BTree.leaf 699)) (BTree.node (BTree.leaf 608) (BTree.leaf 607)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 742) (BTree.leaf 745)) (BTree.node (BTree.leaf 755) (BTree.leaf 762))) (BTree.node (BTree.node (BTree.leaf 353) (BTree.leaf 356)) (BTree.node (BTree.leaf 237) (BTree.leaf 241))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 715) (BTree.leaf 711)) (BTree.node (BTree.leaf 708) (BTree.leaf 406))) (BTree.node (BTree.node (BTree.leaf 407) (BTree.leaf 393)) (BTree.node (BTree.leaf 394) (BTree.leaf 359)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 360) (BTree.leaf 245)) (BTree.node (BTree.leaf 247) (BTree.leaf 106))) (BTree.node (BTree.node (BTree.leaf 336) (BTree.leaf 361)) (BTree.node (BTree.leaf 277) (BTree.leaf 251))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 253) (BTree.leaf 255)) (BTree.node (BTree.leaf 257) (BTree.leaf 259))) (BTree.node (BTree.node (BTree.leaf 249) (BTree.leaf 30)) (BTree.node (BTree.leaf 34) (BTree.leaf 265)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 381) (BTree.leaf 476)) (BTree.node (BTree.leaf 477) (BTree.leaf 585))) (BTree.node (BTree.node (BTree.leaf 586) (BTree.leaf 131)) (BTree.node (BTree.leaf 132) (BTree.leaf 68))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 71) (BTree.leaf 35)) (BTree.node (BTree.leaf 266) (BTree.leaf 382))) (BTree.node (BTree.node (BTree.leaf 589) (BTree.leaf 590)) (BTree.node (BTree.leaf 483) (BTree.leaf 508))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 133) (BTree.leaf 134)) (BTree.node (BTree.leaf 74) (BTree.leaf 77))) (BTree.node (BTree.node (BTree.leaf 36) (BTree.leaf 267)) (BTree.node (BTree.leaf 659) (BTree.leaf 515))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 516) (BTree.leaf 575)) (BTree.node (BTree.leaf 576) (BTree.leaf 158))) (BTree.node (BTree.node (BTree.leaf 159) (BTree.leaf 86)) (BTree.node (BTree.leaf 87) (BTree.leaf 37)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 268) (BTree.leaf 664)) (BTree.node (BTree.leaf 502) (BTree.leaf 503))) (BTree.node (BTree.node (BTree.leaf 577) (BTree.leaf 578)) (BTree.node (BTree.leaf 186) (BTree.leaf 188))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 96) (BTree.leaf 98)) (BTree.node (BTree.leaf 38) (BTree.leaf 269))) (BTree.node (BTree.node (BTree.leaf 716) (BTree.leaf 539)) (BTree.node (BTree.leaf 540) (BTree.leaf 512))))))))))
  (BTree.node
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 513) (BTree.leaf 190)) (BTree.node (BTree.leaf 191) (BTree.leaf 101))) (BTree.node (BTree.node (BTree.leaf 103) (BTree.leaf 39)) (BTree.node (BTree.leaf 717) (BTree.leaf 529))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 718) (BTree.leaf 744)) (BTree.node (BTree.leaf 740) (BTree.leaf 729))) (BTree.node (BTree.node (BTree.leaf 270) (BTree.leaf 272)) (BTree.node (BTree.leaf 135) (BTree.leaf 137)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 40) (BTree.leaf 741)) (BTree.node (BTree.leaf 514) (BTree.leaf 534))) (BTree.node (BTree.node (BTree.leaf 753) (BTree.leaf 732)) (BTree.node (BTree.leaf 728) (BTree.leaf 274))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 275) (BTree.leaf 146)) (BTree.node (BTree.leaf 148) (BTree.leaf 41))) (BTree.node (BTree.node (BTree.leaf 562) (BTree.leaf 530)) (BTree.node (BTree.leaf 752) (BTree.leaf 756))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 757) (BTree.leaf 758)) (BTree.node (BTree.leaf 322) (BTree.leaf 324))) (BTree.node (BTree.node (BTree.leaf 194) (BTree.leaf 196)) (BTree.node (BTree.leaf 42) (BTree.leaf 563))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 531) (BTree.leaf 726)) (BTree.node (BTree.leaf 763) (BTree.leaf 746))) (BTree.node (BTree.node (BTree.leaf 764) (BTree.leaf 326)) (BTree.node (BTree.leaf 328) (BTree.leaf 198)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 200) (BTree.leaf 43)) (BTree.node (BTree.leaf 564) (BTree.leaf 532))) (BTree.node (BTree.node (BTree.leaf 766) (BTree.leaf 767)) (BTree.node (BTree.leaf 735) (BTree.leaf 768))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 330) (BTree.leaf 331)) (BTree.node (BTree.leaf 202) (BTree.leaf 203))) (BTree.node (BTree.node (BTree.leaf 44) (BTree.leaf 568)) (BTree.node (BTree.leaf 533) (BTree.leaf 754)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 749) (BTree.leaf 526)) (BTree.node (BTree.leaf 727) (BTree.leaf 332))) (BTree.node (BTree.node (BTree.leaf 333) (BTree.leaf 221)) (BTree.node (BTree.leaf 223) (BTree.leaf 45))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 572) (BTree.leaf 542)) (BTree.node (BTree.leaf 404) (BTree.leaf 405))) (BTree.node (BTree.node (BTree.leaf 379) (BTree.leaf 380)) (BTree.node (BTree.leaf 354) (BTree.leaf 357)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 238) (BTree.leaf 242)) (BTree.node (BTree.leaf 442) (BTree.leaf 722))) (BTree.node (BTree.node (BTree.leaf 761) (BTree.leaf 769)) (BTree.node (BTree.leaf 725) (BTree.leaf 736))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 737) (BTree.leaf 384)) (BTree.node (BTree.leaf 386) (BTree.leaf 292))) (BTree.node (BTree.node (BTree.leaf 294) (BTree.leaf 129)) (BTree.node (BTree.leaf 362) (BTree.leaf 383))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 301) (BTree.leaf 302)) (BTree.node (BTree.leaf 296) (BTree.leaf 297))) (BTree.node (BTree.node (BTree.leaf 298) (BTree.leaf 299)) (BTree.node (BTree.leaf 300) (BTree.leaf 31))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 14) (BTree.leaf 149)) (BTree.node (BTree.leaf 367) (BTree.leaf 409))) (BTree.node (BTree.node (BTree.leaf 455) (BTree.leaf 212)) (BTree.node (BTree.leaf 213) (BTree.leaf 139)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 140) (BTree.leaf 80)) (BTree.node (BTree.leaf 81) (BTree.leaf 15))) (BTree.node (BTree.node (BTree.leaf 150) (BTree.leaf 368)) (BTree.node (BTree.leaf 574) (BTree.leaf 420))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 214) (BTree.leaf 215)) (BTree.node (BTree.leaf 141) (BTree.leaf 142))) (BTree.node (BTree.node (BTree.leaf 82) (BTree.leaf 83)) (BTree.node (BTree.leaf 16) (BTree.leaf 151))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 369) (BTree.leaf 495)) (BTree.node (BTree.leaf 429) (BTree.leaf 224))) (BTree.node (BTree.node (BTree.leaf 225) (BTree.leaf 160)) (BTree.node (BTree.leaf 161) (BTree.leaf 92))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 93) (BTree.leaf 17)) (BTree.node (BTree.leaf 152) (BTree.leaf 370))) (BTree.node (BTree.node (BTree.leaf 496) (BTree.leaf 443)) (BTree.node (BTree.leaf 228) (BTree.leaf 229)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 187) (BTree.leaf 189)) (BTree.node (BTree.leaf 97) (BTree.leaf 99))) (BTree.node (BTree.node (BTree.leaf 18) (BTree.leaf 153)) (BTree.node (BTree.leaf 663) (BTree.leaf 456))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 433) (BTree.leaf 305)) (BTree.node (BTree.leaf 306) (BTree.leaf 216))) (BTree.node (BTree.node (BTree.leaf 217) (BTree.leaf 104)) (BTree.node (BTree.leaf 105) (BTree.leaf 19))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 154) (BTree.leaf 655)) (BTree.node (BTree.leaf 466) (BTree.leaf 449))) (BTree.node (BTree.node (BTree.leaf 307) (BTree.leaf 308)) (BTree.node (BTree.leaf 271) (BTree.leaf 273))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 136) (BTree.leaf 138)) (BTree.node (BTree.leaf 20) (BTree.leaf 155))) (BTree.node (BTree.node (BTree.leaf 657) (BTree.leaf 478)) (BTree.node (BTree.leaf 468) (BTree.leaf 343)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 344) (BTree.leaf 303)) (BTree.node (BTree.leaf 304) (BTree.leaf 164))) (BTree.node (BTree.node (BTree.leaf 165) (BTree.leaf 21)) (BTree.node (BTree.leaf 156) (BTree.leaf 654))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 493) (BTree.leaf 480)) (BTree.node (BTree.leaf 345) (BTree.leaf 346))) (BTree.node (BTree.node (BTree.leaf 323) (BTree.leaf 325)) (BTree.node (BTree.leaf 195) (BTree.leaf 197)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 22) (BTree.leaf 157)) (BTree.node (BTree.leaf 656) (BTree.leaf 494))) (BTree.node (BTree.node (BTree.leaf 482) (BTree.leaf 347)) (BTree.node (BTree.leaf 348) (BTree.leaf 327))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 329) (BTree.leaf 199)) (BTree.node (BTree.leaf 201) (BTree.leaf 23))) (BTree.node (BTree.node (BTree.leaf 665) (BTree.leaf 660)) (BTree.node (BTree.leaf 491) (BTree.leaf 467)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 395) (BTree.leaf 396)) (BTree.node (BTree.leaf 349) (BTree.leaf 350))) (BTree.node (BTree.node (BTree.leaf 232) (BTree.leaf 233)) (BTree.node (BTree.leaf 24) (BTree.leaf 719))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 523) (BTree.leaf 475)) (BTree.node (BTree.leaf 474) (BTree.leaf 397))) (BTree.node (BTree.node (BTree.leaf 398) (BTree.leaf 351)) (BTree.node (BTree.leaf 352) (BTree.leaf 234))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 235) (BTree.leaf 25)) (BTree.node (BTree.leaf 682) (BTree.leaf 527))) (BTree.node (BTree.node (BTree.leaf 484) (BTree.leaf 481)) (BTree.node (BTree.leaf 399) (BTree.leaf 400))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 355) (BTree.leaf 358)) (BTree.node (BTree.leaf 239) (BTree.leaf 243))) (BTree.node (BTree.node (BTree.leaf 26) (BTree.leaf 666)) (BTree.node (BTree.leaf 661) (BTree.leaf 486)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 485) (BTree.leaf 401)) (BTree.node (BTree.leaf 402) (BTree.leaf 385))) (BTree.node (BTree.node (BTree.leaf 387) (BTree.leaf 293)) (BTree.node (BTree.leaf 295) (BTree.leaf 27))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 388) (BTree.leaf 403)) (BTree.node (BTree.leaf 321) (BTree.leaf 315))) (BTree.node (BTree.node (BTree.leaf 316) (BTree.leaf 317)) (BTree.node (BTree.leaf 318) (BTree.leaf 319)))))))))
    (BTree.node
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 320) (BTree.leaf 32)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))))))
      (BTree.node
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770)))))))
        (BTree.node
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))))
          (BTree.node
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770)))))
            (BTree.node
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))
              (BTree.node (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))) (BTree.node (BTree.node (BTree.leaf 770) (BTree.leaf 770)) (BTree.node (BTree.leaf 770) (BTree.leaf 770))))))))))
theorem invCpermTree_depth : invCpermTree.isDepth 10 = true := by rfl
def invCpermL : List Nat := invCpermTree.toList.take 770
private theorem rperm_fast_ok : checkPermInvFast 770 rpermL invRpermL = true := by decide +kernel
private theorem cperm_fast_ok : checkPermInvFast 770 cpermL invCpermL = true := by decide +kernel
theorem rperm_ok : checkPermInv 770 rpermL invRpermL = true := checkPermInv_of_fast 770 (by decide) rpermL invRpermL rperm_fast_ok
theorem cperm_ok : checkPermInv 770 cpermL invCpermL = true := checkPermInv_of_fast 770 (by decide) cpermL invCpermL cperm_fast_ok

theorem colsList_nodup : (colsList.map fun c => (c.u, c.v, c.s)).Nodup := by
  -- The frozen columns are ordered by degree in s, then v, then u.
  let key (triple : ℕ × ℕ × ℕ) : ℕ := triple.2.2 * 512 + triple.2.1 * 32 + triple.1
  let ltKey (a b : ℕ × ℕ × ℕ) := key a < key b
  have htrans : Trans ltKey ltKey ltKey := ⟨fun ha hb => Nat.lt_trans ha hb⟩
  have hchain : (colsList.map fun c => (c.u, c.v, c.s)).IsChain ltKey := by
    decide +kernel
  exact (@List.IsChain.pairwise _ _ _ htrans hchain).imp fun hlt heq =>
    (Nat.ne_of_lt hlt) (congrArg key heq)
theorem cols_eq_of_uvs (i j : Fin 490) (hu : (cols i).u = (cols j).u) (hv : (cols i).v = (cols j).v) (hs : (cols i).s = (cols j).s) : i = j := by
  apply Fin.ext
  have hi : i.val < (colsList.map fun c => (c.u, c.v, c.s)).length := by simp [colsList_len, i.isLt]
  have hj : j.val < (colsList.map fun c => (c.u, c.v, c.s)).length := by simp [colsList_len, j.isLt]
  have h1 : (colsList.map fun c => (c.u, c.v, c.s))[i.val]'hi = ((cols i).u, (cols i).v, (cols i).s) := by
    rw [List.getElem_map]; unfold cols; rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact i.isLt)]
  have h2 : (colsList.map fun c => (c.u, c.v, c.s))[j.val]'hj = ((cols j).u, (cols j).v, (cols j).s) := by
    rw [List.getElem_map]; unfold cols; rw [List.getD_eq_getElem _ _ (by rw [colsList_len]; exact j.isLt)]
  exact (List.Nodup.getElem_inj_iff colsList_nodup).mp (h1.trans (by rw [hu, hv, hs]; exact h2.symm))

private theorem getD_def_eq (xs : List ℕ) (i d1 d2 : ℕ) (hi : i < xs.length) : xs.getD i d1 = xs.getD i d2 := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi]

def rperm : Equiv.Perm (Fin 770) := {
  toFun := fun i => ⟨rpermL.getD i.val 0 % 770, Nat.mod_lt _ (by decide)⟩
  invFun := fun i => ⟨invRpermL.getD i.val 0 % 770, Nat.mod_lt _ (by decide)⟩
  left_inv := fun i => by
    have hok := rperm_ok; unfold checkPermInv at hok; simp only [Bool.and_eq_true, Nat.beq_eq] at hok
    have h := List.all_eq_true.mp hok.2 i.val (List.mem_range.mpr i.isLt)
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    have hl1 : rpermL.length = 770 := hok.1.1
    have hl2 : invRpermL.length = 770 := hok.1.2
    apply Fin.ext; change invRpermL.getD (rpermL.getD i.val 0 % 770) 0 % 770 = i.val
    have hlt : rpermL.getD i.val 770 < 770 := of_decide_eq_true h.1.1
    rw [getD_def_eq rpermL i.val 0 770 (by omega), Nat.mod_eq_of_lt hlt, getD_def_eq invRpermL _ 0 770 (by omega), h.1.2, Nat.mod_eq_of_lt i.isLt]
  right_inv := fun i => by
    have hok := rperm_ok; unfold checkPermInv at hok; simp only [Bool.and_eq_true, Nat.beq_eq] at hok
    have h := List.all_eq_true.mp hok.2 i.val (List.mem_range.mpr i.isLt)
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    have hl1 : rpermL.length = 770 := hok.1.1
    have hl2 : invRpermL.length = 770 := hok.1.2
    apply Fin.ext; change rpermL.getD (invRpermL.getD i.val 0 % 770) 0 % 770 = i.val
    have hlt : invRpermL.getD i.val 770 < 770 := of_decide_eq_true h.2.1
    rw [getD_def_eq invRpermL i.val 0 770 (by omega), Nat.mod_eq_of_lt hlt, getD_def_eq rpermL _ 0 770 (by omega), h.2.2, Nat.mod_eq_of_lt i.isLt]
}
def cperm : Equiv.Perm (Fin 770) := {
  toFun := fun i => ⟨cpermL.getD i.val 0 % 770, Nat.mod_lt _ (by decide)⟩
  invFun := fun i => ⟨invCpermL.getD i.val 0 % 770, Nat.mod_lt _ (by decide)⟩
  left_inv := fun i => by
    have hok := cperm_ok; unfold checkPermInv at hok; simp only [Bool.and_eq_true, Nat.beq_eq] at hok
    have h := List.all_eq_true.mp hok.2 i.val (List.mem_range.mpr i.isLt)
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    have hl1 : cpermL.length = 770 := hok.1.1
    have hl2 : invCpermL.length = 770 := hok.1.2
    apply Fin.ext; change invCpermL.getD (cpermL.getD i.val 0 % 770) 0 % 770 = i.val
    have hlt : cpermL.getD i.val 770 < 770 := of_decide_eq_true h.1.1
    rw [getD_def_eq cpermL i.val 0 770 (by omega), Nat.mod_eq_of_lt hlt, getD_def_eq invCpermL _ 0 770 (by omega), h.1.2, Nat.mod_eq_of_lt i.isLt]
  right_inv := fun i => by
    have hok := cperm_ok; unfold checkPermInv at hok; simp only [Bool.and_eq_true, Nat.beq_eq] at hok
    have h := List.all_eq_true.mp hok.2 i.val (List.mem_range.mpr i.isLt)
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    have hl1 : cpermL.length = 770 := hok.1.1
    have hl2 : invCpermL.length = 770 := hok.1.2
    apply Fin.ext; change cpermL.getD (invCpermL.getD i.val 0 % 770) 0 % 770 = i.val
    have hlt : invCpermL.getD i.val 770 < 770 := of_decide_eq_true h.2.1
    rw [getD_def_eq invCpermL i.val 0 770 (by omega), Nat.mod_eq_of_lt hlt, getD_def_eq cpermL _ 0 770 (by omega), h.2.2, Nat.mod_eq_of_lt i.isLt]
}

theorem cperm_val_eq (c : Fin 770) : (cperm c).val = cpermL.getD c.val 770 := by
  change cpermL.getD c.val 0 % 770 = cpermL.getD c.val 770
  have hok := cperm_ok; unfold checkPermInv at hok; simp only [Bool.and_eq_true, Nat.beq_eq] at hok
  have h := List.all_eq_true.mp hok.2 c.val (List.mem_range.mpr c.isLt)
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  have hlt : cpermL.getD c.val 770 < 770 := of_decide_eq_true h.1.1
  rw [getD_def_eq cpermL c.val 0 770 (by omega), Nat.mod_eq_of_lt hlt]
theorem rperm_val_eq (r : Fin 770) : (rperm r).val = rpermL.getD r.val 770 := by
  change rpermL.getD r.val 0 % 770 = rpermL.getD r.val 770
  have hok := rperm_ok; unfold checkPermInv at hok; simp only [Bool.and_eq_true, Nat.beq_eq] at hok
  have h := List.all_eq_true.mp hok.2 r.val (List.mem_range.mpr r.isLt)
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  have hlt : rpermL.getD r.val 770 < 770 := of_decide_eq_true h.1.1
  rw [getD_def_eq rpermL r.val 0 770 (by omega), Nat.mod_eq_of_lt hlt]

structure DERowMeta where
  i : ℕ
  r_u : ℕ
  t : ℕ
  zrow : List ℕ
theorem pivot_free_val (f : Fin 22) : (pivot (Sum.inr f)).val = freeL.getD f.val 0 := by
  have hfl_len : freeL.length = 22 := by decide +kernel
  rw [show pivot = pivotEquivOfLists 490 468 22 pivL freeL invPivL pivotMap_ok from rfl,
    pivotEquivOfLists_inr_val]
  exact getD_def_eq freeL f.val 490 0 (by rw [hfl_len]; exact f.isLt)

end
end Conjectures.Erdos.P931.IntegerBernsteinK5L3D2
