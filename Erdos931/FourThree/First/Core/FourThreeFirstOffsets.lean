module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstRDrop0 : firstRowAt.drop 0 = firstRTail0 := rfl
#print axioms firstRDrop0

theorem firstRLen0 : firstR0.length = 49 := by decide
#print axioms firstRLen0

theorem firstRDrop1 : firstRowAt.drop 49 = firstRTail1 := firstDropStep firstRowAt firstR0 firstRTail1 0 49 firstRDrop0 firstRLen0
#print axioms firstRDrop1

theorem firstRLen1 : firstR1.length = 28 := by decide
#print axioms firstRLen1

theorem firstRDrop2 : firstRowAt.drop 77 = firstRTail2 := firstDropStep firstRowAt firstR1 firstRTail2 49 28 firstRDrop1 firstRLen1
#print axioms firstRDrop2

theorem firstRLen2 : firstR2.length = 22 := by decide
#print axioms firstRLen2

theorem firstRDrop3 : firstRowAt.drop 99 = firstRTail3 := firstDropStep firstRowAt firstR2 firstRTail3 77 22 firstRDrop2 firstRLen2
#print axioms firstRDrop3

theorem firstRLen3 : firstR3.length = 22 := by decide
#print axioms firstRLen3

theorem firstRDrop4 : firstRowAt.drop 121 = firstRTail4 := firstDropStep firstRowAt firstR3 firstRTail4 99 22 firstRDrop3 firstRLen3
#print axioms firstRDrop4

theorem firstRLen4 : firstR4.length = 31 := by decide
#print axioms firstRLen4

theorem firstRDrop5 : firstRowAt.drop 152 = firstRTail5 := firstDropStep firstRowAt firstR4 firstRTail5 121 31 firstRDrop4 firstRLen4
#print axioms firstRDrop5

theorem firstRLen5 : firstR5.length = 44 := by decide
#print axioms firstRLen5

theorem firstRDrop6 : firstRowAt.drop 196 = firstRTail6 := firstDropStep firstRowAt firstR5 firstRTail6 152 44 firstRDrop5 firstRLen5
#print axioms firstRDrop6

theorem firstRLen6 : firstR6.length = 66 := by decide
#print axioms firstRLen6

theorem firstRDrop7 : firstRowAt.drop 262 = firstRTail7 := firstDropStep firstRowAt firstR6 firstRTail7 196 66 firstRDrop6 firstRLen6
#print axioms firstRDrop7

theorem firstRLen7 : firstR7.length = 27 := by decide
#print axioms firstRLen7

theorem firstRDrop8 : firstRowAt.drop 289 = firstRTail8 := firstDropStep firstRowAt firstR7 firstRTail8 262 27 firstRDrop7 firstRLen7
#print axioms firstRDrop8

theorem firstRLen8 : firstR8.length = 15 := by decide
#print axioms firstRLen8

theorem firstRDrop9 : firstRowAt.drop 304 = firstRTail9 := firstDropStep firstRowAt firstR8 firstRTail9 289 15 firstRDrop8 firstRLen8
#print axioms firstRDrop9

theorem firstRLen9 : firstR9.length = 11 := by decide
#print axioms firstRLen9

theorem firstRDrop10 : firstRowAt.drop 315 = firstRTail10 := firstDropStep firstRowAt firstR9 firstRTail10 304 11 firstRDrop9 firstRLen9
#print axioms firstRDrop10

theorem firstRLen10 : firstR10.length = 12 := by decide
#print axioms firstRLen10

theorem firstRDrop11 : firstRowAt.drop 327 = firstRTail11 := firstDropStep firstRowAt firstR10 firstRTail11 315 12 firstRDrop10 firstRLen10
#print axioms firstRDrop11

theorem firstRLen11 : firstR11.length = 16 := by decide
#print axioms firstRLen11

theorem firstRDrop12 : firstRowAt.drop 343 = firstRTail12 := firstDropStep firstRowAt firstR11 firstRTail12 327 16 firstRDrop11 firstRLen11
#print axioms firstRDrop12

theorem firstRLen12 : firstR12.length = 25 := by decide
#print axioms firstRLen12

theorem firstRDrop13 : firstRowAt.drop 368 = firstRTail13 := firstDropStep firstRowAt firstR12 firstRTail13 343 25 firstRDrop12 firstRLen12
#print axioms firstRDrop13

theorem firstRLen13 : firstR13.length = 37 := by decide
#print axioms firstRLen13

theorem firstRDrop14 : firstRowAt.drop 405 = firstRTail14 := firstDropStep firstRowAt firstR13 firstRTail14 368 37 firstRDrop13 firstRLen13
#print axioms firstRDrop14

theorem firstRLen14 : firstR14.length = 16 := by decide
#print axioms firstRLen14

theorem firstRDrop15 : firstRowAt.drop 421 = firstRTail15 := firstDropStep firstRowAt firstR14 firstRTail15 405 16 firstRDrop14 firstRLen14
#print axioms firstRDrop15

theorem firstRLen15 : firstR15.length = 8 := by decide
#print axioms firstRLen15

theorem firstRDrop16 : firstRowAt.drop 429 = firstRTail16 := firstDropStep firstRowAt firstR15 firstRTail16 421 8 firstRDrop15 firstRLen15
#print axioms firstRDrop16

theorem firstRLen16 : firstR16.length = 6 := by decide
#print axioms firstRLen16

theorem firstRDrop17 : firstRowAt.drop 435 = firstRTail17 := firstDropStep firstRowAt firstR16 firstRTail17 429 6 firstRDrop16 firstRLen16
#print axioms firstRDrop17

theorem firstRLen17 : firstR17.length = 6 := by decide
#print axioms firstRLen17

theorem firstRDrop18 : firstRowAt.drop 441 = firstRTail18 := firstDropStep firstRowAt firstR17 firstRTail18 435 6 firstRDrop17 firstRLen17
#print axioms firstRDrop18

theorem firstRLen18 : firstR18.length = 10 := by decide
#print axioms firstRLen18

theorem firstRDrop19 : firstRowAt.drop 451 = firstRTail19 := firstDropStep firstRowAt firstR18 firstRTail19 441 10 firstRDrop18 firstRLen18
#print axioms firstRDrop19

theorem firstRLen19 : firstR19.length = 15 := by decide
#print axioms firstRLen19

theorem firstRDrop20 : firstRowAt.drop 466 = firstRTail20 := firstDropStep firstRowAt firstR19 firstRTail20 451 15 firstRDrop19 firstRLen19
#print axioms firstRDrop20

theorem firstRLen20 : firstR20.length = 24 := by decide
#print axioms firstRLen20

theorem firstRDrop21 : firstRowAt.drop 490 = firstRTail21 := firstDropStep firstRowAt firstR20 firstRTail21 466 24 firstRDrop20 firstRLen20
#print axioms firstRDrop21

theorem firstRLen21 : firstR21.length = 9 := by decide
#print axioms firstRLen21

theorem firstRDrop22 : firstRowAt.drop 499 = firstRTail22 := firstDropStep firstRowAt firstR21 firstRTail22 490 9 firstRDrop21 firstRLen21
#print axioms firstRDrop22

theorem firstRLen22 : firstR22.length = 5 := by decide
#print axioms firstRLen22

theorem firstRDrop23 : firstRowAt.drop 504 = firstRTail23 := firstDropStep firstRowAt firstR22 firstRTail23 499 5 firstRDrop22 firstRLen22
#print axioms firstRDrop23

theorem firstRLen23 : firstR23.length = 3 := by decide
#print axioms firstRLen23

theorem firstRDrop24 : firstRowAt.drop 507 = firstRTail24 := firstDropStep firstRowAt firstR23 firstRTail24 504 3 firstRDrop23 firstRLen23
#print axioms firstRDrop24

theorem firstRLen24 : firstR24.length = 4 := by decide
#print axioms firstRLen24

theorem firstRDrop25 : firstRowAt.drop 511 = firstRTail25 := firstDropStep firstRowAt firstR24 firstRTail25 507 4 firstRDrop24 firstRLen24
#print axioms firstRDrop25

theorem firstRLen25 : firstR25.length = 6 := by decide
#print axioms firstRLen25

theorem firstRDrop26 : firstRowAt.drop 517 = firstRTail26 := firstDropStep firstRowAt firstR25 firstRTail26 511 6 firstRDrop25 firstRLen25
#print axioms firstRDrop26

theorem firstRLen26 : firstR26.length = 9 := by decide
#print axioms firstRLen26

theorem firstRDrop27 : firstRowAt.drop 526 = firstRTail27 := firstDropStep firstRowAt firstR26 firstRTail27 517 9 firstRDrop26 firstRLen26
#print axioms firstRDrop27

theorem firstRLen27 : firstR27.length = 15 := by decide
#print axioms firstRLen27

theorem firstRDrop28 : firstRowAt.drop 541 = firstRTail28 := firstDropStep firstRowAt firstR27 firstRTail28 526 15 firstRDrop27 firstRLen27
#print axioms firstRDrop28

theorem firstRLen28 : firstR28.length = 6 := by decide
#print axioms firstRLen28

theorem firstRDrop29 : firstRowAt.drop 547 = firstRTail29 := firstDropStep firstRowAt firstR28 firstRTail29 541 6 firstRDrop28 firstRLen28
#print axioms firstRDrop29

theorem firstRLen29 : firstR29.length = 2 := by decide
#print axioms firstRLen29

theorem firstRDrop30 : firstRowAt.drop 549 = firstRTail30 := firstDropStep firstRowAt firstR29 firstRTail30 547 2 firstRDrop29 firstRLen29
#print axioms firstRDrop30

theorem firstRLen30 : firstR30.length = 1 := by decide
#print axioms firstRLen30

theorem firstRDrop31 : firstRowAt.drop 550 = firstRTail31 := firstDropStep firstRowAt firstR30 firstRTail31 549 1 firstRDrop30 firstRLen30
#print axioms firstRDrop31

theorem firstRLen31 : firstR31.length = 2 := by decide
#print axioms firstRLen31

theorem firstRDrop32 : firstRowAt.drop 552 = firstRTail32 := firstDropStep firstRowAt firstR31 firstRTail32 550 2 firstRDrop31 firstRLen31
#print axioms firstRDrop32

theorem firstRLen32 : firstR32.length = 4 := by decide
#print axioms firstRLen32

theorem firstRDrop33 : firstRowAt.drop 556 = firstRTail33 := firstDropStep firstRowAt firstR32 firstRTail33 552 4 firstRDrop32 firstRLen32
#print axioms firstRDrop33

theorem firstRLen33 : firstR33.length = 6 := by decide
#print axioms firstRLen33

theorem firstRDrop34 : firstRowAt.drop 562 = firstRTail34 := firstDropStep firstRowAt firstR33 firstRTail34 556 6 firstRDrop33 firstRLen33
#print axioms firstRDrop34

theorem firstRLen34 : firstR34.length = 10 := by decide
#print axioms firstRLen34

theorem firstRDrop35 : firstRowAt.drop 572 = firstRTail35 := firstDropStep firstRowAt firstR34 firstRTail35 562 10 firstRDrop34 firstRLen34
#print axioms firstRDrop35

theorem firstRLen35 : firstR35.length = 4 := by decide
#print axioms firstRLen35

theorem firstRDrop36 : firstRowAt.drop 576 = firstRTail36 := firstDropStep firstRowAt firstR35 firstRTail36 572 4 firstRDrop35 firstRLen35
#print axioms firstRDrop36

theorem firstRLen36 : firstR36.length = 1 := by decide
#print axioms firstRLen36

theorem firstRDrop37 : firstRowAt.drop 577 = firstRTail37 := firstDropStep firstRowAt firstR36 firstRTail37 576 1 firstRDrop36 firstRLen36
#print axioms firstRDrop37

theorem firstRLen37 : firstR37.length = 0 := by decide
#print axioms firstRLen37

theorem firstRDrop38 : firstRowAt.drop 577 = firstRTail38 := firstDropStep firstRowAt firstR37 firstRTail38 577 0 firstRDrop37 firstRLen37
#print axioms firstRDrop38

theorem firstRLen38 : firstR38.length = 1 := by decide
#print axioms firstRLen38

theorem firstRDrop39 : firstRowAt.drop 578 = firstRTail39 := firstDropStep firstRowAt firstR38 firstRTail39 577 1 firstRDrop38 firstRLen38
#print axioms firstRDrop39

theorem firstRLen39 : firstR39.length = 2 := by decide
#print axioms firstRLen39

theorem firstRDrop40 : firstRowAt.drop 580 = firstRTail40 := firstDropStep firstRowAt firstR39 firstRTail40 578 2 firstRDrop39 firstRLen39
#print axioms firstRDrop40

theorem firstRLen40 : firstR40.length = 4 := by decide
#print axioms firstRLen40

theorem firstRDrop41 : firstRowAt.drop 584 = firstRTail41 := firstDropStep firstRowAt firstR40 firstRTail41 580 4 firstRDrop40 firstRLen40
#print axioms firstRDrop41

theorem firstRLen41 : firstR41.length = 6 := by decide
#print axioms firstRLen41

theorem firstRDrop42 : firstRowAt.drop 590 = firstRTail42 := firstDropStep firstRowAt firstR41 firstRTail42 584 6 firstRDrop41 firstRLen41
#print axioms firstRDrop42

theorem firstRLen42 : firstR42.length = 2 := by decide
#print axioms firstRLen42

theorem firstRDrop43 : firstRowAt.drop 592 = firstRTail43 := firstDropStep firstRowAt firstR42 firstRTail43 590 2 firstRDrop42 firstRLen42
#print axioms firstRDrop43

theorem firstRLen43 : firstR43.length = 0 := by decide
#print axioms firstRLen43

theorem firstRDrop44 : firstRowAt.drop 592 = firstRTail44 := firstDropStep firstRowAt firstR43 firstRTail44 592 0 firstRDrop43 firstRLen43
#print axioms firstRDrop44

theorem firstRLen44 : firstR44.length = 0 := by decide
#print axioms firstRLen44

theorem firstRDrop45 : firstRowAt.drop 592 = firstRTail45 := firstDropStep firstRowAt firstR44 firstRTail45 592 0 firstRDrop44 firstRLen44
#print axioms firstRDrop45

theorem firstRLen45 : firstR45.length = 0 := by decide
#print axioms firstRLen45

theorem firstRDrop46 : firstRowAt.drop 592 = firstRTail46 := firstDropStep firstRowAt firstR45 firstRTail46 592 0 firstRDrop45 firstRLen45
#print axioms firstRDrop46

theorem firstRLen46 : firstR46.length = 1 := by decide
#print axioms firstRLen46

theorem firstRDrop47 : firstRowAt.drop 593 = firstRTail47 := firstDropStep firstRowAt firstR46 firstRTail47 592 1 firstRDrop46 firstRLen46
#print axioms firstRDrop47

theorem firstRLen47 : firstR47.length = 2 := by decide
#print axioms firstRLen47

theorem firstRDrop48 : firstRowAt.drop 595 = firstRTail48 := firstDropStep firstRowAt firstR47 firstRTail48 593 2 firstRDrop47 firstRLen47
#print axioms firstRDrop48

theorem firstRLen48 : firstR48.length = 4 := by decide
#print axioms firstRLen48

theorem firstRDrop49 : firstRowAt.drop 599 = firstRTail49 := firstDropStep firstRowAt firstR48 firstRTail49 595 4 firstRDrop48 firstRLen48
#print axioms firstRDrop49

theorem firstRLen49 : firstR49.length = 1 := by decide
#print axioms firstRLen49

theorem firstRDrop50 : firstRowAt.drop 600 = firstRTail50 := firstDropStep firstRowAt firstR49 firstRTail50 599 1 firstRDrop49 firstRLen49
#print axioms firstRDrop50

theorem firstRLen50 : firstR50.length = 0 := by decide
#print axioms firstRLen50

theorem firstRDrop51 : firstRowAt.drop 600 = firstRTail51 := firstDropStep firstRowAt firstR50 firstRTail51 600 0 firstRDrop50 firstRLen50
#print axioms firstRDrop51

theorem firstRLen51 : firstR51.length = 0 := by decide
#print axioms firstRLen51

theorem firstRDrop52 : firstRowAt.drop 600 = firstRTail52 := firstDropStep firstRowAt firstR51 firstRTail52 600 0 firstRDrop51 firstRLen51
#print axioms firstRDrop52

theorem firstRLen52 : firstR52.length = 0 := by decide
#print axioms firstRLen52

theorem firstRDrop53 : firstRowAt.drop 600 = firstRTail53 := firstDropStep firstRowAt firstR52 firstRTail53 600 0 firstRDrop52 firstRLen52
#print axioms firstRDrop53

theorem firstRLen53 : firstR53.length = 0 := by decide
#print axioms firstRLen53

theorem firstRDrop54 : firstRowAt.drop 600 = firstRTail54 := firstDropStep firstRowAt firstR53 firstRTail54 600 0 firstRDrop53 firstRLen53
#print axioms firstRDrop54

theorem firstRLen54 : firstR54.length = 1 := by decide
#print axioms firstRLen54

theorem firstRDrop55 : firstRowAt.drop 601 = firstRTail55 := firstDropStep firstRowAt firstR54 firstRTail55 600 1 firstRDrop54 firstRLen54
#print axioms firstRDrop55

theorem firstRLen55 : firstR55.length = 2 := by decide
#print axioms firstRLen55

theorem firstRDrop56 : firstRowAt.drop 603 = firstRTail56 := firstDropStep firstRowAt firstR55 firstRTail56 601 2 firstRDrop55 firstRLen55
#print axioms firstRDrop56

theorem firstRLen56 : firstR56.length = 0 := by decide
#print axioms firstRLen56

theorem firstRDrop57 : firstRowAt.drop 603 = firstRTail57 := firstDropStep firstRowAt firstR56 firstRTail57 603 0 firstRDrop56 firstRLen56
#print axioms firstRDrop57

theorem firstRLen57 : firstR57.length = 0 := by decide
#print axioms firstRLen57

theorem firstRDrop58 : firstRowAt.drop 603 = firstRTail58 := firstDropStep firstRowAt firstR57 firstRTail58 603 0 firstRDrop57 firstRLen57
#print axioms firstRDrop58

theorem firstRLen58 : firstR58.length = 0 := by decide
#print axioms firstRLen58

theorem firstRDrop59 : firstRowAt.drop 603 = firstRTail59 := firstDropStep firstRowAt firstR58 firstRTail59 603 0 firstRDrop58 firstRLen58
#print axioms firstRDrop59

theorem firstRLen59 : firstR59.length = 0 := by decide
#print axioms firstRLen59

theorem firstRDrop60 : firstRowAt.drop 603 = firstRTail60 := firstDropStep firstRowAt firstR59 firstRTail60 603 0 firstRDrop59 firstRLen59
#print axioms firstRDrop60

theorem firstRLen60 : firstR60.length = 0 := by decide
#print axioms firstRLen60

theorem firstRDrop61 : firstRowAt.drop 603 = firstRTail61 := firstDropStep firstRowAt firstR60 firstRTail61 603 0 firstRDrop60 firstRLen60
#print axioms firstRDrop61

theorem firstRLen61 : firstR61.length = 0 := by decide
#print axioms firstRLen61

theorem firstRDrop62 : firstRowAt.drop 603 = firstRTail62 := firstDropStep firstRowAt firstR61 firstRTail62 603 0 firstRDrop61 firstRLen61
#print axioms firstRDrop62

theorem firstRLen62 : firstR62.length = 1 := by decide
#print axioms firstRLen62

theorem firstRDrop63 : firstRowAt.drop 604 = firstRTail63 := firstDropStep firstRowAt firstR62 firstRTail63 603 1 firstRDrop62 firstRLen62
#print axioms firstRDrop63

theorem firstRLen63 : firstR63.length = 49 := by decide
#print axioms firstRLen63

theorem firstRDrop64 : firstRowAt.drop 653 = firstRTail64 := firstDropStep firstRowAt firstR63 firstRTail64 604 49 firstRDrop63 firstRLen63
#print axioms firstRDrop64

theorem firstRLen64 : firstR64.length = 28 := by decide
#print axioms firstRLen64

theorem firstRDrop65 : firstRowAt.drop 681 = firstRTail65 := firstDropStep firstRowAt firstR64 firstRTail65 653 28 firstRDrop64 firstRLen64
#print axioms firstRDrop65

theorem firstRLen65 : firstR65.length = 22 := by decide
#print axioms firstRLen65

theorem firstRDrop66 : firstRowAt.drop 703 = firstRTail66 := firstDropStep firstRowAt firstR65 firstRTail66 681 22 firstRDrop65 firstRLen65
#print axioms firstRDrop66

theorem firstRLen66 : firstR66.length = 22 := by decide
#print axioms firstRLen66

theorem firstRDrop67 : firstRowAt.drop 725 = firstRTail67 := firstDropStep firstRowAt firstR66 firstRTail67 703 22 firstRDrop66 firstRLen66
#print axioms firstRDrop67

theorem firstRLen67 : firstR67.length = 31 := by decide
#print axioms firstRLen67

theorem firstRDrop68 : firstRowAt.drop 756 = firstRTail68 := firstDropStep firstRowAt firstR67 firstRTail68 725 31 firstRDrop67 firstRLen67
#print axioms firstRDrop68

theorem firstRLen68 : firstR68.length = 44 := by decide
#print axioms firstRLen68

theorem firstRDrop69 : firstRowAt.drop 800 = firstRTail69 := firstDropStep firstRowAt firstR68 firstRTail69 756 44 firstRDrop68 firstRLen68
#print axioms firstRDrop69

theorem firstRLen69 : firstR69.length = 66 := by decide
#print axioms firstRLen69

theorem firstRDrop70 : firstRowAt.drop 866 = firstRTail70 := firstDropStep firstRowAt firstR69 firstRTail70 800 66 firstRDrop69 firstRLen69
#print axioms firstRDrop70

theorem firstRLen70 : firstR70.length = 27 := by decide
#print axioms firstRLen70

theorem firstRDrop71 : firstRowAt.drop 893 = firstRTail71 := firstDropStep firstRowAt firstR70 firstRTail71 866 27 firstRDrop70 firstRLen70
#print axioms firstRDrop71

theorem firstRLen71 : firstR71.length = 15 := by decide
#print axioms firstRLen71

theorem firstRDrop72 : firstRowAt.drop 908 = firstRTail72 := firstDropStep firstRowAt firstR71 firstRTail72 893 15 firstRDrop71 firstRLen71
#print axioms firstRDrop72

theorem firstRLen72 : firstR72.length = 11 := by decide
#print axioms firstRLen72

theorem firstRDrop73 : firstRowAt.drop 919 = firstRTail73 := firstDropStep firstRowAt firstR72 firstRTail73 908 11 firstRDrop72 firstRLen72
#print axioms firstRDrop73

theorem firstRLen73 : firstR73.length = 12 := by decide
#print axioms firstRLen73

theorem firstRDrop74 : firstRowAt.drop 931 = firstRTail74 := firstDropStep firstRowAt firstR73 firstRTail74 919 12 firstRDrop73 firstRLen73
#print axioms firstRDrop74

theorem firstRLen74 : firstR74.length = 16 := by decide
#print axioms firstRLen74

theorem firstRDrop75 : firstRowAt.drop 947 = firstRTail75 := firstDropStep firstRowAt firstR74 firstRTail75 931 16 firstRDrop74 firstRLen74
#print axioms firstRDrop75

theorem firstRLen75 : firstR75.length = 25 := by decide
#print axioms firstRLen75

theorem firstRDrop76 : firstRowAt.drop 972 = firstRTail76 := firstDropStep firstRowAt firstR75 firstRTail76 947 25 firstRDrop75 firstRLen75
#print axioms firstRDrop76

theorem firstRLen76 : firstR76.length = 37 := by decide
#print axioms firstRLen76

theorem firstRDrop77 : firstRowAt.drop 1009 = firstRTail77 := firstDropStep firstRowAt firstR76 firstRTail77 972 37 firstRDrop76 firstRLen76
#print axioms firstRDrop77

theorem firstRLen77 : firstR77.length = 16 := by decide
#print axioms firstRLen77

theorem firstRDrop78 : firstRowAt.drop 1025 = firstRTail78 := firstDropStep firstRowAt firstR77 firstRTail78 1009 16 firstRDrop77 firstRLen77
#print axioms firstRDrop78

theorem firstRLen78 : firstR78.length = 8 := by decide
#print axioms firstRLen78

theorem firstRDrop79 : firstRowAt.drop 1033 = firstRTail79 := firstDropStep firstRowAt firstR78 firstRTail79 1025 8 firstRDrop78 firstRLen78
#print axioms firstRDrop79

theorem firstRLen79 : firstR79.length = 6 := by decide
#print axioms firstRLen79

theorem firstRDrop80 : firstRowAt.drop 1039 = firstRTail80 := firstDropStep firstRowAt firstR79 firstRTail80 1033 6 firstRDrop79 firstRLen79
#print axioms firstRDrop80

theorem firstRLen80 : firstR80.length = 6 := by decide
#print axioms firstRLen80

theorem firstRDrop81 : firstRowAt.drop 1045 = firstRTail81 := firstDropStep firstRowAt firstR80 firstRTail81 1039 6 firstRDrop80 firstRLen80
#print axioms firstRDrop81

theorem firstRLen81 : firstR81.length = 10 := by decide
#print axioms firstRLen81

theorem firstRDrop82 : firstRowAt.drop 1055 = firstRTail82 := firstDropStep firstRowAt firstR81 firstRTail82 1045 10 firstRDrop81 firstRLen81
#print axioms firstRDrop82

theorem firstRLen82 : firstR82.length = 15 := by decide
#print axioms firstRLen82

theorem firstRDrop83 : firstRowAt.drop 1070 = firstRTail83 := firstDropStep firstRowAt firstR82 firstRTail83 1055 15 firstRDrop82 firstRLen82
#print axioms firstRDrop83

theorem firstRLen83 : firstR83.length = 24 := by decide
#print axioms firstRLen83

theorem firstRDrop84 : firstRowAt.drop 1094 = firstRTail84 := firstDropStep firstRowAt firstR83 firstRTail84 1070 24 firstRDrop83 firstRLen83
#print axioms firstRDrop84

theorem firstRLen84 : firstR84.length = 9 := by decide
#print axioms firstRLen84

theorem firstRDrop85 : firstRowAt.drop 1103 = firstRTail85 := firstDropStep firstRowAt firstR84 firstRTail85 1094 9 firstRDrop84 firstRLen84
#print axioms firstRDrop85

theorem firstRLen85 : firstR85.length = 5 := by decide
#print axioms firstRLen85

theorem firstRDrop86 : firstRowAt.drop 1108 = firstRTail86 := firstDropStep firstRowAt firstR85 firstRTail86 1103 5 firstRDrop85 firstRLen85
#print axioms firstRDrop86

theorem firstRLen86 : firstR86.length = 3 := by decide
#print axioms firstRLen86

theorem firstRDrop87 : firstRowAt.drop 1111 = firstRTail87 := firstDropStep firstRowAt firstR86 firstRTail87 1108 3 firstRDrop86 firstRLen86
#print axioms firstRDrop87

theorem firstRLen87 : firstR87.length = 4 := by decide
#print axioms firstRLen87

theorem firstRDrop88 : firstRowAt.drop 1115 = firstRTail88 := firstDropStep firstRowAt firstR87 firstRTail88 1111 4 firstRDrop87 firstRLen87
#print axioms firstRDrop88

theorem firstRLen88 : firstR88.length = 6 := by decide
#print axioms firstRLen88

theorem firstRDrop89 : firstRowAt.drop 1121 = firstRTail89 := firstDropStep firstRowAt firstR88 firstRTail89 1115 6 firstRDrop88 firstRLen88
#print axioms firstRDrop89

theorem firstRLen89 : firstR89.length = 9 := by decide
#print axioms firstRLen89

theorem firstRDrop90 : firstRowAt.drop 1130 = firstRTail90 := firstDropStep firstRowAt firstR89 firstRTail90 1121 9 firstRDrop89 firstRLen89
#print axioms firstRDrop90

theorem firstRLen90 : firstR90.length = 15 := by decide
#print axioms firstRLen90

theorem firstRDrop91 : firstRowAt.drop 1145 = firstRTail91 := firstDropStep firstRowAt firstR90 firstRTail91 1130 15 firstRDrop90 firstRLen90
#print axioms firstRDrop91

theorem firstRLen91 : firstR91.length = 6 := by decide
#print axioms firstRLen91

theorem firstRDrop92 : firstRowAt.drop 1151 = firstRTail92 := firstDropStep firstRowAt firstR91 firstRTail92 1145 6 firstRDrop91 firstRLen91
#print axioms firstRDrop92

theorem firstRLen92 : firstR92.length = 2 := by decide
#print axioms firstRLen92

theorem firstRDrop93 : firstRowAt.drop 1153 = firstRTail93 := firstDropStep firstRowAt firstR92 firstRTail93 1151 2 firstRDrop92 firstRLen92
#print axioms firstRDrop93

theorem firstRLen93 : firstR93.length = 1 := by decide
#print axioms firstRLen93

theorem firstRDrop94 : firstRowAt.drop 1154 = firstRTail94 := firstDropStep firstRowAt firstR93 firstRTail94 1153 1 firstRDrop93 firstRLen93
#print axioms firstRDrop94

theorem firstRLen94 : firstR94.length = 2 := by decide
#print axioms firstRLen94

theorem firstRDrop95 : firstRowAt.drop 1156 = firstRTail95 := firstDropStep firstRowAt firstR94 firstRTail95 1154 2 firstRDrop94 firstRLen94
#print axioms firstRDrop95

theorem firstRLen95 : firstR95.length = 4 := by decide
#print axioms firstRLen95

theorem firstRDrop96 : firstRowAt.drop 1160 = firstRTail96 := firstDropStep firstRowAt firstR95 firstRTail96 1156 4 firstRDrop95 firstRLen95
#print axioms firstRDrop96

theorem firstRLen96 : firstR96.length = 6 := by decide
#print axioms firstRLen96

theorem firstRDrop97 : firstRowAt.drop 1166 = firstRTail97 := firstDropStep firstRowAt firstR96 firstRTail97 1160 6 firstRDrop96 firstRLen96
#print axioms firstRDrop97

theorem firstRLen97 : firstR97.length = 10 := by decide
#print axioms firstRLen97

theorem firstRDrop98 : firstRowAt.drop 1176 = firstRTail98 := firstDropStep firstRowAt firstR97 firstRTail98 1166 10 firstRDrop97 firstRLen97
#print axioms firstRDrop98

theorem firstRLen98 : firstR98.length = 4 := by decide
#print axioms firstRLen98

theorem firstRDrop99 : firstRowAt.drop 1180 = firstRTail99 := firstDropStep firstRowAt firstR98 firstRTail99 1176 4 firstRDrop98 firstRLen98
#print axioms firstRDrop99

theorem firstRLen99 : firstR99.length = 1 := by decide
#print axioms firstRLen99

theorem firstRDrop100 : firstRowAt.drop 1181 = firstRTail100 := firstDropStep firstRowAt firstR99 firstRTail100 1180 1 firstRDrop99 firstRLen99
#print axioms firstRDrop100

theorem firstRLen100 : firstR100.length = 0 := by decide
#print axioms firstRLen100

theorem firstRDrop101 : firstRowAt.drop 1181 = firstRTail101 := firstDropStep firstRowAt firstR100 firstRTail101 1181 0 firstRDrop100 firstRLen100
#print axioms firstRDrop101

theorem firstRLen101 : firstR101.length = 1 := by decide
#print axioms firstRLen101

theorem firstRDrop102 : firstRowAt.drop 1182 = firstRTail102 := firstDropStep firstRowAt firstR101 firstRTail102 1181 1 firstRDrop101 firstRLen101
#print axioms firstRDrop102

theorem firstRLen102 : firstR102.length = 2 := by decide
#print axioms firstRLen102

theorem firstRDrop103 : firstRowAt.drop 1184 = firstRTail103 := firstDropStep firstRowAt firstR102 firstRTail103 1182 2 firstRDrop102 firstRLen102
#print axioms firstRDrop103

theorem firstRLen103 : firstR103.length = 4 := by decide
#print axioms firstRLen103

theorem firstRDrop104 : firstRowAt.drop 1188 = firstRTail104 := firstDropStep firstRowAt firstR103 firstRTail104 1184 4 firstRDrop103 firstRLen103
#print axioms firstRDrop104

theorem firstRLen104 : firstR104.length = 6 := by decide
#print axioms firstRLen104

theorem firstRDrop105 : firstRowAt.drop 1194 = firstRTail105 := firstDropStep firstRowAt firstR104 firstRTail105 1188 6 firstRDrop104 firstRLen104
#print axioms firstRDrop105

theorem firstRLen105 : firstR105.length = 2 := by decide
#print axioms firstRLen105

theorem firstRDrop106 : firstRowAt.drop 1196 = firstRTail106 := firstDropStep firstRowAt firstR105 firstRTail106 1194 2 firstRDrop105 firstRLen105
#print axioms firstRDrop106

theorem firstRLen106 : firstR106.length = 0 := by decide
#print axioms firstRLen106

theorem firstRDrop107 : firstRowAt.drop 1196 = firstRTail107 := firstDropStep firstRowAt firstR106 firstRTail107 1196 0 firstRDrop106 firstRLen106
#print axioms firstRDrop107

theorem firstRLen107 : firstR107.length = 0 := by decide
#print axioms firstRLen107

theorem firstRDrop108 : firstRowAt.drop 1196 = firstRTail108 := firstDropStep firstRowAt firstR107 firstRTail108 1196 0 firstRDrop107 firstRLen107
#print axioms firstRDrop108

theorem firstRLen108 : firstR108.length = 0 := by decide
#print axioms firstRLen108

theorem firstRDrop109 : firstRowAt.drop 1196 = firstRTail109 := firstDropStep firstRowAt firstR108 firstRTail109 1196 0 firstRDrop108 firstRLen108
#print axioms firstRDrop109

theorem firstRLen109 : firstR109.length = 1 := by decide
#print axioms firstRLen109

theorem firstRDrop110 : firstRowAt.drop 1197 = firstRTail110 := firstDropStep firstRowAt firstR109 firstRTail110 1196 1 firstRDrop109 firstRLen109
#print axioms firstRDrop110

theorem firstRLen110 : firstR110.length = 2 := by decide
#print axioms firstRLen110

theorem firstRDrop111 : firstRowAt.drop 1199 = firstRTail111 := firstDropStep firstRowAt firstR110 firstRTail111 1197 2 firstRDrop110 firstRLen110
#print axioms firstRDrop111

theorem firstRLen111 : firstR111.length = 4 := by decide
#print axioms firstRLen111

theorem firstRDrop112 : firstRowAt.drop 1203 = firstRTail112 := firstDropStep firstRowAt firstR111 firstRTail112 1199 4 firstRDrop111 firstRLen111
#print axioms firstRDrop112

theorem firstRLen112 : firstR112.length = 1 := by decide
#print axioms firstRLen112

theorem firstRDrop113 : firstRowAt.drop 1204 = firstRTail113 := firstDropStep firstRowAt firstR112 firstRTail113 1203 1 firstRDrop112 firstRLen112
#print axioms firstRDrop113

theorem firstRLen113 : firstR113.length = 0 := by decide
#print axioms firstRLen113

theorem firstRDrop114 : firstRowAt.drop 1204 = firstRTail114 := firstDropStep firstRowAt firstR113 firstRTail114 1204 0 firstRDrop113 firstRLen113
#print axioms firstRDrop114

theorem firstRLen114 : firstR114.length = 0 := by decide
#print axioms firstRLen114

theorem firstRDrop115 : firstRowAt.drop 1204 = firstRTail115 := firstDropStep firstRowAt firstR114 firstRTail115 1204 0 firstRDrop114 firstRLen114
#print axioms firstRDrop115

theorem firstRLen115 : firstR115.length = 0 := by decide
#print axioms firstRLen115

theorem firstRDrop116 : firstRowAt.drop 1204 = firstRTail116 := firstDropStep firstRowAt firstR115 firstRTail116 1204 0 firstRDrop115 firstRLen115
#print axioms firstRDrop116

theorem firstRLen116 : firstR116.length = 0 := by decide
#print axioms firstRLen116

theorem firstRDrop117 : firstRowAt.drop 1204 = firstRTail117 := firstDropStep firstRowAt firstR116 firstRTail117 1204 0 firstRDrop116 firstRLen116
#print axioms firstRDrop117

theorem firstRLen117 : firstR117.length = 1 := by decide
#print axioms firstRLen117

theorem firstRDrop118 : firstRowAt.drop 1205 = firstRTail118 := firstDropStep firstRowAt firstR117 firstRTail118 1204 1 firstRDrop117 firstRLen117
#print axioms firstRDrop118

theorem firstRLen118 : firstR118.length = 2 := by decide
#print axioms firstRLen118

theorem firstRDrop119 : firstRowAt.drop 1207 = firstRTail119 := firstDropStep firstRowAt firstR118 firstRTail119 1205 2 firstRDrop118 firstRLen118
#print axioms firstRDrop119

theorem firstRLen119 : firstR119.length = 0 := by decide
#print axioms firstRLen119

theorem firstRDrop120 : firstRowAt.drop 1207 = firstRTail120 := firstDropStep firstRowAt firstR119 firstRTail120 1207 0 firstRDrop119 firstRLen119
#print axioms firstRDrop120

theorem firstRLen120 : firstR120.length = 0 := by decide
#print axioms firstRLen120

theorem firstRDrop121 : firstRowAt.drop 1207 = firstRTail121 := firstDropStep firstRowAt firstR120 firstRTail121 1207 0 firstRDrop120 firstRLen120
#print axioms firstRDrop121

theorem firstRLen121 : firstR121.length = 0 := by decide
#print axioms firstRLen121

theorem firstRDrop122 : firstRowAt.drop 1207 = firstRTail122 := firstDropStep firstRowAt firstR121 firstRTail122 1207 0 firstRDrop121 firstRLen121
#print axioms firstRDrop122

theorem firstRLen122 : firstR122.length = 0 := by decide
#print axioms firstRLen122

theorem firstRDrop123 : firstRowAt.drop 1207 = firstRTail123 := firstDropStep firstRowAt firstR122 firstRTail123 1207 0 firstRDrop122 firstRLen122
#print axioms firstRDrop123

theorem firstRLen123 : firstR123.length = 0 := by decide
#print axioms firstRLen123

theorem firstRDrop124 : firstRowAt.drop 1207 = firstRTail124 := firstDropStep firstRowAt firstR123 firstRTail124 1207 0 firstRDrop123 firstRLen123
#print axioms firstRDrop124

theorem firstRLen124 : firstR124.length = 0 := by decide
#print axioms firstRLen124

theorem firstRDrop125 : firstRowAt.drop 1207 = firstRTail125 := firstDropStep firstRowAt firstR124 firstRTail125 1207 0 firstRDrop124 firstRLen124
#print axioms firstRDrop125

theorem firstRLen125 : firstR125.length = 1 := by decide
#print axioms firstRLen125

theorem firstRDrop126 : firstRowAt.drop 1208 = firstRTail126 := firstDropStep firstRowAt firstR125 firstRTail126 1207 1 firstRDrop125 firstRLen125
#print axioms firstRDrop126

theorem firstBPartDrop0 : firstBTable.drop 0 = firstBPartTail0 := rfl
#print axioms firstBPartDrop0

theorem firstBPartLen0 : firstBPart0.length = 28 := by decide
#print axioms firstBPartLen0

theorem firstBPartDrop1 : firstBTable.drop 28 = firstBPartTail1 := firstDropStep firstBTable firstBPart0 firstBPartTail1 0 28 firstBPartDrop0 firstBPartLen0
#print axioms firstBPartDrop1

theorem firstBPartLen1 : firstBPart1.length = 28 := by decide
#print axioms firstBPartLen1

theorem firstBPartDrop2 : firstBTable.drop 56 = firstBPartTail2 := firstDropStep firstBTable firstBPart1 firstBPartTail2 28 28 firstBPartDrop1 firstBPartLen1
#print axioms firstBPartDrop2

theorem firstBPartLen2 : firstBPart2.length = 28 := by decide
#print axioms firstBPartLen2

theorem firstBPartDrop3 : firstBTable.drop 84 = firstBPartTail3 := firstDropStep firstBTable firstBPart2 firstBPartTail3 56 28 firstBPartDrop2 firstBPartLen2
#print axioms firstBPartDrop3

theorem firstBPartLen3 : firstBPart3.length = 28 := by decide
#print axioms firstBPartLen3

theorem firstBPartDrop4 : firstBTable.drop 112 = firstBPartTail4 := firstDropStep firstBTable firstBPart3 firstBPartTail4 84 28 firstBPartDrop3 firstBPartLen3
#print axioms firstBPartDrop4

theorem firstBPartLen4 : firstBPart4.length = 28 := by decide
#print axioms firstBPartLen4

theorem firstBPartDrop5 : firstBTable.drop 140 = firstBPartTail5 := firstDropStep firstBTable firstBPart4 firstBPartTail5 112 28 firstBPartDrop4 firstBPartLen4
#print axioms firstBPartDrop5

theorem firstBPartLen5 : firstBPart5.length = 28 := by decide
#print axioms firstBPartLen5

theorem firstBPartDrop6 : firstBTable.drop 168 = firstBPartTail6 := firstDropStep firstBTable firstBPart5 firstBPartTail6 140 28 firstBPartDrop5 firstBPartLen5
#print axioms firstBPartDrop6

theorem firstBPartLen6 : firstBPart6.length = 28 := by decide
#print axioms firstBPartLen6

theorem firstBPartDrop7 : firstBTable.drop 196 = firstBPartTail7 := firstDropStep firstBTable firstBPart6 firstBPartTail7 168 28 firstBPartDrop6 firstBPartLen6
#print axioms firstBPartDrop7

theorem firstBPartLen7 : firstBPart7.length = 24 := by decide
#print axioms firstBPartLen7

theorem firstBPartDrop8 : firstBTable.drop 220 = firstBPartTail8 := firstDropStep firstBTable firstBPart7 firstBPartTail8 196 24 firstBPartDrop7 firstBPartLen7
#print axioms firstBPartDrop8

end Conjectures.Erdos.P931.FourThree
