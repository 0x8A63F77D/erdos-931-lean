module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortCore

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2RDrop0 : case2RowAt.drop 0 = case2RTail0 := rfl
#print axioms case2RDrop0

theorem case2RLen0 : case2R0.length = 55 := by decide
#print axioms case2RLen0

theorem case2RDrop1 : case2RowAt.drop 55 = case2RTail1 := case2DropStep case2RowAt case2R0 case2RTail1 0 55 case2RDrop0 case2RLen0
#print axioms case2RDrop1

theorem case2RLen1 : case2R1.length = 31 := by decide
#print axioms case2RLen1

theorem case2RDrop2 : case2RowAt.drop 86 = case2RTail2 := case2DropStep case2RowAt case2R1 case2RTail2 55 31 case2RDrop1 case2RLen1
#print axioms case2RDrop2

theorem case2RLen2 : case2R2.length = 22 := by decide
#print axioms case2RLen2

theorem case2RDrop3 : case2RowAt.drop 108 = case2RTail3 := case2DropStep case2RowAt case2R2 case2RTail3 86 22 case2RDrop2 case2RLen2
#print axioms case2RDrop3

theorem case2RLen3 : case2R3.length = 20 := by decide
#print axioms case2RLen3

theorem case2RDrop4 : case2RowAt.drop 128 = case2RTail4 := case2DropStep case2RowAt case2R3 case2RTail4 108 20 case2RDrop3 case2RLen3
#print axioms case2RDrop4

theorem case2RLen4 : case2R4.length = 25 := by decide
#print axioms case2RLen4

theorem case2RDrop5 : case2RowAt.drop 153 = case2RTail5 := case2DropStep case2RowAt case2R4 case2RTail5 128 25 case2RDrop4 case2RLen4
#print axioms case2RDrop5

theorem case2RLen5 : case2R5.length = 35 := by decide
#print axioms case2RLen5

theorem case2RDrop6 : case2RowAt.drop 188 = case2RTail6 := case2DropStep case2RowAt case2R5 case2RTail6 153 35 case2RDrop5 case2RLen5
#print axioms case2RDrop6

theorem case2RLen6 : case2R6.length = 51 := by decide
#print axioms case2RLen6

theorem case2RDrop7 : case2RowAt.drop 239 = case2RTail7 := case2DropStep case2RowAt case2R6 case2RTail7 188 51 case2RDrop6 case2RLen6
#print axioms case2RDrop7

theorem case2RLen7 : case2R7.length = 34 := by decide
#print axioms case2RLen7

theorem case2RDrop8 : case2RowAt.drop 273 = case2RTail8 := case2DropStep case2RowAt case2R7 case2RTail8 239 34 case2RDrop7 case2RLen7
#print axioms case2RDrop8

theorem case2RLen8 : case2R8.length = 18 := by decide
#print axioms case2RLen8

theorem case2RDrop9 : case2RowAt.drop 291 = case2RTail9 := case2DropStep case2RowAt case2R8 case2RTail9 273 18 case2RDrop8 case2RLen8
#print axioms case2RDrop9

theorem case2RLen9 : case2R9.length = 12 := by decide
#print axioms case2RLen9

theorem case2RDrop10 : case2RowAt.drop 303 = case2RTail10 := case2DropStep case2RowAt case2R9 case2RTail10 291 12 case2RDrop9 case2RLen9
#print axioms case2RDrop10

theorem case2RLen10 : case2R10.length = 12 := by decide
#print axioms case2RLen10

theorem case2RDrop11 : case2RowAt.drop 315 = case2RTail11 := case2DropStep case2RowAt case2R10 case2RTail11 303 12 case2RDrop10 case2RLen10
#print axioms case2RDrop11

theorem case2RLen11 : case2R11.length = 14 := by decide
#print axioms case2RLen11

theorem case2RDrop12 : case2RowAt.drop 329 = case2RTail12 := case2DropStep case2RowAt case2R11 case2RTail12 315 14 case2RDrop11 case2RLen11
#print axioms case2RDrop12

theorem case2RLen12 : case2R12.length = 22 := by decide
#print axioms case2RLen12

theorem case2RDrop13 : case2RowAt.drop 351 = case2RTail13 := case2DropStep case2RowAt case2R12 case2RTail13 329 22 case2RDrop12 case2RLen12
#print axioms case2RDrop13

theorem case2RLen13 : case2R13.length = 32 := by decide
#print axioms case2RLen13

theorem case2RDrop14 : case2RowAt.drop 383 = case2RTail14 := case2DropStep case2RowAt case2R13 case2RTail14 351 32 case2RDrop13 case2RLen13
#print axioms case2RDrop14

theorem case2RLen14 : case2R14.length = 23 := by decide
#print axioms case2RLen14

theorem case2RDrop15 : case2RowAt.drop 406 = case2RTail15 := case2DropStep case2RowAt case2R14 case2RTail15 383 23 case2RDrop14 case2RLen14
#print axioms case2RDrop15

theorem case2RLen15 : case2R15.length = 11 := by decide
#print axioms case2RLen15

theorem case2RDrop16 : case2RowAt.drop 417 = case2RTail16 := case2DropStep case2RowAt case2R15 case2RTail16 406 11 case2RDrop15 case2RLen15
#print axioms case2RDrop16

theorem case2RLen16 : case2R16.length = 8 := by decide
#print axioms case2RLen16

theorem case2RDrop17 : case2RowAt.drop 425 = case2RTail17 := case2DropStep case2RowAt case2R16 case2RTail17 417 8 case2RDrop16 case2RLen16
#print axioms case2RDrop17

theorem case2RLen17 : case2R17.length = 7 := by decide
#print axioms case2RLen17

theorem case2RDrop18 : case2RowAt.drop 432 = case2RTail18 := case2DropStep case2RowAt case2R17 case2RTail18 425 7 case2RDrop17 case2RLen17
#print axioms case2RDrop18

theorem case2RLen18 : case2R18.length = 9 := by decide
#print axioms case2RLen18

theorem case2RDrop19 : case2RowAt.drop 441 = case2RTail19 := case2DropStep case2RowAt case2R18 case2RTail19 432 9 case2RDrop18 case2RLen18
#print axioms case2RDrop19

theorem case2RLen19 : case2R19.length = 14 := by decide
#print axioms case2RLen19

theorem case2RDrop20 : case2RowAt.drop 455 = case2RTail20 := case2DropStep case2RowAt case2R19 case2RTail20 441 14 case2RDrop19 case2RLen19
#print axioms case2RDrop20

theorem case2RLen20 : case2R20.length = 22 := by decide
#print axioms case2RLen20

theorem case2RDrop21 : case2RowAt.drop 477 = case2RTail21 := case2DropStep case2RowAt case2R20 case2RTail21 455 22 case2RDrop20 case2RLen20
#print axioms case2RDrop21

theorem case2RLen21 : case2R21.length = 14 := by decide
#print axioms case2RLen21

theorem case2RDrop22 : case2RowAt.drop 491 = case2RTail22 := case2DropStep case2RowAt case2R21 case2RTail22 477 14 case2RDrop21 case2RLen21
#print axioms case2RDrop22

theorem case2RLen22 : case2R22.length = 7 := by decide
#print axioms case2RLen22

theorem case2RDrop23 : case2RowAt.drop 498 = case2RTail23 := case2DropStep case2RowAt case2R22 case2RTail23 491 7 case2RDrop22 case2RLen22
#print axioms case2RDrop23

theorem case2RLen23 : case2R23.length = 4 := by decide
#print axioms case2RLen23

theorem case2RDrop24 : case2RowAt.drop 502 = case2RTail24 := case2DropStep case2RowAt case2R23 case2RTail24 498 4 case2RDrop23 case2RLen23
#print axioms case2RDrop24

theorem case2RLen24 : case2R24.length = 4 := by decide
#print axioms case2RLen24

theorem case2RDrop25 : case2RowAt.drop 506 = case2RTail25 := case2DropStep case2RowAt case2R24 case2RTail25 502 4 case2RDrop24 case2RLen24
#print axioms case2RDrop25

theorem case2RLen25 : case2R25.length = 6 := by decide
#print axioms case2RLen25

theorem case2RDrop26 : case2RowAt.drop 512 = case2RTail26 := case2DropStep case2RowAt case2R25 case2RTail26 506 6 case2RDrop25 case2RLen25
#print axioms case2RDrop26

theorem case2RLen26 : case2R26.length = 9 := by decide
#print axioms case2RLen26

theorem case2RDrop27 : case2RowAt.drop 521 = case2RTail27 := case2DropStep case2RowAt case2R26 case2RTail27 512 9 case2RDrop26 case2RLen26
#print axioms case2RDrop27

theorem case2RLen27 : case2R27.length = 14 := by decide
#print axioms case2RLen27

theorem case2RDrop28 : case2RowAt.drop 535 = case2RTail28 := case2DropStep case2RowAt case2R27 case2RTail28 521 14 case2RDrop27 case2RLen27
#print axioms case2RDrop28

theorem case2RLen28 : case2R28.length = 10 := by decide
#print axioms case2RLen28

theorem case2RDrop29 : case2RowAt.drop 545 = case2RTail29 := case2DropStep case2RowAt case2R28 case2RTail29 535 10 case2RDrop28 case2RLen28
#print axioms case2RDrop29

theorem case2RLen29 : case2R29.length = 4 := by decide
#print axioms case2RLen29

theorem case2RDrop30 : case2RowAt.drop 549 = case2RTail30 := case2DropStep case2RowAt case2R29 case2RTail30 545 4 case2RDrop29 case2RLen29
#print axioms case2RDrop30

theorem case2RLen30 : case2R30.length = 2 := by decide
#print axioms case2RLen30

theorem case2RDrop31 : case2RowAt.drop 551 = case2RTail31 := case2DropStep case2RowAt case2R30 case2RTail31 549 2 case2RDrop30 case2RLen30
#print axioms case2RDrop31

theorem case2RLen31 : case2R31.length = 2 := by decide
#print axioms case2RLen31

theorem case2RDrop32 : case2RowAt.drop 553 = case2RTail32 := case2DropStep case2RowAt case2R31 case2RTail32 551 2 case2RDrop31 case2RLen31
#print axioms case2RDrop32

theorem case2RLen32 : case2R32.length = 4 := by decide
#print axioms case2RLen32

theorem case2RDrop33 : case2RowAt.drop 557 = case2RTail33 := case2DropStep case2RowAt case2R32 case2RTail33 553 4 case2RDrop32 case2RLen32
#print axioms case2RDrop33

theorem case2RLen33 : case2R33.length = 6 := by decide
#print axioms case2RLen33

theorem case2RDrop34 : case2RowAt.drop 563 = case2RTail34 := case2DropStep case2RowAt case2R33 case2RTail34 557 6 case2RDrop33 case2RLen33
#print axioms case2RDrop34

theorem case2RLen34 : case2R34.length = 10 := by decide
#print axioms case2RLen34

theorem case2RDrop35 : case2RowAt.drop 573 = case2RTail35 := case2DropStep case2RowAt case2R34 case2RTail35 563 10 case2RDrop34 case2RLen34
#print axioms case2RDrop35

theorem case2RLen35 : case2R35.length = 6 := by decide
#print axioms case2RLen35

theorem case2RDrop36 : case2RowAt.drop 579 = case2RTail36 := case2DropStep case2RowAt case2R35 case2RTail36 573 6 case2RDrop35 case2RLen35
#print axioms case2RDrop36

theorem case2RLen36 : case2R36.length = 2 := by decide
#print axioms case2RLen36

theorem case2RDrop37 : case2RowAt.drop 581 = case2RTail37 := case2DropStep case2RowAt case2R36 case2RTail37 579 2 case2RDrop36 case2RLen36
#print axioms case2RDrop37

theorem case2RLen37 : case2R37.length = 0 := by decide
#print axioms case2RLen37

theorem case2RDrop38 : case2RowAt.drop 581 = case2RTail38 := case2DropStep case2RowAt case2R37 case2RTail38 581 0 case2RDrop37 case2RLen37
#print axioms case2RDrop38

theorem case2RLen38 : case2R38.length = 1 := by decide
#print axioms case2RLen38

theorem case2RDrop39 : case2RowAt.drop 582 = case2RTail39 := case2DropStep case2RowAt case2R38 case2RTail39 581 1 case2RDrop38 case2RLen38
#print axioms case2RDrop39

theorem case2RLen39 : case2R39.length = 2 := by decide
#print axioms case2RLen39

theorem case2RDrop40 : case2RowAt.drop 584 = case2RTail40 := case2DropStep case2RowAt case2R39 case2RTail40 582 2 case2RDrop39 case2RLen39
#print axioms case2RDrop40

theorem case2RLen40 : case2R40.length = 4 := by decide
#print axioms case2RLen40

theorem case2RDrop41 : case2RowAt.drop 588 = case2RTail41 := case2DropStep case2RowAt case2R40 case2RTail41 584 4 case2RDrop40 case2RLen40
#print axioms case2RDrop41

theorem case2RLen41 : case2R41.length = 6 := by decide
#print axioms case2RLen41

theorem case2RDrop42 : case2RowAt.drop 594 = case2RTail42 := case2DropStep case2RowAt case2R41 case2RTail42 588 6 case2RDrop41 case2RLen41
#print axioms case2RDrop42

theorem case2RLen42 : case2R42.length = 4 := by decide
#print axioms case2RLen42

theorem case2RDrop43 : case2RowAt.drop 598 = case2RTail43 := case2DropStep case2RowAt case2R42 case2RTail43 594 4 case2RDrop42 case2RLen42
#print axioms case2RDrop43

theorem case2RLen43 : case2R43.length = 1 := by decide
#print axioms case2RLen43

theorem case2RDrop44 : case2RowAt.drop 599 = case2RTail44 := case2DropStep case2RowAt case2R43 case2RTail44 598 1 case2RDrop43 case2RLen43
#print axioms case2RDrop44

theorem case2RLen44 : case2R44.length = 0 := by decide
#print axioms case2RLen44

theorem case2RDrop45 : case2RowAt.drop 599 = case2RTail45 := case2DropStep case2RowAt case2R44 case2RTail45 599 0 case2RDrop44 case2RLen44
#print axioms case2RDrop45

theorem case2RLen45 : case2R45.length = 0 := by decide
#print axioms case2RLen45

theorem case2RDrop46 : case2RowAt.drop 599 = case2RTail46 := case2DropStep case2RowAt case2R45 case2RTail46 599 0 case2RDrop45 case2RLen45
#print axioms case2RDrop46

theorem case2RLen46 : case2R46.length = 1 := by decide
#print axioms case2RLen46

theorem case2RDrop47 : case2RowAt.drop 600 = case2RTail47 := case2DropStep case2RowAt case2R46 case2RTail47 599 1 case2RDrop46 case2RLen46
#print axioms case2RDrop47

theorem case2RLen47 : case2R47.length = 2 := by decide
#print axioms case2RLen47

theorem case2RDrop48 : case2RowAt.drop 602 = case2RTail48 := case2DropStep case2RowAt case2R47 case2RTail48 600 2 case2RDrop47 case2RLen47
#print axioms case2RDrop48

theorem case2RLen48 : case2R48.length = 4 := by decide
#print axioms case2RLen48

theorem case2RDrop49 : case2RowAt.drop 606 = case2RTail49 := case2DropStep case2RowAt case2R48 case2RTail49 602 4 case2RDrop48 case2RLen48
#print axioms case2RDrop49

theorem case2RLen49 : case2R49.length = 2 := by decide
#print axioms case2RLen49

theorem case2RDrop50 : case2RowAt.drop 608 = case2RTail50 := case2DropStep case2RowAt case2R49 case2RTail50 606 2 case2RDrop49 case2RLen49
#print axioms case2RDrop50

theorem case2RLen50 : case2R50.length = 0 := by decide
#print axioms case2RLen50

theorem case2RDrop51 : case2RowAt.drop 608 = case2RTail51 := case2DropStep case2RowAt case2R50 case2RTail51 608 0 case2RDrop50 case2RLen50
#print axioms case2RDrop51

theorem case2RLen51 : case2R51.length = 0 := by decide
#print axioms case2RLen51

theorem case2RDrop52 : case2RowAt.drop 608 = case2RTail52 := case2DropStep case2RowAt case2R51 case2RTail52 608 0 case2RDrop51 case2RLen51
#print axioms case2RDrop52

theorem case2RLen52 : case2R52.length = 0 := by decide
#print axioms case2RLen52

theorem case2RDrop53 : case2RowAt.drop 608 = case2RTail53 := case2DropStep case2RowAt case2R52 case2RTail53 608 0 case2RDrop52 case2RLen52
#print axioms case2RDrop53

theorem case2RLen53 : case2R53.length = 0 := by decide
#print axioms case2RLen53

theorem case2RDrop54 : case2RowAt.drop 608 = case2RTail54 := case2DropStep case2RowAt case2R53 case2RTail54 608 0 case2RDrop53 case2RLen53
#print axioms case2RDrop54

theorem case2RLen54 : case2R54.length = 1 := by decide
#print axioms case2RLen54

theorem case2RDrop55 : case2RowAt.drop 609 = case2RTail55 := case2DropStep case2RowAt case2R54 case2RTail55 608 1 case2RDrop54 case2RLen54
#print axioms case2RDrop55

theorem case2RLen55 : case2R55.length = 2 := by decide
#print axioms case2RLen55

theorem case2RDrop56 : case2RowAt.drop 611 = case2RTail56 := case2DropStep case2RowAt case2R55 case2RTail56 609 2 case2RDrop55 case2RLen55
#print axioms case2RDrop56

theorem case2RLen56 : case2R56.length = 1 := by decide
#print axioms case2RLen56

theorem case2RDrop57 : case2RowAt.drop 612 = case2RTail57 := case2DropStep case2RowAt case2R56 case2RTail57 611 1 case2RDrop56 case2RLen56
#print axioms case2RDrop57

theorem case2RLen57 : case2R57.length = 0 := by decide
#print axioms case2RLen57

theorem case2RDrop58 : case2RowAt.drop 612 = case2RTail58 := case2DropStep case2RowAt case2R57 case2RTail58 612 0 case2RDrop57 case2RLen57
#print axioms case2RDrop58

theorem case2RLen58 : case2R58.length = 0 := by decide
#print axioms case2RLen58

theorem case2RDrop59 : case2RowAt.drop 612 = case2RTail59 := case2DropStep case2RowAt case2R58 case2RTail59 612 0 case2RDrop58 case2RLen58
#print axioms case2RDrop59

theorem case2RLen59 : case2R59.length = 0 := by decide
#print axioms case2RLen59

theorem case2RDrop60 : case2RowAt.drop 612 = case2RTail60 := case2DropStep case2RowAt case2R59 case2RTail60 612 0 case2RDrop59 case2RLen59
#print axioms case2RDrop60

theorem case2RLen60 : case2R60.length = 0 := by decide
#print axioms case2RLen60

theorem case2RDrop61 : case2RowAt.drop 612 = case2RTail61 := case2DropStep case2RowAt case2R60 case2RTail61 612 0 case2RDrop60 case2RLen60
#print axioms case2RDrop61

theorem case2RLen61 : case2R61.length = 0 := by decide
#print axioms case2RLen61

theorem case2RDrop62 : case2RowAt.drop 612 = case2RTail62 := case2DropStep case2RowAt case2R61 case2RTail62 612 0 case2RDrop61 case2RLen61
#print axioms case2RDrop62

theorem case2RLen62 : case2R62.length = 1 := by decide
#print axioms case2RLen62

theorem case2RDrop63 : case2RowAt.drop 613 = case2RTail63 := case2DropStep case2RowAt case2R62 case2RTail63 612 1 case2RDrop62 case2RLen62
#print axioms case2RDrop63

theorem case2RLen63 : case2R63.length = 55 := by decide
#print axioms case2RLen63

theorem case2RDrop64 : case2RowAt.drop 668 = case2RTail64 := case2DropStep case2RowAt case2R63 case2RTail64 613 55 case2RDrop63 case2RLen63
#print axioms case2RDrop64

theorem case2RLen64 : case2R64.length = 31 := by decide
#print axioms case2RLen64

theorem case2RDrop65 : case2RowAt.drop 699 = case2RTail65 := case2DropStep case2RowAt case2R64 case2RTail65 668 31 case2RDrop64 case2RLen64
#print axioms case2RDrop65

theorem case2RLen65 : case2R65.length = 22 := by decide
#print axioms case2RLen65

theorem case2RDrop66 : case2RowAt.drop 721 = case2RTail66 := case2DropStep case2RowAt case2R65 case2RTail66 699 22 case2RDrop65 case2RLen65
#print axioms case2RDrop66

theorem case2RLen66 : case2R66.length = 20 := by decide
#print axioms case2RLen66

theorem case2RDrop67 : case2RowAt.drop 741 = case2RTail67 := case2DropStep case2RowAt case2R66 case2RTail67 721 20 case2RDrop66 case2RLen66
#print axioms case2RDrop67

theorem case2RLen67 : case2R67.length = 25 := by decide
#print axioms case2RLen67

theorem case2RDrop68 : case2RowAt.drop 766 = case2RTail68 := case2DropStep case2RowAt case2R67 case2RTail68 741 25 case2RDrop67 case2RLen67
#print axioms case2RDrop68

theorem case2RLen68 : case2R68.length = 35 := by decide
#print axioms case2RLen68

theorem case2RDrop69 : case2RowAt.drop 801 = case2RTail69 := case2DropStep case2RowAt case2R68 case2RTail69 766 35 case2RDrop68 case2RLen68
#print axioms case2RDrop69

theorem case2RLen69 : case2R69.length = 51 := by decide
#print axioms case2RLen69

theorem case2RDrop70 : case2RowAt.drop 852 = case2RTail70 := case2DropStep case2RowAt case2R69 case2RTail70 801 51 case2RDrop69 case2RLen69
#print axioms case2RDrop70

theorem case2RLen70 : case2R70.length = 34 := by decide
#print axioms case2RLen70

theorem case2RDrop71 : case2RowAt.drop 886 = case2RTail71 := case2DropStep case2RowAt case2R70 case2RTail71 852 34 case2RDrop70 case2RLen70
#print axioms case2RDrop71

theorem case2RLen71 : case2R71.length = 18 := by decide
#print axioms case2RLen71

theorem case2RDrop72 : case2RowAt.drop 904 = case2RTail72 := case2DropStep case2RowAt case2R71 case2RTail72 886 18 case2RDrop71 case2RLen71
#print axioms case2RDrop72

theorem case2RLen72 : case2R72.length = 12 := by decide
#print axioms case2RLen72

theorem case2RDrop73 : case2RowAt.drop 916 = case2RTail73 := case2DropStep case2RowAt case2R72 case2RTail73 904 12 case2RDrop72 case2RLen72
#print axioms case2RDrop73

theorem case2RLen73 : case2R73.length = 12 := by decide
#print axioms case2RLen73

theorem case2RDrop74 : case2RowAt.drop 928 = case2RTail74 := case2DropStep case2RowAt case2R73 case2RTail74 916 12 case2RDrop73 case2RLen73
#print axioms case2RDrop74

theorem case2RLen74 : case2R74.length = 14 := by decide
#print axioms case2RLen74

theorem case2RDrop75 : case2RowAt.drop 942 = case2RTail75 := case2DropStep case2RowAt case2R74 case2RTail75 928 14 case2RDrop74 case2RLen74
#print axioms case2RDrop75

theorem case2RLen75 : case2R75.length = 22 := by decide
#print axioms case2RLen75

theorem case2RDrop76 : case2RowAt.drop 964 = case2RTail76 := case2DropStep case2RowAt case2R75 case2RTail76 942 22 case2RDrop75 case2RLen75
#print axioms case2RDrop76

theorem case2RLen76 : case2R76.length = 32 := by decide
#print axioms case2RLen76

theorem case2RDrop77 : case2RowAt.drop 996 = case2RTail77 := case2DropStep case2RowAt case2R76 case2RTail77 964 32 case2RDrop76 case2RLen76
#print axioms case2RDrop77

theorem case2RLen77 : case2R77.length = 23 := by decide
#print axioms case2RLen77

theorem case2RDrop78 : case2RowAt.drop 1019 = case2RTail78 := case2DropStep case2RowAt case2R77 case2RTail78 996 23 case2RDrop77 case2RLen77
#print axioms case2RDrop78

theorem case2RLen78 : case2R78.length = 11 := by decide
#print axioms case2RLen78

theorem case2RDrop79 : case2RowAt.drop 1030 = case2RTail79 := case2DropStep case2RowAt case2R78 case2RTail79 1019 11 case2RDrop78 case2RLen78
#print axioms case2RDrop79

theorem case2RLen79 : case2R79.length = 8 := by decide
#print axioms case2RLen79

theorem case2RDrop80 : case2RowAt.drop 1038 = case2RTail80 := case2DropStep case2RowAt case2R79 case2RTail80 1030 8 case2RDrop79 case2RLen79
#print axioms case2RDrop80

theorem case2RLen80 : case2R80.length = 7 := by decide
#print axioms case2RLen80

theorem case2RDrop81 : case2RowAt.drop 1045 = case2RTail81 := case2DropStep case2RowAt case2R80 case2RTail81 1038 7 case2RDrop80 case2RLen80
#print axioms case2RDrop81

theorem case2RLen81 : case2R81.length = 9 := by decide
#print axioms case2RLen81

theorem case2RDrop82 : case2RowAt.drop 1054 = case2RTail82 := case2DropStep case2RowAt case2R81 case2RTail82 1045 9 case2RDrop81 case2RLen81
#print axioms case2RDrop82

theorem case2RLen82 : case2R82.length = 14 := by decide
#print axioms case2RLen82

theorem case2RDrop83 : case2RowAt.drop 1068 = case2RTail83 := case2DropStep case2RowAt case2R82 case2RTail83 1054 14 case2RDrop82 case2RLen82
#print axioms case2RDrop83

theorem case2RLen83 : case2R83.length = 22 := by decide
#print axioms case2RLen83

theorem case2RDrop84 : case2RowAt.drop 1090 = case2RTail84 := case2DropStep case2RowAt case2R83 case2RTail84 1068 22 case2RDrop83 case2RLen83
#print axioms case2RDrop84

theorem case2RLen84 : case2R84.length = 14 := by decide
#print axioms case2RLen84

theorem case2RDrop85 : case2RowAt.drop 1104 = case2RTail85 := case2DropStep case2RowAt case2R84 case2RTail85 1090 14 case2RDrop84 case2RLen84
#print axioms case2RDrop85

theorem case2RLen85 : case2R85.length = 7 := by decide
#print axioms case2RLen85

theorem case2RDrop86 : case2RowAt.drop 1111 = case2RTail86 := case2DropStep case2RowAt case2R85 case2RTail86 1104 7 case2RDrop85 case2RLen85
#print axioms case2RDrop86

theorem case2RLen86 : case2R86.length = 4 := by decide
#print axioms case2RLen86

theorem case2RDrop87 : case2RowAt.drop 1115 = case2RTail87 := case2DropStep case2RowAt case2R86 case2RTail87 1111 4 case2RDrop86 case2RLen86
#print axioms case2RDrop87

theorem case2RLen87 : case2R87.length = 4 := by decide
#print axioms case2RLen87

theorem case2RDrop88 : case2RowAt.drop 1119 = case2RTail88 := case2DropStep case2RowAt case2R87 case2RTail88 1115 4 case2RDrop87 case2RLen87
#print axioms case2RDrop88

theorem case2RLen88 : case2R88.length = 6 := by decide
#print axioms case2RLen88

theorem case2RDrop89 : case2RowAt.drop 1125 = case2RTail89 := case2DropStep case2RowAt case2R88 case2RTail89 1119 6 case2RDrop88 case2RLen88
#print axioms case2RDrop89

theorem case2RLen89 : case2R89.length = 9 := by decide
#print axioms case2RLen89

theorem case2RDrop90 : case2RowAt.drop 1134 = case2RTail90 := case2DropStep case2RowAt case2R89 case2RTail90 1125 9 case2RDrop89 case2RLen89
#print axioms case2RDrop90

theorem case2RLen90 : case2R90.length = 14 := by decide
#print axioms case2RLen90

theorem case2RDrop91 : case2RowAt.drop 1148 = case2RTail91 := case2DropStep case2RowAt case2R90 case2RTail91 1134 14 case2RDrop90 case2RLen90
#print axioms case2RDrop91

theorem case2RLen91 : case2R91.length = 10 := by decide
#print axioms case2RLen91

theorem case2RDrop92 : case2RowAt.drop 1158 = case2RTail92 := case2DropStep case2RowAt case2R91 case2RTail92 1148 10 case2RDrop91 case2RLen91
#print axioms case2RDrop92

theorem case2RLen92 : case2R92.length = 4 := by decide
#print axioms case2RLen92

theorem case2RDrop93 : case2RowAt.drop 1162 = case2RTail93 := case2DropStep case2RowAt case2R92 case2RTail93 1158 4 case2RDrop92 case2RLen92
#print axioms case2RDrop93

theorem case2RLen93 : case2R93.length = 2 := by decide
#print axioms case2RLen93

theorem case2RDrop94 : case2RowAt.drop 1164 = case2RTail94 := case2DropStep case2RowAt case2R93 case2RTail94 1162 2 case2RDrop93 case2RLen93
#print axioms case2RDrop94

theorem case2RLen94 : case2R94.length = 2 := by decide
#print axioms case2RLen94

theorem case2RDrop95 : case2RowAt.drop 1166 = case2RTail95 := case2DropStep case2RowAt case2R94 case2RTail95 1164 2 case2RDrop94 case2RLen94
#print axioms case2RDrop95

theorem case2RLen95 : case2R95.length = 4 := by decide
#print axioms case2RLen95

theorem case2RDrop96 : case2RowAt.drop 1170 = case2RTail96 := case2DropStep case2RowAt case2R95 case2RTail96 1166 4 case2RDrop95 case2RLen95
#print axioms case2RDrop96

theorem case2RLen96 : case2R96.length = 6 := by decide
#print axioms case2RLen96

theorem case2RDrop97 : case2RowAt.drop 1176 = case2RTail97 := case2DropStep case2RowAt case2R96 case2RTail97 1170 6 case2RDrop96 case2RLen96
#print axioms case2RDrop97

theorem case2RLen97 : case2R97.length = 10 := by decide
#print axioms case2RLen97

theorem case2RDrop98 : case2RowAt.drop 1186 = case2RTail98 := case2DropStep case2RowAt case2R97 case2RTail98 1176 10 case2RDrop97 case2RLen97
#print axioms case2RDrop98

theorem case2RLen98 : case2R98.length = 6 := by decide
#print axioms case2RLen98

theorem case2RDrop99 : case2RowAt.drop 1192 = case2RTail99 := case2DropStep case2RowAt case2R98 case2RTail99 1186 6 case2RDrop98 case2RLen98
#print axioms case2RDrop99

theorem case2RLen99 : case2R99.length = 2 := by decide
#print axioms case2RLen99

theorem case2RDrop100 : case2RowAt.drop 1194 = case2RTail100 := case2DropStep case2RowAt case2R99 case2RTail100 1192 2 case2RDrop99 case2RLen99
#print axioms case2RDrop100

theorem case2RLen100 : case2R100.length = 0 := by decide
#print axioms case2RLen100

theorem case2RDrop101 : case2RowAt.drop 1194 = case2RTail101 := case2DropStep case2RowAt case2R100 case2RTail101 1194 0 case2RDrop100 case2RLen100
#print axioms case2RDrop101

theorem case2RLen101 : case2R101.length = 1 := by decide
#print axioms case2RLen101

theorem case2RDrop102 : case2RowAt.drop 1195 = case2RTail102 := case2DropStep case2RowAt case2R101 case2RTail102 1194 1 case2RDrop101 case2RLen101
#print axioms case2RDrop102

theorem case2RLen102 : case2R102.length = 2 := by decide
#print axioms case2RLen102

theorem case2RDrop103 : case2RowAt.drop 1197 = case2RTail103 := case2DropStep case2RowAt case2R102 case2RTail103 1195 2 case2RDrop102 case2RLen102
#print axioms case2RDrop103

theorem case2RLen103 : case2R103.length = 4 := by decide
#print axioms case2RLen103

theorem case2RDrop104 : case2RowAt.drop 1201 = case2RTail104 := case2DropStep case2RowAt case2R103 case2RTail104 1197 4 case2RDrop103 case2RLen103
#print axioms case2RDrop104

theorem case2RLen104 : case2R104.length = 6 := by decide
#print axioms case2RLen104

theorem case2RDrop105 : case2RowAt.drop 1207 = case2RTail105 := case2DropStep case2RowAt case2R104 case2RTail105 1201 6 case2RDrop104 case2RLen104
#print axioms case2RDrop105

theorem case2RLen105 : case2R105.length = 4 := by decide
#print axioms case2RLen105

theorem case2RDrop106 : case2RowAt.drop 1211 = case2RTail106 := case2DropStep case2RowAt case2R105 case2RTail106 1207 4 case2RDrop105 case2RLen105
#print axioms case2RDrop106

theorem case2RLen106 : case2R106.length = 1 := by decide
#print axioms case2RLen106

theorem case2RDrop107 : case2RowAt.drop 1212 = case2RTail107 := case2DropStep case2RowAt case2R106 case2RTail107 1211 1 case2RDrop106 case2RLen106
#print axioms case2RDrop107

theorem case2RLen107 : case2R107.length = 0 := by decide
#print axioms case2RLen107

theorem case2RDrop108 : case2RowAt.drop 1212 = case2RTail108 := case2DropStep case2RowAt case2R107 case2RTail108 1212 0 case2RDrop107 case2RLen107
#print axioms case2RDrop108

theorem case2RLen108 : case2R108.length = 0 := by decide
#print axioms case2RLen108

theorem case2RDrop109 : case2RowAt.drop 1212 = case2RTail109 := case2DropStep case2RowAt case2R108 case2RTail109 1212 0 case2RDrop108 case2RLen108
#print axioms case2RDrop109

theorem case2RLen109 : case2R109.length = 1 := by decide
#print axioms case2RLen109

theorem case2RDrop110 : case2RowAt.drop 1213 = case2RTail110 := case2DropStep case2RowAt case2R109 case2RTail110 1212 1 case2RDrop109 case2RLen109
#print axioms case2RDrop110

theorem case2RLen110 : case2R110.length = 2 := by decide
#print axioms case2RLen110

theorem case2RDrop111 : case2RowAt.drop 1215 = case2RTail111 := case2DropStep case2RowAt case2R110 case2RTail111 1213 2 case2RDrop110 case2RLen110
#print axioms case2RDrop111

theorem case2RLen111 : case2R111.length = 4 := by decide
#print axioms case2RLen111

theorem case2RDrop112 : case2RowAt.drop 1219 = case2RTail112 := case2DropStep case2RowAt case2R111 case2RTail112 1215 4 case2RDrop111 case2RLen111
#print axioms case2RDrop112

theorem case2RLen112 : case2R112.length = 2 := by decide
#print axioms case2RLen112

theorem case2RDrop113 : case2RowAt.drop 1221 = case2RTail113 := case2DropStep case2RowAt case2R112 case2RTail113 1219 2 case2RDrop112 case2RLen112
#print axioms case2RDrop113

theorem case2RLen113 : case2R113.length = 0 := by decide
#print axioms case2RLen113

theorem case2RDrop114 : case2RowAt.drop 1221 = case2RTail114 := case2DropStep case2RowAt case2R113 case2RTail114 1221 0 case2RDrop113 case2RLen113
#print axioms case2RDrop114

theorem case2RLen114 : case2R114.length = 0 := by decide
#print axioms case2RLen114

theorem case2RDrop115 : case2RowAt.drop 1221 = case2RTail115 := case2DropStep case2RowAt case2R114 case2RTail115 1221 0 case2RDrop114 case2RLen114
#print axioms case2RDrop115

theorem case2RLen115 : case2R115.length = 0 := by decide
#print axioms case2RLen115

theorem case2RDrop116 : case2RowAt.drop 1221 = case2RTail116 := case2DropStep case2RowAt case2R115 case2RTail116 1221 0 case2RDrop115 case2RLen115
#print axioms case2RDrop116

theorem case2RLen116 : case2R116.length = 0 := by decide
#print axioms case2RLen116

theorem case2RDrop117 : case2RowAt.drop 1221 = case2RTail117 := case2DropStep case2RowAt case2R116 case2RTail117 1221 0 case2RDrop116 case2RLen116
#print axioms case2RDrop117

theorem case2RLen117 : case2R117.length = 1 := by decide
#print axioms case2RLen117

theorem case2RDrop118 : case2RowAt.drop 1222 = case2RTail118 := case2DropStep case2RowAt case2R117 case2RTail118 1221 1 case2RDrop117 case2RLen117
#print axioms case2RDrop118

theorem case2RLen118 : case2R118.length = 2 := by decide
#print axioms case2RLen118

theorem case2RDrop119 : case2RowAt.drop 1224 = case2RTail119 := case2DropStep case2RowAt case2R118 case2RTail119 1222 2 case2RDrop118 case2RLen118
#print axioms case2RDrop119

theorem case2RLen119 : case2R119.length = 1 := by decide
#print axioms case2RLen119

theorem case2RDrop120 : case2RowAt.drop 1225 = case2RTail120 := case2DropStep case2RowAt case2R119 case2RTail120 1224 1 case2RDrop119 case2RLen119
#print axioms case2RDrop120

theorem case2RLen120 : case2R120.length = 0 := by decide
#print axioms case2RLen120

theorem case2RDrop121 : case2RowAt.drop 1225 = case2RTail121 := case2DropStep case2RowAt case2R120 case2RTail121 1225 0 case2RDrop120 case2RLen120
#print axioms case2RDrop121

theorem case2RLen121 : case2R121.length = 0 := by decide
#print axioms case2RLen121

theorem case2RDrop122 : case2RowAt.drop 1225 = case2RTail122 := case2DropStep case2RowAt case2R121 case2RTail122 1225 0 case2RDrop121 case2RLen121
#print axioms case2RDrop122

theorem case2RLen122 : case2R122.length = 0 := by decide
#print axioms case2RLen122

theorem case2RDrop123 : case2RowAt.drop 1225 = case2RTail123 := case2DropStep case2RowAt case2R122 case2RTail123 1225 0 case2RDrop122 case2RLen122
#print axioms case2RDrop123

theorem case2RLen123 : case2R123.length = 0 := by decide
#print axioms case2RLen123

theorem case2RDrop124 : case2RowAt.drop 1225 = case2RTail124 := case2DropStep case2RowAt case2R123 case2RTail124 1225 0 case2RDrop123 case2RLen123
#print axioms case2RDrop124

theorem case2RLen124 : case2R124.length = 0 := by decide
#print axioms case2RLen124

theorem case2RDrop125 : case2RowAt.drop 1225 = case2RTail125 := case2DropStep case2RowAt case2R124 case2RTail125 1225 0 case2RDrop124 case2RLen124
#print axioms case2RDrop125

theorem case2RLen125 : case2R125.length = 1 := by decide
#print axioms case2RLen125

theorem case2RDrop126 : case2RowAt.drop 1226 = case2RTail126 := case2DropStep case2RowAt case2R125 case2RTail126 1225 1 case2RDrop125 case2RLen125
#print axioms case2RDrop126

theorem case2BPartDrop0 : case2BTable.drop 0 = case2BPartTail0 := rfl
#print axioms case2BPartDrop0

theorem case2BPartLen0 : case2BPart0.length = 28 := by decide
#print axioms case2BPartLen0

theorem case2BPartDrop1 : case2BTable.drop 28 = case2BPartTail1 := case2DropStep case2BTable case2BPart0 case2BPartTail1 0 28 case2BPartDrop0 case2BPartLen0
#print axioms case2BPartDrop1

theorem case2BPartLen1 : case2BPart1.length = 28 := by decide
#print axioms case2BPartLen1

theorem case2BPartDrop2 : case2BTable.drop 56 = case2BPartTail2 := case2DropStep case2BTable case2BPart1 case2BPartTail2 28 28 case2BPartDrop1 case2BPartLen1
#print axioms case2BPartDrop2

theorem case2BPartLen2 : case2BPart2.length = 28 := by decide
#print axioms case2BPartLen2

theorem case2BPartDrop3 : case2BTable.drop 84 = case2BPartTail3 := case2DropStep case2BTable case2BPart2 case2BPartTail3 56 28 case2BPartDrop2 case2BPartLen2
#print axioms case2BPartDrop3

theorem case2BPartLen3 : case2BPart3.length = 28 := by decide
#print axioms case2BPartLen3

theorem case2BPartDrop4 : case2BTable.drop 112 = case2BPartTail4 := case2DropStep case2BTable case2BPart3 case2BPartTail4 84 28 case2BPartDrop3 case2BPartLen3
#print axioms case2BPartDrop4

theorem case2BPartLen4 : case2BPart4.length = 28 := by decide
#print axioms case2BPartLen4

theorem case2BPartDrop5 : case2BTable.drop 140 = case2BPartTail5 := case2DropStep case2BTable case2BPart4 case2BPartTail5 112 28 case2BPartDrop4 case2BPartLen4
#print axioms case2BPartDrop5

theorem case2BPartLen5 : case2BPart5.length = 28 := by decide
#print axioms case2BPartLen5

theorem case2BPartDrop6 : case2BTable.drop 168 = case2BPartTail6 := case2DropStep case2BTable case2BPart5 case2BPartTail6 140 28 case2BPartDrop5 case2BPartLen5
#print axioms case2BPartDrop6

theorem case2BPartLen6 : case2BPart6.length = 28 := by decide
#print axioms case2BPartLen6

theorem case2BPartDrop7 : case2BTable.drop 196 = case2BPartTail7 := case2DropStep case2BTable case2BPart6 case2BPartTail7 168 28 case2BPartDrop6 case2BPartLen6
#print axioms case2BPartDrop7

theorem case2BPartLen7 : case2BPart7.length = 8 := by decide
#print axioms case2BPartLen7

theorem case2BPartDrop8 : case2BTable.drop 204 = case2BPartTail8 := case2DropStep case2BTable case2BPart7 case2BPartTail8 196 8 case2BPartDrop7 case2BPartLen7
#print axioms case2BPartDrop8

end Conjectures.Erdos.P931.FourThree
