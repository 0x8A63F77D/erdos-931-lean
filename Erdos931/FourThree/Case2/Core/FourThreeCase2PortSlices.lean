module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2Offsets

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2SliceAt0 : case2RowBlockSlice 0 = case2R0 := by
  change (case2RowAt.drop 0).take 55 = case2R0
  rw [case2RDrop0]
  exact List.take_left' (l₂ := case2RTail1) case2RLen0
#print axioms case2SliceAt0

theorem case2SliceAt1 : case2RowBlockSlice 1 = case2R1 := by
  change (case2RowAt.drop 55).take 31 = case2R1
  rw [case2RDrop1]
  exact List.take_left' (l₂ := case2RTail2) case2RLen1
#print axioms case2SliceAt1

theorem case2SliceAt2 : case2RowBlockSlice 2 = case2R2 := by
  change (case2RowAt.drop 86).take 22 = case2R2
  rw [case2RDrop2]
  exact List.take_left' (l₂ := case2RTail3) case2RLen2
#print axioms case2SliceAt2

theorem case2SliceAt3 : case2RowBlockSlice 3 = case2R3 := by
  change (case2RowAt.drop 108).take 20 = case2R3
  rw [case2RDrop3]
  exact List.take_left' (l₂ := case2RTail4) case2RLen3
#print axioms case2SliceAt3

theorem case2SliceAt4 : case2RowBlockSlice 4 = case2R4 := by
  change (case2RowAt.drop 128).take 25 = case2R4
  rw [case2RDrop4]
  exact List.take_left' (l₂ := case2RTail5) case2RLen4
#print axioms case2SliceAt4

theorem case2SliceAt5 : case2RowBlockSlice 5 = case2R5 := by
  change (case2RowAt.drop 153).take 35 = case2R5
  rw [case2RDrop5]
  exact List.take_left' (l₂ := case2RTail6) case2RLen5
#print axioms case2SliceAt5

theorem case2SliceAt6 : case2RowBlockSlice 6 = case2R6 := by
  change (case2RowAt.drop 188).take 51 = case2R6
  rw [case2RDrop6]
  exact List.take_left' (l₂ := case2RTail7) case2RLen6
#print axioms case2SliceAt6

theorem case2SliceAt7 : case2RowBlockSlice 7 = case2R7 := by
  change (case2RowAt.drop 239).take 34 = case2R7
  rw [case2RDrop7]
  exact List.take_left' (l₂ := case2RTail8) case2RLen7
#print axioms case2SliceAt7

theorem case2SliceAt8 : case2RowBlockSlice 8 = case2R8 := by
  change (case2RowAt.drop 273).take 18 = case2R8
  rw [case2RDrop8]
  exact List.take_left' (l₂ := case2RTail9) case2RLen8
#print axioms case2SliceAt8

theorem case2SliceAt9 : case2RowBlockSlice 9 = case2R9 := by
  change (case2RowAt.drop 291).take 12 = case2R9
  rw [case2RDrop9]
  exact List.take_left' (l₂ := case2RTail10) case2RLen9
#print axioms case2SliceAt9

theorem case2SliceAt10 : case2RowBlockSlice 10 = case2R10 := by
  change (case2RowAt.drop 303).take 12 = case2R10
  rw [case2RDrop10]
  exact List.take_left' (l₂ := case2RTail11) case2RLen10
#print axioms case2SliceAt10

theorem case2SliceAt11 : case2RowBlockSlice 11 = case2R11 := by
  change (case2RowAt.drop 315).take 14 = case2R11
  rw [case2RDrop11]
  exact List.take_left' (l₂ := case2RTail12) case2RLen11
#print axioms case2SliceAt11

theorem case2SliceAt12 : case2RowBlockSlice 12 = case2R12 := by
  change (case2RowAt.drop 329).take 22 = case2R12
  rw [case2RDrop12]
  exact List.take_left' (l₂ := case2RTail13) case2RLen12
#print axioms case2SliceAt12

theorem case2SliceAt13 : case2RowBlockSlice 13 = case2R13 := by
  change (case2RowAt.drop 351).take 32 = case2R13
  rw [case2RDrop13]
  exact List.take_left' (l₂ := case2RTail14) case2RLen13
#print axioms case2SliceAt13

theorem case2SliceAt14 : case2RowBlockSlice 14 = case2R14 := by
  change (case2RowAt.drop 383).take 23 = case2R14
  rw [case2RDrop14]
  exact List.take_left' (l₂ := case2RTail15) case2RLen14
#print axioms case2SliceAt14

theorem case2SliceAt15 : case2RowBlockSlice 15 = case2R15 := by
  change (case2RowAt.drop 406).take 11 = case2R15
  rw [case2RDrop15]
  exact List.take_left' (l₂ := case2RTail16) case2RLen15
#print axioms case2SliceAt15

theorem case2SliceAt16 : case2RowBlockSlice 16 = case2R16 := by
  change (case2RowAt.drop 417).take 8 = case2R16
  rw [case2RDrop16]
  exact List.take_left' (l₂ := case2RTail17) case2RLen16
#print axioms case2SliceAt16

theorem case2SliceAt17 : case2RowBlockSlice 17 = case2R17 := by
  change (case2RowAt.drop 425).take 7 = case2R17
  rw [case2RDrop17]
  exact List.take_left' (l₂ := case2RTail18) case2RLen17
#print axioms case2SliceAt17

theorem case2SliceAt18 : case2RowBlockSlice 18 = case2R18 := by
  change (case2RowAt.drop 432).take 9 = case2R18
  rw [case2RDrop18]
  exact List.take_left' (l₂ := case2RTail19) case2RLen18
#print axioms case2SliceAt18

theorem case2SliceAt19 : case2RowBlockSlice 19 = case2R19 := by
  change (case2RowAt.drop 441).take 14 = case2R19
  rw [case2RDrop19]
  exact List.take_left' (l₂ := case2RTail20) case2RLen19
#print axioms case2SliceAt19

theorem case2SliceAt20 : case2RowBlockSlice 20 = case2R20 := by
  change (case2RowAt.drop 455).take 22 = case2R20
  rw [case2RDrop20]
  exact List.take_left' (l₂ := case2RTail21) case2RLen20
#print axioms case2SliceAt20

theorem case2SliceAt21 : case2RowBlockSlice 21 = case2R21 := by
  change (case2RowAt.drop 477).take 14 = case2R21
  rw [case2RDrop21]
  exact List.take_left' (l₂ := case2RTail22) case2RLen21
#print axioms case2SliceAt21

theorem case2SliceAt22 : case2RowBlockSlice 22 = case2R22 := by
  change (case2RowAt.drop 491).take 7 = case2R22
  rw [case2RDrop22]
  exact List.take_left' (l₂ := case2RTail23) case2RLen22
#print axioms case2SliceAt22

theorem case2SliceAt23 : case2RowBlockSlice 23 = case2R23 := by
  change (case2RowAt.drop 498).take 4 = case2R23
  rw [case2RDrop23]
  exact List.take_left' (l₂ := case2RTail24) case2RLen23
#print axioms case2SliceAt23

theorem case2SliceAt24 : case2RowBlockSlice 24 = case2R24 := by
  change (case2RowAt.drop 502).take 4 = case2R24
  rw [case2RDrop24]
  exact List.take_left' (l₂ := case2RTail25) case2RLen24
#print axioms case2SliceAt24

theorem case2SliceAt25 : case2RowBlockSlice 25 = case2R25 := by
  change (case2RowAt.drop 506).take 6 = case2R25
  rw [case2RDrop25]
  exact List.take_left' (l₂ := case2RTail26) case2RLen25
#print axioms case2SliceAt25

theorem case2SliceAt26 : case2RowBlockSlice 26 = case2R26 := by
  change (case2RowAt.drop 512).take 9 = case2R26
  rw [case2RDrop26]
  exact List.take_left' (l₂ := case2RTail27) case2RLen26
#print axioms case2SliceAt26

theorem case2SliceAt27 : case2RowBlockSlice 27 = case2R27 := by
  change (case2RowAt.drop 521).take 14 = case2R27
  rw [case2RDrop27]
  exact List.take_left' (l₂ := case2RTail28) case2RLen27
#print axioms case2SliceAt27

theorem case2SliceAt28 : case2RowBlockSlice 28 = case2R28 := by
  change (case2RowAt.drop 535).take 10 = case2R28
  rw [case2RDrop28]
  exact List.take_left' (l₂ := case2RTail29) case2RLen28
#print axioms case2SliceAt28

theorem case2SliceAt29 : case2RowBlockSlice 29 = case2R29 := by
  change (case2RowAt.drop 545).take 4 = case2R29
  rw [case2RDrop29]
  exact List.take_left' (l₂ := case2RTail30) case2RLen29
#print axioms case2SliceAt29

theorem case2SliceAt30 : case2RowBlockSlice 30 = case2R30 := by
  change (case2RowAt.drop 549).take 2 = case2R30
  rw [case2RDrop30]
  exact List.take_left' (l₂ := case2RTail31) case2RLen30
#print axioms case2SliceAt30

theorem case2SliceAt31 : case2RowBlockSlice 31 = case2R31 := by
  change (case2RowAt.drop 551).take 2 = case2R31
  rw [case2RDrop31]
  exact List.take_left' (l₂ := case2RTail32) case2RLen31
#print axioms case2SliceAt31

theorem case2SliceAt32 : case2RowBlockSlice 32 = case2R32 := by
  change (case2RowAt.drop 553).take 4 = case2R32
  rw [case2RDrop32]
  exact List.take_left' (l₂ := case2RTail33) case2RLen32
#print axioms case2SliceAt32

theorem case2SliceAt33 : case2RowBlockSlice 33 = case2R33 := by
  change (case2RowAt.drop 557).take 6 = case2R33
  rw [case2RDrop33]
  exact List.take_left' (l₂ := case2RTail34) case2RLen33
#print axioms case2SliceAt33

theorem case2SliceAt34 : case2RowBlockSlice 34 = case2R34 := by
  change (case2RowAt.drop 563).take 10 = case2R34
  rw [case2RDrop34]
  exact List.take_left' (l₂ := case2RTail35) case2RLen34
#print axioms case2SliceAt34

theorem case2SliceAt35 : case2RowBlockSlice 35 = case2R35 := by
  change (case2RowAt.drop 573).take 6 = case2R35
  rw [case2RDrop35]
  exact List.take_left' (l₂ := case2RTail36) case2RLen35
#print axioms case2SliceAt35

theorem case2SliceAt36 : case2RowBlockSlice 36 = case2R36 := by
  change (case2RowAt.drop 579).take 2 = case2R36
  rw [case2RDrop36]
  exact List.take_left' (l₂ := case2RTail37) case2RLen36
#print axioms case2SliceAt36

theorem case2SliceAt37 : case2RowBlockSlice 37 = case2R37 := by
  change (case2RowAt.drop 581).take 0 = case2R37
  rw [case2RDrop37]
  exact List.take_left' (l₂ := case2RTail38) case2RLen37
#print axioms case2SliceAt37

theorem case2SliceAt38 : case2RowBlockSlice 38 = case2R38 := by
  change (case2RowAt.drop 581).take 1 = case2R38
  rw [case2RDrop38]
  exact List.take_left' (l₂ := case2RTail39) case2RLen38
#print axioms case2SliceAt38

theorem case2SliceAt39 : case2RowBlockSlice 39 = case2R39 := by
  change (case2RowAt.drop 582).take 2 = case2R39
  rw [case2RDrop39]
  exact List.take_left' (l₂ := case2RTail40) case2RLen39
#print axioms case2SliceAt39

theorem case2SliceAt40 : case2RowBlockSlice 40 = case2R40 := by
  change (case2RowAt.drop 584).take 4 = case2R40
  rw [case2RDrop40]
  exact List.take_left' (l₂ := case2RTail41) case2RLen40
#print axioms case2SliceAt40

theorem case2SliceAt41 : case2RowBlockSlice 41 = case2R41 := by
  change (case2RowAt.drop 588).take 6 = case2R41
  rw [case2RDrop41]
  exact List.take_left' (l₂ := case2RTail42) case2RLen41
#print axioms case2SliceAt41

theorem case2SliceAt42 : case2RowBlockSlice 42 = case2R42 := by
  change (case2RowAt.drop 594).take 4 = case2R42
  rw [case2RDrop42]
  exact List.take_left' (l₂ := case2RTail43) case2RLen42
#print axioms case2SliceAt42

theorem case2SliceAt43 : case2RowBlockSlice 43 = case2R43 := by
  change (case2RowAt.drop 598).take 1 = case2R43
  rw [case2RDrop43]
  exact List.take_left' (l₂ := case2RTail44) case2RLen43
#print axioms case2SliceAt43

theorem case2SliceAt44 : case2RowBlockSlice 44 = case2R44 := by
  change (case2RowAt.drop 599).take 0 = case2R44
  rw [case2RDrop44]
  exact List.take_left' (l₂ := case2RTail45) case2RLen44
#print axioms case2SliceAt44

theorem case2SliceAt45 : case2RowBlockSlice 45 = case2R45 := by
  change (case2RowAt.drop 599).take 0 = case2R45
  rw [case2RDrop45]
  exact List.take_left' (l₂ := case2RTail46) case2RLen45
#print axioms case2SliceAt45

theorem case2SliceAt46 : case2RowBlockSlice 46 = case2R46 := by
  change (case2RowAt.drop 599).take 1 = case2R46
  rw [case2RDrop46]
  exact List.take_left' (l₂ := case2RTail47) case2RLen46
#print axioms case2SliceAt46

theorem case2SliceAt47 : case2RowBlockSlice 47 = case2R47 := by
  change (case2RowAt.drop 600).take 2 = case2R47
  rw [case2RDrop47]
  exact List.take_left' (l₂ := case2RTail48) case2RLen47
#print axioms case2SliceAt47

theorem case2SliceAt48 : case2RowBlockSlice 48 = case2R48 := by
  change (case2RowAt.drop 602).take 4 = case2R48
  rw [case2RDrop48]
  exact List.take_left' (l₂ := case2RTail49) case2RLen48
#print axioms case2SliceAt48

theorem case2SliceAt49 : case2RowBlockSlice 49 = case2R49 := by
  change (case2RowAt.drop 606).take 2 = case2R49
  rw [case2RDrop49]
  exact List.take_left' (l₂ := case2RTail50) case2RLen49
#print axioms case2SliceAt49

theorem case2SliceAt50 : case2RowBlockSlice 50 = case2R50 := by
  change (case2RowAt.drop 608).take 0 = case2R50
  rw [case2RDrop50]
  exact List.take_left' (l₂ := case2RTail51) case2RLen50
#print axioms case2SliceAt50

theorem case2SliceAt51 : case2RowBlockSlice 51 = case2R51 := by
  change (case2RowAt.drop 608).take 0 = case2R51
  rw [case2RDrop51]
  exact List.take_left' (l₂ := case2RTail52) case2RLen51
#print axioms case2SliceAt51

theorem case2SliceAt52 : case2RowBlockSlice 52 = case2R52 := by
  change (case2RowAt.drop 608).take 0 = case2R52
  rw [case2RDrop52]
  exact List.take_left' (l₂ := case2RTail53) case2RLen52
#print axioms case2SliceAt52

theorem case2SliceAt53 : case2RowBlockSlice 53 = case2R53 := by
  change (case2RowAt.drop 608).take 0 = case2R53
  rw [case2RDrop53]
  exact List.take_left' (l₂ := case2RTail54) case2RLen53
#print axioms case2SliceAt53

theorem case2SliceAt54 : case2RowBlockSlice 54 = case2R54 := by
  change (case2RowAt.drop 608).take 1 = case2R54
  rw [case2RDrop54]
  exact List.take_left' (l₂ := case2RTail55) case2RLen54
#print axioms case2SliceAt54

theorem case2SliceAt55 : case2RowBlockSlice 55 = case2R55 := by
  change (case2RowAt.drop 609).take 2 = case2R55
  rw [case2RDrop55]
  exact List.take_left' (l₂ := case2RTail56) case2RLen55
#print axioms case2SliceAt55

theorem case2SliceAt56 : case2RowBlockSlice 56 = case2R56 := by
  change (case2RowAt.drop 611).take 1 = case2R56
  rw [case2RDrop56]
  exact List.take_left' (l₂ := case2RTail57) case2RLen56
#print axioms case2SliceAt56

theorem case2SliceAt57 : case2RowBlockSlice 57 = case2R57 := by
  change (case2RowAt.drop 612).take 0 = case2R57
  rw [case2RDrop57]
  exact List.take_left' (l₂ := case2RTail58) case2RLen57
#print axioms case2SliceAt57

theorem case2SliceAt58 : case2RowBlockSlice 58 = case2R58 := by
  change (case2RowAt.drop 612).take 0 = case2R58
  rw [case2RDrop58]
  exact List.take_left' (l₂ := case2RTail59) case2RLen58
#print axioms case2SliceAt58

theorem case2SliceAt59 : case2RowBlockSlice 59 = case2R59 := by
  change (case2RowAt.drop 612).take 0 = case2R59
  rw [case2RDrop59]
  exact List.take_left' (l₂ := case2RTail60) case2RLen59
#print axioms case2SliceAt59

theorem case2SliceAt60 : case2RowBlockSlice 60 = case2R60 := by
  change (case2RowAt.drop 612).take 0 = case2R60
  rw [case2RDrop60]
  exact List.take_left' (l₂ := case2RTail61) case2RLen60
#print axioms case2SliceAt60

theorem case2SliceAt61 : case2RowBlockSlice 61 = case2R61 := by
  change (case2RowAt.drop 612).take 0 = case2R61
  rw [case2RDrop61]
  exact List.take_left' (l₂ := case2RTail62) case2RLen61
#print axioms case2SliceAt61

theorem case2SliceAt62 : case2RowBlockSlice 62 = case2R62 := by
  change (case2RowAt.drop 612).take 1 = case2R62
  rw [case2RDrop62]
  exact List.take_left' (l₂ := case2RTail63) case2RLen62
#print axioms case2SliceAt62

theorem case2SliceAt63 : case2RowBlockSlice 63 = case2R63 := by
  change (case2RowAt.drop 613).take 55 = case2R63
  rw [case2RDrop63]
  exact List.take_left' (l₂ := case2RTail64) case2RLen63
#print axioms case2SliceAt63

theorem case2SliceAt64 : case2RowBlockSlice 64 = case2R64 := by
  change (case2RowAt.drop 668).take 31 = case2R64
  rw [case2RDrop64]
  exact List.take_left' (l₂ := case2RTail65) case2RLen64
#print axioms case2SliceAt64

theorem case2SliceAt65 : case2RowBlockSlice 65 = case2R65 := by
  change (case2RowAt.drop 699).take 22 = case2R65
  rw [case2RDrop65]
  exact List.take_left' (l₂ := case2RTail66) case2RLen65
#print axioms case2SliceAt65

theorem case2SliceAt66 : case2RowBlockSlice 66 = case2R66 := by
  change (case2RowAt.drop 721).take 20 = case2R66
  rw [case2RDrop66]
  exact List.take_left' (l₂ := case2RTail67) case2RLen66
#print axioms case2SliceAt66

theorem case2SliceAt67 : case2RowBlockSlice 67 = case2R67 := by
  change (case2RowAt.drop 741).take 25 = case2R67
  rw [case2RDrop67]
  exact List.take_left' (l₂ := case2RTail68) case2RLen67
#print axioms case2SliceAt67

theorem case2SliceAt68 : case2RowBlockSlice 68 = case2R68 := by
  change (case2RowAt.drop 766).take 35 = case2R68
  rw [case2RDrop68]
  exact List.take_left' (l₂ := case2RTail69) case2RLen68
#print axioms case2SliceAt68

theorem case2SliceAt69 : case2RowBlockSlice 69 = case2R69 := by
  change (case2RowAt.drop 801).take 51 = case2R69
  rw [case2RDrop69]
  exact List.take_left' (l₂ := case2RTail70) case2RLen69
#print axioms case2SliceAt69

theorem case2SliceAt70 : case2RowBlockSlice 70 = case2R70 := by
  change (case2RowAt.drop 852).take 34 = case2R70
  rw [case2RDrop70]
  exact List.take_left' (l₂ := case2RTail71) case2RLen70
#print axioms case2SliceAt70

theorem case2SliceAt71 : case2RowBlockSlice 71 = case2R71 := by
  change (case2RowAt.drop 886).take 18 = case2R71
  rw [case2RDrop71]
  exact List.take_left' (l₂ := case2RTail72) case2RLen71
#print axioms case2SliceAt71

theorem case2SliceAt72 : case2RowBlockSlice 72 = case2R72 := by
  change (case2RowAt.drop 904).take 12 = case2R72
  rw [case2RDrop72]
  exact List.take_left' (l₂ := case2RTail73) case2RLen72
#print axioms case2SliceAt72

theorem case2SliceAt73 : case2RowBlockSlice 73 = case2R73 := by
  change (case2RowAt.drop 916).take 12 = case2R73
  rw [case2RDrop73]
  exact List.take_left' (l₂ := case2RTail74) case2RLen73
#print axioms case2SliceAt73

theorem case2SliceAt74 : case2RowBlockSlice 74 = case2R74 := by
  change (case2RowAt.drop 928).take 14 = case2R74
  rw [case2RDrop74]
  exact List.take_left' (l₂ := case2RTail75) case2RLen74
#print axioms case2SliceAt74

theorem case2SliceAt75 : case2RowBlockSlice 75 = case2R75 := by
  change (case2RowAt.drop 942).take 22 = case2R75
  rw [case2RDrop75]
  exact List.take_left' (l₂ := case2RTail76) case2RLen75
#print axioms case2SliceAt75

theorem case2SliceAt76 : case2RowBlockSlice 76 = case2R76 := by
  change (case2RowAt.drop 964).take 32 = case2R76
  rw [case2RDrop76]
  exact List.take_left' (l₂ := case2RTail77) case2RLen76
#print axioms case2SliceAt76

theorem case2SliceAt77 : case2RowBlockSlice 77 = case2R77 := by
  change (case2RowAt.drop 996).take 23 = case2R77
  rw [case2RDrop77]
  exact List.take_left' (l₂ := case2RTail78) case2RLen77
#print axioms case2SliceAt77

theorem case2SliceAt78 : case2RowBlockSlice 78 = case2R78 := by
  change (case2RowAt.drop 1019).take 11 = case2R78
  rw [case2RDrop78]
  exact List.take_left' (l₂ := case2RTail79) case2RLen78
#print axioms case2SliceAt78

theorem case2SliceAt79 : case2RowBlockSlice 79 = case2R79 := by
  change (case2RowAt.drop 1030).take 8 = case2R79
  rw [case2RDrop79]
  exact List.take_left' (l₂ := case2RTail80) case2RLen79
#print axioms case2SliceAt79

theorem case2SliceAt80 : case2RowBlockSlice 80 = case2R80 := by
  change (case2RowAt.drop 1038).take 7 = case2R80
  rw [case2RDrop80]
  exact List.take_left' (l₂ := case2RTail81) case2RLen80
#print axioms case2SliceAt80

theorem case2SliceAt81 : case2RowBlockSlice 81 = case2R81 := by
  change (case2RowAt.drop 1045).take 9 = case2R81
  rw [case2RDrop81]
  exact List.take_left' (l₂ := case2RTail82) case2RLen81
#print axioms case2SliceAt81

theorem case2SliceAt82 : case2RowBlockSlice 82 = case2R82 := by
  change (case2RowAt.drop 1054).take 14 = case2R82
  rw [case2RDrop82]
  exact List.take_left' (l₂ := case2RTail83) case2RLen82
#print axioms case2SliceAt82

theorem case2SliceAt83 : case2RowBlockSlice 83 = case2R83 := by
  change (case2RowAt.drop 1068).take 22 = case2R83
  rw [case2RDrop83]
  exact List.take_left' (l₂ := case2RTail84) case2RLen83
#print axioms case2SliceAt83

theorem case2SliceAt84 : case2RowBlockSlice 84 = case2R84 := by
  change (case2RowAt.drop 1090).take 14 = case2R84
  rw [case2RDrop84]
  exact List.take_left' (l₂ := case2RTail85) case2RLen84
#print axioms case2SliceAt84

theorem case2SliceAt85 : case2RowBlockSlice 85 = case2R85 := by
  change (case2RowAt.drop 1104).take 7 = case2R85
  rw [case2RDrop85]
  exact List.take_left' (l₂ := case2RTail86) case2RLen85
#print axioms case2SliceAt85

theorem case2SliceAt86 : case2RowBlockSlice 86 = case2R86 := by
  change (case2RowAt.drop 1111).take 4 = case2R86
  rw [case2RDrop86]
  exact List.take_left' (l₂ := case2RTail87) case2RLen86
#print axioms case2SliceAt86

theorem case2SliceAt87 : case2RowBlockSlice 87 = case2R87 := by
  change (case2RowAt.drop 1115).take 4 = case2R87
  rw [case2RDrop87]
  exact List.take_left' (l₂ := case2RTail88) case2RLen87
#print axioms case2SliceAt87

theorem case2SliceAt88 : case2RowBlockSlice 88 = case2R88 := by
  change (case2RowAt.drop 1119).take 6 = case2R88
  rw [case2RDrop88]
  exact List.take_left' (l₂ := case2RTail89) case2RLen88
#print axioms case2SliceAt88

theorem case2SliceAt89 : case2RowBlockSlice 89 = case2R89 := by
  change (case2RowAt.drop 1125).take 9 = case2R89
  rw [case2RDrop89]
  exact List.take_left' (l₂ := case2RTail90) case2RLen89
#print axioms case2SliceAt89

theorem case2SliceAt90 : case2RowBlockSlice 90 = case2R90 := by
  change (case2RowAt.drop 1134).take 14 = case2R90
  rw [case2RDrop90]
  exact List.take_left' (l₂ := case2RTail91) case2RLen90
#print axioms case2SliceAt90

theorem case2SliceAt91 : case2RowBlockSlice 91 = case2R91 := by
  change (case2RowAt.drop 1148).take 10 = case2R91
  rw [case2RDrop91]
  exact List.take_left' (l₂ := case2RTail92) case2RLen91
#print axioms case2SliceAt91

theorem case2SliceAt92 : case2RowBlockSlice 92 = case2R92 := by
  change (case2RowAt.drop 1158).take 4 = case2R92
  rw [case2RDrop92]
  exact List.take_left' (l₂ := case2RTail93) case2RLen92
#print axioms case2SliceAt92

theorem case2SliceAt93 : case2RowBlockSlice 93 = case2R93 := by
  change (case2RowAt.drop 1162).take 2 = case2R93
  rw [case2RDrop93]
  exact List.take_left' (l₂ := case2RTail94) case2RLen93
#print axioms case2SliceAt93

theorem case2SliceAt94 : case2RowBlockSlice 94 = case2R94 := by
  change (case2RowAt.drop 1164).take 2 = case2R94
  rw [case2RDrop94]
  exact List.take_left' (l₂ := case2RTail95) case2RLen94
#print axioms case2SliceAt94

theorem case2SliceAt95 : case2RowBlockSlice 95 = case2R95 := by
  change (case2RowAt.drop 1166).take 4 = case2R95
  rw [case2RDrop95]
  exact List.take_left' (l₂ := case2RTail96) case2RLen95
#print axioms case2SliceAt95

theorem case2SliceAt96 : case2RowBlockSlice 96 = case2R96 := by
  change (case2RowAt.drop 1170).take 6 = case2R96
  rw [case2RDrop96]
  exact List.take_left' (l₂ := case2RTail97) case2RLen96
#print axioms case2SliceAt96

theorem case2SliceAt97 : case2RowBlockSlice 97 = case2R97 := by
  change (case2RowAt.drop 1176).take 10 = case2R97
  rw [case2RDrop97]
  exact List.take_left' (l₂ := case2RTail98) case2RLen97
#print axioms case2SliceAt97

theorem case2SliceAt98 : case2RowBlockSlice 98 = case2R98 := by
  change (case2RowAt.drop 1186).take 6 = case2R98
  rw [case2RDrop98]
  exact List.take_left' (l₂ := case2RTail99) case2RLen98
#print axioms case2SliceAt98

theorem case2SliceAt99 : case2RowBlockSlice 99 = case2R99 := by
  change (case2RowAt.drop 1192).take 2 = case2R99
  rw [case2RDrop99]
  exact List.take_left' (l₂ := case2RTail100) case2RLen99
#print axioms case2SliceAt99

theorem case2SliceAt100 : case2RowBlockSlice 100 = case2R100 := by
  change (case2RowAt.drop 1194).take 0 = case2R100
  rw [case2RDrop100]
  exact List.take_left' (l₂ := case2RTail101) case2RLen100
#print axioms case2SliceAt100

theorem case2SliceAt101 : case2RowBlockSlice 101 = case2R101 := by
  change (case2RowAt.drop 1194).take 1 = case2R101
  rw [case2RDrop101]
  exact List.take_left' (l₂ := case2RTail102) case2RLen101
#print axioms case2SliceAt101

theorem case2SliceAt102 : case2RowBlockSlice 102 = case2R102 := by
  change (case2RowAt.drop 1195).take 2 = case2R102
  rw [case2RDrop102]
  exact List.take_left' (l₂ := case2RTail103) case2RLen102
#print axioms case2SliceAt102

theorem case2SliceAt103 : case2RowBlockSlice 103 = case2R103 := by
  change (case2RowAt.drop 1197).take 4 = case2R103
  rw [case2RDrop103]
  exact List.take_left' (l₂ := case2RTail104) case2RLen103
#print axioms case2SliceAt103

theorem case2SliceAt104 : case2RowBlockSlice 104 = case2R104 := by
  change (case2RowAt.drop 1201).take 6 = case2R104
  rw [case2RDrop104]
  exact List.take_left' (l₂ := case2RTail105) case2RLen104
#print axioms case2SliceAt104

theorem case2SliceAt105 : case2RowBlockSlice 105 = case2R105 := by
  change (case2RowAt.drop 1207).take 4 = case2R105
  rw [case2RDrop105]
  exact List.take_left' (l₂ := case2RTail106) case2RLen105
#print axioms case2SliceAt105

theorem case2SliceAt106 : case2RowBlockSlice 106 = case2R106 := by
  change (case2RowAt.drop 1211).take 1 = case2R106
  rw [case2RDrop106]
  exact List.take_left' (l₂ := case2RTail107) case2RLen106
#print axioms case2SliceAt106

theorem case2SliceAt107 : case2RowBlockSlice 107 = case2R107 := by
  change (case2RowAt.drop 1212).take 0 = case2R107
  rw [case2RDrop107]
  exact List.take_left' (l₂ := case2RTail108) case2RLen107
#print axioms case2SliceAt107

theorem case2SliceAt108 : case2RowBlockSlice 108 = case2R108 := by
  change (case2RowAt.drop 1212).take 0 = case2R108
  rw [case2RDrop108]
  exact List.take_left' (l₂ := case2RTail109) case2RLen108
#print axioms case2SliceAt108

theorem case2SliceAt109 : case2RowBlockSlice 109 = case2R109 := by
  change (case2RowAt.drop 1212).take 1 = case2R109
  rw [case2RDrop109]
  exact List.take_left' (l₂ := case2RTail110) case2RLen109
#print axioms case2SliceAt109

theorem case2SliceAt110 : case2RowBlockSlice 110 = case2R110 := by
  change (case2RowAt.drop 1213).take 2 = case2R110
  rw [case2RDrop110]
  exact List.take_left' (l₂ := case2RTail111) case2RLen110
#print axioms case2SliceAt110

theorem case2SliceAt111 : case2RowBlockSlice 111 = case2R111 := by
  change (case2RowAt.drop 1215).take 4 = case2R111
  rw [case2RDrop111]
  exact List.take_left' (l₂ := case2RTail112) case2RLen111
#print axioms case2SliceAt111

theorem case2SliceAt112 : case2RowBlockSlice 112 = case2R112 := by
  change (case2RowAt.drop 1219).take 2 = case2R112
  rw [case2RDrop112]
  exact List.take_left' (l₂ := case2RTail113) case2RLen112
#print axioms case2SliceAt112

theorem case2SliceAt113 : case2RowBlockSlice 113 = case2R113 := by
  change (case2RowAt.drop 1221).take 0 = case2R113
  rw [case2RDrop113]
  exact List.take_left' (l₂ := case2RTail114) case2RLen113
#print axioms case2SliceAt113

theorem case2SliceAt114 : case2RowBlockSlice 114 = case2R114 := by
  change (case2RowAt.drop 1221).take 0 = case2R114
  rw [case2RDrop114]
  exact List.take_left' (l₂ := case2RTail115) case2RLen114
#print axioms case2SliceAt114

theorem case2SliceAt115 : case2RowBlockSlice 115 = case2R115 := by
  change (case2RowAt.drop 1221).take 0 = case2R115
  rw [case2RDrop115]
  exact List.take_left' (l₂ := case2RTail116) case2RLen115
#print axioms case2SliceAt115

theorem case2SliceAt116 : case2RowBlockSlice 116 = case2R116 := by
  change (case2RowAt.drop 1221).take 0 = case2R116
  rw [case2RDrop116]
  exact List.take_left' (l₂ := case2RTail117) case2RLen116
#print axioms case2SliceAt116

theorem case2SliceAt117 : case2RowBlockSlice 117 = case2R117 := by
  change (case2RowAt.drop 1221).take 1 = case2R117
  rw [case2RDrop117]
  exact List.take_left' (l₂ := case2RTail118) case2RLen117
#print axioms case2SliceAt117

theorem case2SliceAt118 : case2RowBlockSlice 118 = case2R118 := by
  change (case2RowAt.drop 1222).take 2 = case2R118
  rw [case2RDrop118]
  exact List.take_left' (l₂ := case2RTail119) case2RLen118
#print axioms case2SliceAt118

theorem case2SliceAt119 : case2RowBlockSlice 119 = case2R119 := by
  change (case2RowAt.drop 1224).take 1 = case2R119
  rw [case2RDrop119]
  exact List.take_left' (l₂ := case2RTail120) case2RLen119
#print axioms case2SliceAt119

theorem case2SliceAt120 : case2RowBlockSlice 120 = case2R120 := by
  change (case2RowAt.drop 1225).take 0 = case2R120
  rw [case2RDrop120]
  exact List.take_left' (l₂ := case2RTail121) case2RLen120
#print axioms case2SliceAt120

theorem case2SliceAt121 : case2RowBlockSlice 121 = case2R121 := by
  change (case2RowAt.drop 1225).take 0 = case2R121
  rw [case2RDrop121]
  exact List.take_left' (l₂ := case2RTail122) case2RLen121
#print axioms case2SliceAt121

theorem case2SliceAt122 : case2RowBlockSlice 122 = case2R122 := by
  change (case2RowAt.drop 1225).take 0 = case2R122
  rw [case2RDrop122]
  exact List.take_left' (l₂ := case2RTail123) case2RLen122
#print axioms case2SliceAt122

theorem case2SliceAt123 : case2RowBlockSlice 123 = case2R123 := by
  change (case2RowAt.drop 1225).take 0 = case2R123
  rw [case2RDrop123]
  exact List.take_left' (l₂ := case2RTail124) case2RLen123
#print axioms case2SliceAt123

theorem case2SliceAt124 : case2RowBlockSlice 124 = case2R124 := by
  change (case2RowAt.drop 1225).take 0 = case2R124
  rw [case2RDrop124]
  exact List.take_left' (l₂ := case2RTail125) case2RLen124
#print axioms case2SliceAt124

theorem case2SliceAt125 : case2RowBlockSlice 125 = case2R125 := by
  change (case2RowAt.drop 1225).take 1 = case2R125
  rw [case2RDrop125]
  exact List.take_left' (l₂ := case2RTail126) case2RLen125
#print axioms case2SliceAt125

theorem case2PortCover0 : (List.range 0).flatMap case2RowBlockSlice ++ case2RTail0 = case2RowAt := rfl
#print axioms case2PortCover0

theorem case2PortCover1 : (List.range 1).flatMap case2RowBlockSlice ++ case2RTail1 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R0 case2RTail1 0 case2PortCover0 case2SliceAt0
#print axioms case2PortCover1

theorem case2PortCover2 : (List.range 2).flatMap case2RowBlockSlice ++ case2RTail2 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R1 case2RTail2 1 case2PortCover1 case2SliceAt1
#print axioms case2PortCover2

theorem case2PortCover3 : (List.range 3).flatMap case2RowBlockSlice ++ case2RTail3 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R2 case2RTail3 2 case2PortCover2 case2SliceAt2
#print axioms case2PortCover3

theorem case2PortCover4 : (List.range 4).flatMap case2RowBlockSlice ++ case2RTail4 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R3 case2RTail4 3 case2PortCover3 case2SliceAt3
#print axioms case2PortCover4

theorem case2PortCover5 : (List.range 5).flatMap case2RowBlockSlice ++ case2RTail5 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R4 case2RTail5 4 case2PortCover4 case2SliceAt4
#print axioms case2PortCover5

theorem case2PortCover6 : (List.range 6).flatMap case2RowBlockSlice ++ case2RTail6 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R5 case2RTail6 5 case2PortCover5 case2SliceAt5
#print axioms case2PortCover6

theorem case2PortCover7 : (List.range 7).flatMap case2RowBlockSlice ++ case2RTail7 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R6 case2RTail7 6 case2PortCover6 case2SliceAt6
#print axioms case2PortCover7

theorem case2PortCover8 : (List.range 8).flatMap case2RowBlockSlice ++ case2RTail8 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R7 case2RTail8 7 case2PortCover7 case2SliceAt7
#print axioms case2PortCover8

theorem case2PortCover9 : (List.range 9).flatMap case2RowBlockSlice ++ case2RTail9 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R8 case2RTail9 8 case2PortCover8 case2SliceAt8
#print axioms case2PortCover9

theorem case2PortCover10 : (List.range 10).flatMap case2RowBlockSlice ++ case2RTail10 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R9 case2RTail10 9 case2PortCover9 case2SliceAt9
#print axioms case2PortCover10

theorem case2PortCover11 : (List.range 11).flatMap case2RowBlockSlice ++ case2RTail11 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R10 case2RTail11 10 case2PortCover10 case2SliceAt10
#print axioms case2PortCover11

theorem case2PortCover12 : (List.range 12).flatMap case2RowBlockSlice ++ case2RTail12 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R11 case2RTail12 11 case2PortCover11 case2SliceAt11
#print axioms case2PortCover12

theorem case2PortCover13 : (List.range 13).flatMap case2RowBlockSlice ++ case2RTail13 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R12 case2RTail13 12 case2PortCover12 case2SliceAt12
#print axioms case2PortCover13

theorem case2PortCover14 : (List.range 14).flatMap case2RowBlockSlice ++ case2RTail14 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R13 case2RTail14 13 case2PortCover13 case2SliceAt13
#print axioms case2PortCover14

theorem case2PortCover15 : (List.range 15).flatMap case2RowBlockSlice ++ case2RTail15 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R14 case2RTail15 14 case2PortCover14 case2SliceAt14
#print axioms case2PortCover15

theorem case2PortCover16 : (List.range 16).flatMap case2RowBlockSlice ++ case2RTail16 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R15 case2RTail16 15 case2PortCover15 case2SliceAt15
#print axioms case2PortCover16

theorem case2PortCover17 : (List.range 17).flatMap case2RowBlockSlice ++ case2RTail17 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R16 case2RTail17 16 case2PortCover16 case2SliceAt16
#print axioms case2PortCover17

theorem case2PortCover18 : (List.range 18).flatMap case2RowBlockSlice ++ case2RTail18 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R17 case2RTail18 17 case2PortCover17 case2SliceAt17
#print axioms case2PortCover18

theorem case2PortCover19 : (List.range 19).flatMap case2RowBlockSlice ++ case2RTail19 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R18 case2RTail19 18 case2PortCover18 case2SliceAt18
#print axioms case2PortCover19

theorem case2PortCover20 : (List.range 20).flatMap case2RowBlockSlice ++ case2RTail20 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R19 case2RTail20 19 case2PortCover19 case2SliceAt19
#print axioms case2PortCover20

theorem case2PortCover21 : (List.range 21).flatMap case2RowBlockSlice ++ case2RTail21 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R20 case2RTail21 20 case2PortCover20 case2SliceAt20
#print axioms case2PortCover21

theorem case2PortCover22 : (List.range 22).flatMap case2RowBlockSlice ++ case2RTail22 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R21 case2RTail22 21 case2PortCover21 case2SliceAt21
#print axioms case2PortCover22

theorem case2PortCover23 : (List.range 23).flatMap case2RowBlockSlice ++ case2RTail23 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R22 case2RTail23 22 case2PortCover22 case2SliceAt22
#print axioms case2PortCover23

theorem case2PortCover24 : (List.range 24).flatMap case2RowBlockSlice ++ case2RTail24 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R23 case2RTail24 23 case2PortCover23 case2SliceAt23
#print axioms case2PortCover24

theorem case2PortCover25 : (List.range 25).flatMap case2RowBlockSlice ++ case2RTail25 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R24 case2RTail25 24 case2PortCover24 case2SliceAt24
#print axioms case2PortCover25

theorem case2PortCover26 : (List.range 26).flatMap case2RowBlockSlice ++ case2RTail26 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R25 case2RTail26 25 case2PortCover25 case2SliceAt25
#print axioms case2PortCover26

theorem case2PortCover27 : (List.range 27).flatMap case2RowBlockSlice ++ case2RTail27 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R26 case2RTail27 26 case2PortCover26 case2SliceAt26
#print axioms case2PortCover27

theorem case2PortCover28 : (List.range 28).flatMap case2RowBlockSlice ++ case2RTail28 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R27 case2RTail28 27 case2PortCover27 case2SliceAt27
#print axioms case2PortCover28

theorem case2PortCover29 : (List.range 29).flatMap case2RowBlockSlice ++ case2RTail29 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R28 case2RTail29 28 case2PortCover28 case2SliceAt28
#print axioms case2PortCover29

theorem case2PortCover30 : (List.range 30).flatMap case2RowBlockSlice ++ case2RTail30 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R29 case2RTail30 29 case2PortCover29 case2SliceAt29
#print axioms case2PortCover30

theorem case2PortCover31 : (List.range 31).flatMap case2RowBlockSlice ++ case2RTail31 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R30 case2RTail31 30 case2PortCover30 case2SliceAt30
#print axioms case2PortCover31

theorem case2PortCover32 : (List.range 32).flatMap case2RowBlockSlice ++ case2RTail32 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R31 case2RTail32 31 case2PortCover31 case2SliceAt31
#print axioms case2PortCover32

theorem case2PortCover33 : (List.range 33).flatMap case2RowBlockSlice ++ case2RTail33 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R32 case2RTail33 32 case2PortCover32 case2SliceAt32
#print axioms case2PortCover33

theorem case2PortCover34 : (List.range 34).flatMap case2RowBlockSlice ++ case2RTail34 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R33 case2RTail34 33 case2PortCover33 case2SliceAt33
#print axioms case2PortCover34

theorem case2PortCover35 : (List.range 35).flatMap case2RowBlockSlice ++ case2RTail35 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R34 case2RTail35 34 case2PortCover34 case2SliceAt34
#print axioms case2PortCover35

theorem case2PortCover36 : (List.range 36).flatMap case2RowBlockSlice ++ case2RTail36 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R35 case2RTail36 35 case2PortCover35 case2SliceAt35
#print axioms case2PortCover36

theorem case2PortCover37 : (List.range 37).flatMap case2RowBlockSlice ++ case2RTail37 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R36 case2RTail37 36 case2PortCover36 case2SliceAt36
#print axioms case2PortCover37

theorem case2PortCover38 : (List.range 38).flatMap case2RowBlockSlice ++ case2RTail38 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R37 case2RTail38 37 case2PortCover37 case2SliceAt37
#print axioms case2PortCover38

theorem case2PortCover39 : (List.range 39).flatMap case2RowBlockSlice ++ case2RTail39 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R38 case2RTail39 38 case2PortCover38 case2SliceAt38
#print axioms case2PortCover39

theorem case2PortCover40 : (List.range 40).flatMap case2RowBlockSlice ++ case2RTail40 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R39 case2RTail40 39 case2PortCover39 case2SliceAt39
#print axioms case2PortCover40

theorem case2PortCover41 : (List.range 41).flatMap case2RowBlockSlice ++ case2RTail41 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R40 case2RTail41 40 case2PortCover40 case2SliceAt40
#print axioms case2PortCover41

theorem case2PortCover42 : (List.range 42).flatMap case2RowBlockSlice ++ case2RTail42 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R41 case2RTail42 41 case2PortCover41 case2SliceAt41
#print axioms case2PortCover42

theorem case2PortCover43 : (List.range 43).flatMap case2RowBlockSlice ++ case2RTail43 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R42 case2RTail43 42 case2PortCover42 case2SliceAt42
#print axioms case2PortCover43

theorem case2PortCover44 : (List.range 44).flatMap case2RowBlockSlice ++ case2RTail44 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R43 case2RTail44 43 case2PortCover43 case2SliceAt43
#print axioms case2PortCover44

theorem case2PortCover45 : (List.range 45).flatMap case2RowBlockSlice ++ case2RTail45 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R44 case2RTail45 44 case2PortCover44 case2SliceAt44
#print axioms case2PortCover45

theorem case2PortCover46 : (List.range 46).flatMap case2RowBlockSlice ++ case2RTail46 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R45 case2RTail46 45 case2PortCover45 case2SliceAt45
#print axioms case2PortCover46

theorem case2PortCover47 : (List.range 47).flatMap case2RowBlockSlice ++ case2RTail47 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R46 case2RTail47 46 case2PortCover46 case2SliceAt46
#print axioms case2PortCover47

theorem case2PortCover48 : (List.range 48).flatMap case2RowBlockSlice ++ case2RTail48 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R47 case2RTail48 47 case2PortCover47 case2SliceAt47
#print axioms case2PortCover48

theorem case2PortCover49 : (List.range 49).flatMap case2RowBlockSlice ++ case2RTail49 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R48 case2RTail49 48 case2PortCover48 case2SliceAt48
#print axioms case2PortCover49

theorem case2PortCover50 : (List.range 50).flatMap case2RowBlockSlice ++ case2RTail50 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R49 case2RTail50 49 case2PortCover49 case2SliceAt49
#print axioms case2PortCover50

theorem case2PortCover51 : (List.range 51).flatMap case2RowBlockSlice ++ case2RTail51 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R50 case2RTail51 50 case2PortCover50 case2SliceAt50
#print axioms case2PortCover51

theorem case2PortCover52 : (List.range 52).flatMap case2RowBlockSlice ++ case2RTail52 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R51 case2RTail52 51 case2PortCover51 case2SliceAt51
#print axioms case2PortCover52

theorem case2PortCover53 : (List.range 53).flatMap case2RowBlockSlice ++ case2RTail53 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R52 case2RTail53 52 case2PortCover52 case2SliceAt52
#print axioms case2PortCover53

theorem case2PortCover54 : (List.range 54).flatMap case2RowBlockSlice ++ case2RTail54 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R53 case2RTail54 53 case2PortCover53 case2SliceAt53
#print axioms case2PortCover54

theorem case2PortCover55 : (List.range 55).flatMap case2RowBlockSlice ++ case2RTail55 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R54 case2RTail55 54 case2PortCover54 case2SliceAt54
#print axioms case2PortCover55

theorem case2PortCover56 : (List.range 56).flatMap case2RowBlockSlice ++ case2RTail56 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R55 case2RTail56 55 case2PortCover55 case2SliceAt55
#print axioms case2PortCover56

theorem case2PortCover57 : (List.range 57).flatMap case2RowBlockSlice ++ case2RTail57 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R56 case2RTail57 56 case2PortCover56 case2SliceAt56
#print axioms case2PortCover57

theorem case2PortCover58 : (List.range 58).flatMap case2RowBlockSlice ++ case2RTail58 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R57 case2RTail58 57 case2PortCover57 case2SliceAt57
#print axioms case2PortCover58

theorem case2PortCover59 : (List.range 59).flatMap case2RowBlockSlice ++ case2RTail59 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R58 case2RTail59 58 case2PortCover58 case2SliceAt58
#print axioms case2PortCover59

theorem case2PortCover60 : (List.range 60).flatMap case2RowBlockSlice ++ case2RTail60 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R59 case2RTail60 59 case2PortCover59 case2SliceAt59
#print axioms case2PortCover60

theorem case2PortCover61 : (List.range 61).flatMap case2RowBlockSlice ++ case2RTail61 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R60 case2RTail61 60 case2PortCover60 case2SliceAt60
#print axioms case2PortCover61

theorem case2PortCover62 : (List.range 62).flatMap case2RowBlockSlice ++ case2RTail62 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R61 case2RTail62 61 case2PortCover61 case2SliceAt61
#print axioms case2PortCover62

theorem case2PortCover63 : (List.range 63).flatMap case2RowBlockSlice ++ case2RTail63 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R62 case2RTail63 62 case2PortCover62 case2SliceAt62
#print axioms case2PortCover63

theorem case2PortCover64 : (List.range 64).flatMap case2RowBlockSlice ++ case2RTail64 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R63 case2RTail64 63 case2PortCover63 case2SliceAt63
#print axioms case2PortCover64

theorem case2PortCover65 : (List.range 65).flatMap case2RowBlockSlice ++ case2RTail65 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R64 case2RTail65 64 case2PortCover64 case2SliceAt64
#print axioms case2PortCover65

theorem case2PortCover66 : (List.range 66).flatMap case2RowBlockSlice ++ case2RTail66 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R65 case2RTail66 65 case2PortCover65 case2SliceAt65
#print axioms case2PortCover66

theorem case2PortCover67 : (List.range 67).flatMap case2RowBlockSlice ++ case2RTail67 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R66 case2RTail67 66 case2PortCover66 case2SliceAt66
#print axioms case2PortCover67

theorem case2PortCover68 : (List.range 68).flatMap case2RowBlockSlice ++ case2RTail68 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R67 case2RTail68 67 case2PortCover67 case2SliceAt67
#print axioms case2PortCover68

theorem case2PortCover69 : (List.range 69).flatMap case2RowBlockSlice ++ case2RTail69 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R68 case2RTail69 68 case2PortCover68 case2SliceAt68
#print axioms case2PortCover69

theorem case2PortCover70 : (List.range 70).flatMap case2RowBlockSlice ++ case2RTail70 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R69 case2RTail70 69 case2PortCover69 case2SliceAt69
#print axioms case2PortCover70

theorem case2PortCover71 : (List.range 71).flatMap case2RowBlockSlice ++ case2RTail71 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R70 case2RTail71 70 case2PortCover70 case2SliceAt70
#print axioms case2PortCover71

theorem case2PortCover72 : (List.range 72).flatMap case2RowBlockSlice ++ case2RTail72 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R71 case2RTail72 71 case2PortCover71 case2SliceAt71
#print axioms case2PortCover72

theorem case2PortCover73 : (List.range 73).flatMap case2RowBlockSlice ++ case2RTail73 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R72 case2RTail73 72 case2PortCover72 case2SliceAt72
#print axioms case2PortCover73

theorem case2PortCover74 : (List.range 74).flatMap case2RowBlockSlice ++ case2RTail74 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R73 case2RTail74 73 case2PortCover73 case2SliceAt73
#print axioms case2PortCover74

theorem case2PortCover75 : (List.range 75).flatMap case2RowBlockSlice ++ case2RTail75 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R74 case2RTail75 74 case2PortCover74 case2SliceAt74
#print axioms case2PortCover75

theorem case2PortCover76 : (List.range 76).flatMap case2RowBlockSlice ++ case2RTail76 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R75 case2RTail76 75 case2PortCover75 case2SliceAt75
#print axioms case2PortCover76

theorem case2PortCover77 : (List.range 77).flatMap case2RowBlockSlice ++ case2RTail77 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R76 case2RTail77 76 case2PortCover76 case2SliceAt76
#print axioms case2PortCover77

theorem case2PortCover78 : (List.range 78).flatMap case2RowBlockSlice ++ case2RTail78 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R77 case2RTail78 77 case2PortCover77 case2SliceAt77
#print axioms case2PortCover78

theorem case2PortCover79 : (List.range 79).flatMap case2RowBlockSlice ++ case2RTail79 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R78 case2RTail79 78 case2PortCover78 case2SliceAt78
#print axioms case2PortCover79

theorem case2PortCover80 : (List.range 80).flatMap case2RowBlockSlice ++ case2RTail80 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R79 case2RTail80 79 case2PortCover79 case2SliceAt79
#print axioms case2PortCover80

theorem case2PortCover81 : (List.range 81).flatMap case2RowBlockSlice ++ case2RTail81 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R80 case2RTail81 80 case2PortCover80 case2SliceAt80
#print axioms case2PortCover81

theorem case2PortCover82 : (List.range 82).flatMap case2RowBlockSlice ++ case2RTail82 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R81 case2RTail82 81 case2PortCover81 case2SliceAt81
#print axioms case2PortCover82

theorem case2PortCover83 : (List.range 83).flatMap case2RowBlockSlice ++ case2RTail83 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R82 case2RTail83 82 case2PortCover82 case2SliceAt82
#print axioms case2PortCover83

theorem case2PortCover84 : (List.range 84).flatMap case2RowBlockSlice ++ case2RTail84 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R83 case2RTail84 83 case2PortCover83 case2SliceAt83
#print axioms case2PortCover84

theorem case2PortCover85 : (List.range 85).flatMap case2RowBlockSlice ++ case2RTail85 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R84 case2RTail85 84 case2PortCover84 case2SliceAt84
#print axioms case2PortCover85

theorem case2PortCover86 : (List.range 86).flatMap case2RowBlockSlice ++ case2RTail86 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R85 case2RTail86 85 case2PortCover85 case2SliceAt85
#print axioms case2PortCover86

theorem case2PortCover87 : (List.range 87).flatMap case2RowBlockSlice ++ case2RTail87 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R86 case2RTail87 86 case2PortCover86 case2SliceAt86
#print axioms case2PortCover87

theorem case2PortCover88 : (List.range 88).flatMap case2RowBlockSlice ++ case2RTail88 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R87 case2RTail88 87 case2PortCover87 case2SliceAt87
#print axioms case2PortCover88

theorem case2PortCover89 : (List.range 89).flatMap case2RowBlockSlice ++ case2RTail89 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R88 case2RTail89 88 case2PortCover88 case2SliceAt88
#print axioms case2PortCover89

theorem case2PortCover90 : (List.range 90).flatMap case2RowBlockSlice ++ case2RTail90 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R89 case2RTail90 89 case2PortCover89 case2SliceAt89
#print axioms case2PortCover90

theorem case2PortCover91 : (List.range 91).flatMap case2RowBlockSlice ++ case2RTail91 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R90 case2RTail91 90 case2PortCover90 case2SliceAt90
#print axioms case2PortCover91

theorem case2PortCover92 : (List.range 92).flatMap case2RowBlockSlice ++ case2RTail92 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R91 case2RTail92 91 case2PortCover91 case2SliceAt91
#print axioms case2PortCover92

theorem case2PortCover93 : (List.range 93).flatMap case2RowBlockSlice ++ case2RTail93 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R92 case2RTail93 92 case2PortCover92 case2SliceAt92
#print axioms case2PortCover93

theorem case2PortCover94 : (List.range 94).flatMap case2RowBlockSlice ++ case2RTail94 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R93 case2RTail94 93 case2PortCover93 case2SliceAt93
#print axioms case2PortCover94

theorem case2PortCover95 : (List.range 95).flatMap case2RowBlockSlice ++ case2RTail95 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R94 case2RTail95 94 case2PortCover94 case2SliceAt94
#print axioms case2PortCover95

theorem case2PortCover96 : (List.range 96).flatMap case2RowBlockSlice ++ case2RTail96 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R95 case2RTail96 95 case2PortCover95 case2SliceAt95
#print axioms case2PortCover96

theorem case2PortCover97 : (List.range 97).flatMap case2RowBlockSlice ++ case2RTail97 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R96 case2RTail97 96 case2PortCover96 case2SliceAt96
#print axioms case2PortCover97

theorem case2PortCover98 : (List.range 98).flatMap case2RowBlockSlice ++ case2RTail98 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R97 case2RTail98 97 case2PortCover97 case2SliceAt97
#print axioms case2PortCover98

theorem case2PortCover99 : (List.range 99).flatMap case2RowBlockSlice ++ case2RTail99 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R98 case2RTail99 98 case2PortCover98 case2SliceAt98
#print axioms case2PortCover99

theorem case2PortCover100 : (List.range 100).flatMap case2RowBlockSlice ++ case2RTail100 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R99 case2RTail100 99 case2PortCover99 case2SliceAt99
#print axioms case2PortCover100

theorem case2PortCover101 : (List.range 101).flatMap case2RowBlockSlice ++ case2RTail101 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R100 case2RTail101 100 case2PortCover100 case2SliceAt100
#print axioms case2PortCover101

theorem case2PortCover102 : (List.range 102).flatMap case2RowBlockSlice ++ case2RTail102 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R101 case2RTail102 101 case2PortCover101 case2SliceAt101
#print axioms case2PortCover102

theorem case2PortCover103 : (List.range 103).flatMap case2RowBlockSlice ++ case2RTail103 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R102 case2RTail103 102 case2PortCover102 case2SliceAt102
#print axioms case2PortCover103

theorem case2PortCover104 : (List.range 104).flatMap case2RowBlockSlice ++ case2RTail104 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R103 case2RTail104 103 case2PortCover103 case2SliceAt103
#print axioms case2PortCover104

theorem case2PortCover105 : (List.range 105).flatMap case2RowBlockSlice ++ case2RTail105 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R104 case2RTail105 104 case2PortCover104 case2SliceAt104
#print axioms case2PortCover105

theorem case2PortCover106 : (List.range 106).flatMap case2RowBlockSlice ++ case2RTail106 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R105 case2RTail106 105 case2PortCover105 case2SliceAt105
#print axioms case2PortCover106

theorem case2PortCover107 : (List.range 107).flatMap case2RowBlockSlice ++ case2RTail107 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R106 case2RTail107 106 case2PortCover106 case2SliceAt106
#print axioms case2PortCover107

theorem case2PortCover108 : (List.range 108).flatMap case2RowBlockSlice ++ case2RTail108 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R107 case2RTail108 107 case2PortCover107 case2SliceAt107
#print axioms case2PortCover108

theorem case2PortCover109 : (List.range 109).flatMap case2RowBlockSlice ++ case2RTail109 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R108 case2RTail109 108 case2PortCover108 case2SliceAt108
#print axioms case2PortCover109

theorem case2PortCover110 : (List.range 110).flatMap case2RowBlockSlice ++ case2RTail110 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R109 case2RTail110 109 case2PortCover109 case2SliceAt109
#print axioms case2PortCover110

theorem case2PortCover111 : (List.range 111).flatMap case2RowBlockSlice ++ case2RTail111 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R110 case2RTail111 110 case2PortCover110 case2SliceAt110
#print axioms case2PortCover111

theorem case2PortCover112 : (List.range 112).flatMap case2RowBlockSlice ++ case2RTail112 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R111 case2RTail112 111 case2PortCover111 case2SliceAt111
#print axioms case2PortCover112

theorem case2PortCover113 : (List.range 113).flatMap case2RowBlockSlice ++ case2RTail113 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R112 case2RTail113 112 case2PortCover112 case2SliceAt112
#print axioms case2PortCover113

theorem case2PortCover114 : (List.range 114).flatMap case2RowBlockSlice ++ case2RTail114 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R113 case2RTail114 113 case2PortCover113 case2SliceAt113
#print axioms case2PortCover114

theorem case2PortCover115 : (List.range 115).flatMap case2RowBlockSlice ++ case2RTail115 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R114 case2RTail115 114 case2PortCover114 case2SliceAt114
#print axioms case2PortCover115

theorem case2PortCover116 : (List.range 116).flatMap case2RowBlockSlice ++ case2RTail116 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R115 case2RTail116 115 case2PortCover115 case2SliceAt115
#print axioms case2PortCover116

theorem case2PortCover117 : (List.range 117).flatMap case2RowBlockSlice ++ case2RTail117 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R116 case2RTail117 116 case2PortCover116 case2SliceAt116
#print axioms case2PortCover117

theorem case2PortCover118 : (List.range 118).flatMap case2RowBlockSlice ++ case2RTail118 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R117 case2RTail118 117 case2PortCover117 case2SliceAt117
#print axioms case2PortCover118

theorem case2PortCover119 : (List.range 119).flatMap case2RowBlockSlice ++ case2RTail119 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R118 case2RTail119 118 case2PortCover118 case2SliceAt118
#print axioms case2PortCover119

theorem case2PortCover120 : (List.range 120).flatMap case2RowBlockSlice ++ case2RTail120 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R119 case2RTail120 119 case2PortCover119 case2SliceAt119
#print axioms case2PortCover120

theorem case2PortCover121 : (List.range 121).flatMap case2RowBlockSlice ++ case2RTail121 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R120 case2RTail121 120 case2PortCover120 case2SliceAt120
#print axioms case2PortCover121

theorem case2PortCover122 : (List.range 122).flatMap case2RowBlockSlice ++ case2RTail122 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R121 case2RTail122 121 case2PortCover121 case2SliceAt121
#print axioms case2PortCover122

theorem case2PortCover123 : (List.range 123).flatMap case2RowBlockSlice ++ case2RTail123 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R122 case2RTail123 122 case2PortCover122 case2SliceAt122
#print axioms case2PortCover123

theorem case2PortCover124 : (List.range 124).flatMap case2RowBlockSlice ++ case2RTail124 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R123 case2RTail124 123 case2PortCover123 case2SliceAt123
#print axioms case2PortCover124

theorem case2PortCover125 : (List.range 125).flatMap case2RowBlockSlice ++ case2RTail125 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R124 case2RTail125 124 case2PortCover124 case2SliceAt124
#print axioms case2PortCover125

theorem case2PortCover126 : (List.range 126).flatMap case2RowBlockSlice ++ case2RTail126 = case2RowAt := case2CoverStep case2RowBlockSlice case2RowAt case2R125 case2RTail126 125 case2PortCover125 case2SliceAt125
#print axioms case2PortCover126

end Conjectures.Erdos.P931.FourThree
