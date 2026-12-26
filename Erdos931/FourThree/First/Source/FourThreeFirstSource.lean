module
public import Erdos931.FourThree.First.Core.FourThreeFirstPortAllRows
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceDefs
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceRow0
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceRow1
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceRow2
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceRow3
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceRow4
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceRow5
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceRow6
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceRow7
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceRow8
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceB0
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceB1
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceB2
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceB3
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceB4
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceB5
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceB6
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceB7

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstRowAt_sliceCover :
    firstRowAt = (List.range 126).flatMap firstRowBlockSlice := by
  simpa only [firstRTail126, List.append_nil] using firstPortCover126.symm

theorem firstRowBlockCheckAll :
    (List.range 126).all firstRowBlockCheck = true := by
  have h14 : (List.range 14).all firstRowBlockCheck = true := firstRowBlockChunk0
  have h28 : (List.range 28).all firstRowBlockCheck = true := by
    rw [show (28 : ℕ) = 14 + 14 by decide, List.range_add]
    rw [List.all_append, h14, List.all_map, Bool.true_and]
    simpa using firstRowBlockChunk1
  have h42 : (List.range 42).all firstRowBlockCheck = true := by
    rw [show (42 : ℕ) = 28 + 14 by decide, List.range_add]
    rw [List.all_append, h28, List.all_map, Bool.true_and]
    simpa using firstRowBlockChunk2
  have h56 : (List.range 56).all firstRowBlockCheck = true := by
    rw [show (56 : ℕ) = 42 + 14 by decide, List.range_add]
    rw [List.all_append, h42, List.all_map, Bool.true_and]
    simpa using firstRowBlockChunk3
  have h70 : (List.range 70).all firstRowBlockCheck = true := by
    rw [show (70 : ℕ) = 56 + 14 by decide, List.range_add]
    rw [List.all_append, h56, List.all_map, Bool.true_and]
    simpa using firstRowBlockChunk4
  have h84 : (List.range 84).all firstRowBlockCheck = true := by
    rw [show (84 : ℕ) = 70 + 14 by decide, List.range_add]
    rw [List.all_append, h70, List.all_map, Bool.true_and]
    simpa using firstRowBlockChunk5
  have h98 : (List.range 98).all firstRowBlockCheck = true := by
    rw [show (98 : ℕ) = 84 + 14 by decide, List.range_add]
    rw [List.all_append, h84, List.all_map, Bool.true_and]
    simpa using firstRowBlockChunk6
  have h112 : (List.range 112).all firstRowBlockCheck = true := by
    rw [show (112 : ℕ) = 98 + 14 by decide, List.range_add]
    rw [List.all_append, h98, List.all_map, Bool.true_and]
    simpa using firstRowBlockChunk7
  have h126 : (List.range 126).all firstRowBlockCheck = true := by
    rw [show (126 : ℕ) = 112 + 14 by decide, List.range_add]
    rw [List.all_append, h112, List.all_map, Bool.true_and]
    simpa using firstRowBlockChunk8
  rw [show (126 : ℕ) = 112 + 14 by decide, List.range_add]
  rw [List.all_append, h112, List.all_map, Bool.true_and]
  simpa using firstRowBlockChunk8

theorem firstRowBlockEq_of_mem {bi : ℕ} (hbi : bi ∈ List.range 126) :
    firstRowBlockSlice bi = firstGenRowsBlock bi := by
  have h := List.all_eq_true.mp firstRowBlockCheckAll bi hbi
  unfold firstRowBlockCheck at h
  exact of_decide_eq_true h

theorem firstRowFlatMapCongr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp)]
    congr 1
    exact ih (fun x hx => h x (by simp [hx]))

theorem firstRowAtOK : firstRowAt = firstGenRows := by
  rw [firstRowAt_sliceCover]
  unfold firstGenRows
  exact firstRowFlatMapCongr (fun bi hbi => firstRowBlockEq_of_mem hbi)

theorem firstPortLength126 : firstRTail126.length = 0 := rfl
#print axioms firstPortLength126

theorem firstPortLength125 : firstRTail125.length = 1 := by rw [firstRTail125, List.length_append, firstRLen125, firstPortLength126]
#print axioms firstPortLength125

theorem firstPortLength124 : firstRTail124.length = 1 := by rw [firstRTail124, List.length_append, firstRLen124, firstPortLength125]
#print axioms firstPortLength124

theorem firstPortLength123 : firstRTail123.length = 1 := by rw [firstRTail123, List.length_append, firstRLen123, firstPortLength124]
#print axioms firstPortLength123

theorem firstPortLength122 : firstRTail122.length = 1 := by rw [firstRTail122, List.length_append, firstRLen122, firstPortLength123]
#print axioms firstPortLength122

theorem firstPortLength121 : firstRTail121.length = 1 := by rw [firstRTail121, List.length_append, firstRLen121, firstPortLength122]
#print axioms firstPortLength121

theorem firstPortLength120 : firstRTail120.length = 1 := by rw [firstRTail120, List.length_append, firstRLen120, firstPortLength121]
#print axioms firstPortLength120

theorem firstPortLength119 : firstRTail119.length = 1 := by rw [firstRTail119, List.length_append, firstRLen119, firstPortLength120]
#print axioms firstPortLength119

theorem firstPortLength118 : firstRTail118.length = 3 := by rw [firstRTail118, List.length_append, firstRLen118, firstPortLength119]
#print axioms firstPortLength118

theorem firstPortLength117 : firstRTail117.length = 4 := by rw [firstRTail117, List.length_append, firstRLen117, firstPortLength118]
#print axioms firstPortLength117

theorem firstPortLength116 : firstRTail116.length = 4 := by rw [firstRTail116, List.length_append, firstRLen116, firstPortLength117]
#print axioms firstPortLength116

theorem firstPortLength115 : firstRTail115.length = 4 := by rw [firstRTail115, List.length_append, firstRLen115, firstPortLength116]
#print axioms firstPortLength115

theorem firstPortLength114 : firstRTail114.length = 4 := by rw [firstRTail114, List.length_append, firstRLen114, firstPortLength115]
#print axioms firstPortLength114

theorem firstPortLength113 : firstRTail113.length = 4 := by rw [firstRTail113, List.length_append, firstRLen113, firstPortLength114]
#print axioms firstPortLength113

theorem firstPortLength112 : firstRTail112.length = 5 := by rw [firstRTail112, List.length_append, firstRLen112, firstPortLength113]
#print axioms firstPortLength112

theorem firstPortLength111 : firstRTail111.length = 9 := by rw [firstRTail111, List.length_append, firstRLen111, firstPortLength112]
#print axioms firstPortLength111

theorem firstPortLength110 : firstRTail110.length = 11 := by rw [firstRTail110, List.length_append, firstRLen110, firstPortLength111]
#print axioms firstPortLength110

theorem firstPortLength109 : firstRTail109.length = 12 := by rw [firstRTail109, List.length_append, firstRLen109, firstPortLength110]
#print axioms firstPortLength109

theorem firstPortLength108 : firstRTail108.length = 12 := by rw [firstRTail108, List.length_append, firstRLen108, firstPortLength109]
#print axioms firstPortLength108

theorem firstPortLength107 : firstRTail107.length = 12 := by rw [firstRTail107, List.length_append, firstRLen107, firstPortLength108]
#print axioms firstPortLength107

theorem firstPortLength106 : firstRTail106.length = 12 := by rw [firstRTail106, List.length_append, firstRLen106, firstPortLength107]
#print axioms firstPortLength106

theorem firstPortLength105 : firstRTail105.length = 14 := by rw [firstRTail105, List.length_append, firstRLen105, firstPortLength106]
#print axioms firstPortLength105

theorem firstPortLength104 : firstRTail104.length = 20 := by rw [firstRTail104, List.length_append, firstRLen104, firstPortLength105]
#print axioms firstPortLength104

theorem firstPortLength103 : firstRTail103.length = 24 := by rw [firstRTail103, List.length_append, firstRLen103, firstPortLength104]
#print axioms firstPortLength103

theorem firstPortLength102 : firstRTail102.length = 26 := by rw [firstRTail102, List.length_append, firstRLen102, firstPortLength103]
#print axioms firstPortLength102

theorem firstPortLength101 : firstRTail101.length = 27 := by rw [firstRTail101, List.length_append, firstRLen101, firstPortLength102]
#print axioms firstPortLength101

theorem firstPortLength100 : firstRTail100.length = 27 := by rw [firstRTail100, List.length_append, firstRLen100, firstPortLength101]
#print axioms firstPortLength100

theorem firstPortLength99 : firstRTail99.length = 28 := by rw [firstRTail99, List.length_append, firstRLen99, firstPortLength100]
#print axioms firstPortLength99

theorem firstPortLength98 : firstRTail98.length = 32 := by rw [firstRTail98, List.length_append, firstRLen98, firstPortLength99]
#print axioms firstPortLength98

theorem firstPortLength97 : firstRTail97.length = 42 := by rw [firstRTail97, List.length_append, firstRLen97, firstPortLength98]
#print axioms firstPortLength97

theorem firstPortLength96 : firstRTail96.length = 48 := by rw [firstRTail96, List.length_append, firstRLen96, firstPortLength97]
#print axioms firstPortLength96

theorem firstPortLength95 : firstRTail95.length = 52 := by rw [firstRTail95, List.length_append, firstRLen95, firstPortLength96]
#print axioms firstPortLength95

theorem firstPortLength94 : firstRTail94.length = 54 := by rw [firstRTail94, List.length_append, firstRLen94, firstPortLength95]
#print axioms firstPortLength94

theorem firstPortLength93 : firstRTail93.length = 55 := by rw [firstRTail93, List.length_append, firstRLen93, firstPortLength94]
#print axioms firstPortLength93

theorem firstPortLength92 : firstRTail92.length = 57 := by rw [firstRTail92, List.length_append, firstRLen92, firstPortLength93]
#print axioms firstPortLength92

theorem firstPortLength91 : firstRTail91.length = 63 := by rw [firstRTail91, List.length_append, firstRLen91, firstPortLength92]
#print axioms firstPortLength91

theorem firstPortLength90 : firstRTail90.length = 78 := by rw [firstRTail90, List.length_append, firstRLen90, firstPortLength91]
#print axioms firstPortLength90

theorem firstPortLength89 : firstRTail89.length = 87 := by rw [firstRTail89, List.length_append, firstRLen89, firstPortLength90]
#print axioms firstPortLength89

theorem firstPortLength88 : firstRTail88.length = 93 := by rw [firstRTail88, List.length_append, firstRLen88, firstPortLength89]
#print axioms firstPortLength88

theorem firstPortLength87 : firstRTail87.length = 97 := by rw [firstRTail87, List.length_append, firstRLen87, firstPortLength88]
#print axioms firstPortLength87

theorem firstPortLength86 : firstRTail86.length = 100 := by rw [firstRTail86, List.length_append, firstRLen86, firstPortLength87]
#print axioms firstPortLength86

theorem firstPortLength85 : firstRTail85.length = 105 := by rw [firstRTail85, List.length_append, firstRLen85, firstPortLength86]
#print axioms firstPortLength85

theorem firstPortLength84 : firstRTail84.length = 114 := by rw [firstRTail84, List.length_append, firstRLen84, firstPortLength85]
#print axioms firstPortLength84

theorem firstPortLength83 : firstRTail83.length = 138 := by rw [firstRTail83, List.length_append, firstRLen83, firstPortLength84]
#print axioms firstPortLength83

theorem firstPortLength82 : firstRTail82.length = 153 := by rw [firstRTail82, List.length_append, firstRLen82, firstPortLength83]
#print axioms firstPortLength82

theorem firstPortLength81 : firstRTail81.length = 163 := by rw [firstRTail81, List.length_append, firstRLen81, firstPortLength82]
#print axioms firstPortLength81

theorem firstPortLength80 : firstRTail80.length = 169 := by rw [firstRTail80, List.length_append, firstRLen80, firstPortLength81]
#print axioms firstPortLength80

theorem firstPortLength79 : firstRTail79.length = 175 := by rw [firstRTail79, List.length_append, firstRLen79, firstPortLength80]
#print axioms firstPortLength79

theorem firstPortLength78 : firstRTail78.length = 183 := by rw [firstRTail78, List.length_append, firstRLen78, firstPortLength79]
#print axioms firstPortLength78

theorem firstPortLength77 : firstRTail77.length = 199 := by rw [firstRTail77, List.length_append, firstRLen77, firstPortLength78]
#print axioms firstPortLength77

theorem firstPortLength76 : firstRTail76.length = 236 := by rw [firstRTail76, List.length_append, firstRLen76, firstPortLength77]
#print axioms firstPortLength76

theorem firstPortLength75 : firstRTail75.length = 261 := by rw [firstRTail75, List.length_append, firstRLen75, firstPortLength76]
#print axioms firstPortLength75

theorem firstPortLength74 : firstRTail74.length = 277 := by rw [firstRTail74, List.length_append, firstRLen74, firstPortLength75]
#print axioms firstPortLength74

theorem firstPortLength73 : firstRTail73.length = 289 := by rw [firstRTail73, List.length_append, firstRLen73, firstPortLength74]
#print axioms firstPortLength73

theorem firstPortLength72 : firstRTail72.length = 300 := by rw [firstRTail72, List.length_append, firstRLen72, firstPortLength73]
#print axioms firstPortLength72

theorem firstPortLength71 : firstRTail71.length = 315 := by rw [firstRTail71, List.length_append, firstRLen71, firstPortLength72]
#print axioms firstPortLength71

theorem firstPortLength70 : firstRTail70.length = 342 := by rw [firstRTail70, List.length_append, firstRLen70, firstPortLength71]
#print axioms firstPortLength70

theorem firstPortLength69 : firstRTail69.length = 408 := by rw [firstRTail69, List.length_append, firstRLen69, firstPortLength70]
#print axioms firstPortLength69

theorem firstPortLength68 : firstRTail68.length = 452 := by rw [firstRTail68, List.length_append, firstRLen68, firstPortLength69]
#print axioms firstPortLength68

theorem firstPortLength67 : firstRTail67.length = 483 := by rw [firstRTail67, List.length_append, firstRLen67, firstPortLength68]
#print axioms firstPortLength67

theorem firstPortLength66 : firstRTail66.length = 505 := by rw [firstRTail66, List.length_append, firstRLen66, firstPortLength67]
#print axioms firstPortLength66

theorem firstPortLength65 : firstRTail65.length = 527 := by rw [firstRTail65, List.length_append, firstRLen65, firstPortLength66]
#print axioms firstPortLength65

theorem firstPortLength64 : firstRTail64.length = 555 := by rw [firstRTail64, List.length_append, firstRLen64, firstPortLength65]
#print axioms firstPortLength64

theorem firstPortLength63 : firstRTail63.length = 604 := by rw [firstRTail63, List.length_append, firstRLen63, firstPortLength64]
#print axioms firstPortLength63

theorem firstPortLength62 : firstRTail62.length = 605 := by rw [firstRTail62, List.length_append, firstRLen62, firstPortLength63]
#print axioms firstPortLength62

theorem firstPortLength61 : firstRTail61.length = 605 := by rw [firstRTail61, List.length_append, firstRLen61, firstPortLength62]
#print axioms firstPortLength61

theorem firstPortLength60 : firstRTail60.length = 605 := by rw [firstRTail60, List.length_append, firstRLen60, firstPortLength61]
#print axioms firstPortLength60

theorem firstPortLength59 : firstRTail59.length = 605 := by rw [firstRTail59, List.length_append, firstRLen59, firstPortLength60]
#print axioms firstPortLength59

theorem firstPortLength58 : firstRTail58.length = 605 := by rw [firstRTail58, List.length_append, firstRLen58, firstPortLength59]
#print axioms firstPortLength58

theorem firstPortLength57 : firstRTail57.length = 605 := by rw [firstRTail57, List.length_append, firstRLen57, firstPortLength58]
#print axioms firstPortLength57

theorem firstPortLength56 : firstRTail56.length = 605 := by rw [firstRTail56, List.length_append, firstRLen56, firstPortLength57]
#print axioms firstPortLength56

theorem firstPortLength55 : firstRTail55.length = 607 := by rw [firstRTail55, List.length_append, firstRLen55, firstPortLength56]
#print axioms firstPortLength55

theorem firstPortLength54 : firstRTail54.length = 608 := by rw [firstRTail54, List.length_append, firstRLen54, firstPortLength55]
#print axioms firstPortLength54

theorem firstPortLength53 : firstRTail53.length = 608 := by rw [firstRTail53, List.length_append, firstRLen53, firstPortLength54]
#print axioms firstPortLength53

theorem firstPortLength52 : firstRTail52.length = 608 := by rw [firstRTail52, List.length_append, firstRLen52, firstPortLength53]
#print axioms firstPortLength52

theorem firstPortLength51 : firstRTail51.length = 608 := by rw [firstRTail51, List.length_append, firstRLen51, firstPortLength52]
#print axioms firstPortLength51

theorem firstPortLength50 : firstRTail50.length = 608 := by rw [firstRTail50, List.length_append, firstRLen50, firstPortLength51]
#print axioms firstPortLength50

theorem firstPortLength49 : firstRTail49.length = 609 := by rw [firstRTail49, List.length_append, firstRLen49, firstPortLength50]
#print axioms firstPortLength49

theorem firstPortLength48 : firstRTail48.length = 613 := by rw [firstRTail48, List.length_append, firstRLen48, firstPortLength49]
#print axioms firstPortLength48

theorem firstPortLength47 : firstRTail47.length = 615 := by rw [firstRTail47, List.length_append, firstRLen47, firstPortLength48]
#print axioms firstPortLength47

theorem firstPortLength46 : firstRTail46.length = 616 := by rw [firstRTail46, List.length_append, firstRLen46, firstPortLength47]
#print axioms firstPortLength46

theorem firstPortLength45 : firstRTail45.length = 616 := by rw [firstRTail45, List.length_append, firstRLen45, firstPortLength46]
#print axioms firstPortLength45

theorem firstPortLength44 : firstRTail44.length = 616 := by rw [firstRTail44, List.length_append, firstRLen44, firstPortLength45]
#print axioms firstPortLength44

theorem firstPortLength43 : firstRTail43.length = 616 := by rw [firstRTail43, List.length_append, firstRLen43, firstPortLength44]
#print axioms firstPortLength43

theorem firstPortLength42 : firstRTail42.length = 618 := by rw [firstRTail42, List.length_append, firstRLen42, firstPortLength43]
#print axioms firstPortLength42

theorem firstPortLength41 : firstRTail41.length = 624 := by rw [firstRTail41, List.length_append, firstRLen41, firstPortLength42]
#print axioms firstPortLength41

theorem firstPortLength40 : firstRTail40.length = 628 := by rw [firstRTail40, List.length_append, firstRLen40, firstPortLength41]
#print axioms firstPortLength40

theorem firstPortLength39 : firstRTail39.length = 630 := by rw [firstRTail39, List.length_append, firstRLen39, firstPortLength40]
#print axioms firstPortLength39

theorem firstPortLength38 : firstRTail38.length = 631 := by rw [firstRTail38, List.length_append, firstRLen38, firstPortLength39]
#print axioms firstPortLength38

theorem firstPortLength37 : firstRTail37.length = 631 := by rw [firstRTail37, List.length_append, firstRLen37, firstPortLength38]
#print axioms firstPortLength37

theorem firstPortLength36 : firstRTail36.length = 632 := by rw [firstRTail36, List.length_append, firstRLen36, firstPortLength37]
#print axioms firstPortLength36

theorem firstPortLength35 : firstRTail35.length = 636 := by rw [firstRTail35, List.length_append, firstRLen35, firstPortLength36]
#print axioms firstPortLength35

theorem firstPortLength34 : firstRTail34.length = 646 := by rw [firstRTail34, List.length_append, firstRLen34, firstPortLength35]
#print axioms firstPortLength34

theorem firstPortLength33 : firstRTail33.length = 652 := by rw [firstRTail33, List.length_append, firstRLen33, firstPortLength34]
#print axioms firstPortLength33

theorem firstPortLength32 : firstRTail32.length = 656 := by rw [firstRTail32, List.length_append, firstRLen32, firstPortLength33]
#print axioms firstPortLength32

theorem firstPortLength31 : firstRTail31.length = 658 := by rw [firstRTail31, List.length_append, firstRLen31, firstPortLength32]
#print axioms firstPortLength31

theorem firstPortLength30 : firstRTail30.length = 659 := by rw [firstRTail30, List.length_append, firstRLen30, firstPortLength31]
#print axioms firstPortLength30

theorem firstPortLength29 : firstRTail29.length = 661 := by rw [firstRTail29, List.length_append, firstRLen29, firstPortLength30]
#print axioms firstPortLength29

theorem firstPortLength28 : firstRTail28.length = 667 := by rw [firstRTail28, List.length_append, firstRLen28, firstPortLength29]
#print axioms firstPortLength28

theorem firstPortLength27 : firstRTail27.length = 682 := by rw [firstRTail27, List.length_append, firstRLen27, firstPortLength28]
#print axioms firstPortLength27

theorem firstPortLength26 : firstRTail26.length = 691 := by rw [firstRTail26, List.length_append, firstRLen26, firstPortLength27]
#print axioms firstPortLength26

theorem firstPortLength25 : firstRTail25.length = 697 := by rw [firstRTail25, List.length_append, firstRLen25, firstPortLength26]
#print axioms firstPortLength25

theorem firstPortLength24 : firstRTail24.length = 701 := by rw [firstRTail24, List.length_append, firstRLen24, firstPortLength25]
#print axioms firstPortLength24

theorem firstPortLength23 : firstRTail23.length = 704 := by rw [firstRTail23, List.length_append, firstRLen23, firstPortLength24]
#print axioms firstPortLength23

theorem firstPortLength22 : firstRTail22.length = 709 := by rw [firstRTail22, List.length_append, firstRLen22, firstPortLength23]
#print axioms firstPortLength22

theorem firstPortLength21 : firstRTail21.length = 718 := by rw [firstRTail21, List.length_append, firstRLen21, firstPortLength22]
#print axioms firstPortLength21

theorem firstPortLength20 : firstRTail20.length = 742 := by rw [firstRTail20, List.length_append, firstRLen20, firstPortLength21]
#print axioms firstPortLength20

theorem firstPortLength19 : firstRTail19.length = 757 := by rw [firstRTail19, List.length_append, firstRLen19, firstPortLength20]
#print axioms firstPortLength19

theorem firstPortLength18 : firstRTail18.length = 767 := by rw [firstRTail18, List.length_append, firstRLen18, firstPortLength19]
#print axioms firstPortLength18

theorem firstPortLength17 : firstRTail17.length = 773 := by rw [firstRTail17, List.length_append, firstRLen17, firstPortLength18]
#print axioms firstPortLength17

theorem firstPortLength16 : firstRTail16.length = 779 := by rw [firstRTail16, List.length_append, firstRLen16, firstPortLength17]
#print axioms firstPortLength16

theorem firstPortLength15 : firstRTail15.length = 787 := by rw [firstRTail15, List.length_append, firstRLen15, firstPortLength16]
#print axioms firstPortLength15

theorem firstPortLength14 : firstRTail14.length = 803 := by rw [firstRTail14, List.length_append, firstRLen14, firstPortLength15]
#print axioms firstPortLength14

theorem firstPortLength13 : firstRTail13.length = 840 := by rw [firstRTail13, List.length_append, firstRLen13, firstPortLength14]
#print axioms firstPortLength13

theorem firstPortLength12 : firstRTail12.length = 865 := by rw [firstRTail12, List.length_append, firstRLen12, firstPortLength13]
#print axioms firstPortLength12

theorem firstPortLength11 : firstRTail11.length = 881 := by rw [firstRTail11, List.length_append, firstRLen11, firstPortLength12]
#print axioms firstPortLength11

theorem firstPortLength10 : firstRTail10.length = 893 := by rw [firstRTail10, List.length_append, firstRLen10, firstPortLength11]
#print axioms firstPortLength10

theorem firstPortLength9 : firstRTail9.length = 904 := by rw [firstRTail9, List.length_append, firstRLen9, firstPortLength10]
#print axioms firstPortLength9

theorem firstPortLength8 : firstRTail8.length = 919 := by rw [firstRTail8, List.length_append, firstRLen8, firstPortLength9]
#print axioms firstPortLength8

theorem firstPortLength7 : firstRTail7.length = 946 := by rw [firstRTail7, List.length_append, firstRLen7, firstPortLength8]
#print axioms firstPortLength7

theorem firstPortLength6 : firstRTail6.length = 1012 := by rw [firstRTail6, List.length_append, firstRLen6, firstPortLength7]
#print axioms firstPortLength6

theorem firstPortLength5 : firstRTail5.length = 1056 := by rw [firstRTail5, List.length_append, firstRLen5, firstPortLength6]
#print axioms firstPortLength5

theorem firstPortLength4 : firstRTail4.length = 1087 := by rw [firstRTail4, List.length_append, firstRLen4, firstPortLength5]
#print axioms firstPortLength4

theorem firstPortLength3 : firstRTail3.length = 1109 := by rw [firstRTail3, List.length_append, firstRLen3, firstPortLength4]
#print axioms firstPortLength3

theorem firstPortLength2 : firstRTail2.length = 1131 := by rw [firstRTail2, List.length_append, firstRLen2, firstPortLength3]
#print axioms firstPortLength2

theorem firstPortLength1 : firstRTail1.length = 1159 := by rw [firstRTail1, List.length_append, firstRLen1, firstPortLength2]
#print axioms firstPortLength1

theorem firstPortLength0 : firstRTail0.length = 1208 := by rw [firstRTail0, List.length_append, firstRLen0, firstPortLength1]
#print axioms firstPortLength0

theorem firstRowAtLength : firstRowAt.length = 1208 := firstPortLength0

theorem firstBTableChunks :
    firstBTable = firstBBatch 0 ++ firstBBatch 1 ++ firstBBatch 2 ++ firstBBatch 3 ++
      firstBBatch 4 ++ firstBBatch 5 ++ firstBBatch 6 ++ firstBBatch 7 := by
  simp only [firstBTable, firstBPartTail0, firstBPartTail1, firstBPartTail2, firstBPartTail3, firstBPartTail4, firstBPartTail5, firstBPartTail6, firstBPartTail7, firstBPartTail8, firstPortBatch0, firstPortBatch1, firstPortBatch2, firstPortBatch3, firstPortBatch4, firstPortBatch5, firstPortBatch6, firstPortBatch7, List.append_assoc, List.append_nil]

theorem firstBTableValid :
    firstBTable.all (fun e => decide (e.2 = firstBSparse e.1)) = true := by
  rw [firstBTableChunks]
  simp only [List.all_append]
  have h0 : (firstBBatch 0).all (fun e => decide (e.2 = firstBSparse e.1)) = true := firstBBatchValid0
  have h1 : (firstBBatch 1).all (fun e => decide (e.2 = firstBSparse e.1)) = true := firstBBatchValid1
  have h2 : (firstBBatch 2).all (fun e => decide (e.2 = firstBSparse e.1)) = true := firstBBatchValid2
  have h3 : (firstBBatch 3).all (fun e => decide (e.2 = firstBSparse e.1)) = true := firstBBatchValid3
  have h4 : (firstBBatch 4).all (fun e => decide (e.2 = firstBSparse e.1)) = true := firstBBatchValid4
  have h5 : (firstBBatch 5).all (fun e => decide (e.2 = firstBSparse e.1)) = true := firstBBatchValid5
  have h6 : (firstBBatch 6).all (fun e => decide (e.2 = firstBSparse e.1)) = true := firstBBatchValid6
  have h7 : (firstBBatch 7).all (fun e => decide (e.2 = firstBSparse e.1)) = true := firstBBatchValid7
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp

theorem firstRowAtKeysOK :
    firstRowAt.all (fun p => decide (p.2 ∈ firstBTable.map Prod.fst)) = true := firstPortKeysTail0

end Conjectures.Erdos.P931.FourThree
