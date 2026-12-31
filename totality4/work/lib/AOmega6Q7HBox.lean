/-
  lib/AOmega6Q7HBox.lean — T46 shared library: the certificate tree with holes of AOmega6Q7H above the chunks (89 inner nodes, 3 holes, 66 chunks in 11 modules, 192959 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q7HC00
import lib.AOmega6Q7HC01
import lib.AOmega6Q7HC02
import lib.AOmega6Q7HC03
import lib.AOmega6Q7HC04
import lib.AOmega6Q7HC05
import lib.AOmega6Q7HC06
import lib.AOmega6Q7HC07
import lib.AOmega6Q7HC08
import lib.AOmega6Q7HC09
import lib.AOmega6Q7HC10

set_option maxRecDepth 100000

namespace LibAOmega6Q7HBox
open LibABoxRange LibABoxHole

/-- The hole boxes (cells not covered by this certificate). -/
def holes : List (List RB) := [[⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨29, none, 1, none⟩, ⟨30, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨19, none, 1, none⟩, ⟨20, none, 1, none⟩]]

def hc1 : HCert := HCert.base LibAOmega6Q7HC00.c1
theorem hok1 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨7, (some 9), 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q7HC00.ok1

def hc7 : HCert := HCert.base LibAOmega6Q7HC00.c7
theorem hok7 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, (some 11), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q7HC00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q7HC00.c9
theorem hok9 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q7HC00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q7HC00.c11
theorem hok11 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨13, (some 15), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q7HC00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q7HC00.c13
theorem hok13 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q7HC00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q7HC00.c15
theorem hok15 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨17, (some 17), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q7HC00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q7HC00.c17
theorem hok17 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q7HC00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q7HC00.c19
theorem hok19 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨19, (some 21), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q7HC00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q7HC00.c21
theorem hok21 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q7HC00.ok21

def hc23 : HCert := HCert.base LibAOmega6Q7HC00.c23
theorem hok23 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨23, (some 27), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc23 = true := base_okH LibAOmega6Q7HC00.ok23

def hc29 : HCert := HCert.base LibAOmega6Q7HC00.c29
theorem hok29 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨29, (some 29), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc29 = true := base_okH LibAOmega6Q7HC00.ok29

def hc34 : HCert := HCert.base LibAOmega6Q7HC00.c34
theorem hok34 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, (some 35), 1, none⟩, ⟨32, none, 1, none⟩] hc34 = true := base_okH LibAOmega6Q7HC00.ok34

def hc37 : HCert := HCert.base LibAOmega6Q7HC00.c37
theorem hok37 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨37, (some 39), 1, none⟩] hc37 = true := base_okH LibAOmega6Q7HC00.ok37

def hc39 : HCert := HCert.base LibAOmega6Q7HC00.c39
theorem hok39 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc39 = true := base_okH LibAOmega6Q7HC00.ok39

def hc41 : HCert := HCert.base LibAOmega6Q7HC00.c41
theorem hok41 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, (some 1)⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc41 = true := base_okH LibAOmega6Q7HC00.ok41

def hc43 : HCert := HCert.base LibAOmega6Q7HC00.c43
theorem hok43 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 1, (some 1)⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc43 = true := base_okH LibAOmega6Q7HC00.ok43

def hc45 : HCert := HCert.base LibAOmega6Q7HC00.c45
theorem hok45 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 1, (some 1)⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc45 = true := base_okH LibAOmega6Q7HC00.ok45

def hc47 : HCert := HCert.base LibAOmega6Q7HC00.c47
theorem hok47 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc47 = true := base_okH LibAOmega6Q7HC00.ok47

def hc49 : HCert := HCert.base LibAOmega6Q7HC00.c49
theorem hok49 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc49 = true := base_okH LibAOmega6Q7HC00.ok49

def hc51 : HCert := HCert.base LibAOmega6Q7HC00.c51
theorem hok51 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc51 = true := base_okH LibAOmega6Q7HC00.ok51

def hc53 : HCert := HCert.base LibAOmega6Q7HC00.c53
theorem hok53 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, (some 3)⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc53 = true := base_okH LibAOmega6Q7HC00.ok53

def hc55 : HCert := HCert.base LibAOmega6Q7HC00.c55
theorem hok55 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 2, (some 2)⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc55 = true := base_okH LibAOmega6Q7HC00.ok55

def hc57 : HCert := HCert.base LibAOmega6Q7HC00.c57
theorem hok57 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 3, (some 3)⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc57 = true := base_okH LibAOmega6Q7HC00.ok57

def hc59 : HCert := HCert.base LibAOmega6Q7HC00.c59
theorem hok59 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 2, (some 2)⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc59 = true := base_okH LibAOmega6Q7HC00.ok59

def hc61 : HCert := HCert.base LibAOmega6Q7HC00.c61
theorem hok61 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 3, (some 3)⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc61 = true := base_okH LibAOmega6Q7HC00.ok61

def hc63 : HCert := HCert.base LibAOmega6Q7HC00.c63
theorem hok63 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc63 = true := base_okH LibAOmega6Q7HC00.ok63

def hc65 : HCert := HCert.base LibAOmega6Q7HC00.c65
theorem hok65 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc65 = true := base_okH LibAOmega6Q7HC00.ok65

def hc67 : HCert := HCert.base LibAOmega6Q7HC00.c67
theorem hok67 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 4, (some 4)⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc67 = true := base_okH LibAOmega6Q7HC00.ok67

def hc69 : HCert := HCert.base LibAOmega6Q7HC00.c69
theorem hok69 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 5, (some 5)⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc69 = true := base_okH LibAOmega6Q7HC00.ok69

def hc71 : HCert := HCert.base LibAOmega6Q7HC00.c71
theorem hok71 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 4, (some 4)⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc71 = true := base_okH LibAOmega6Q7HC00.ok71

def hc73 : HCert := HCert.base LibAOmega6Q7HC00.c73
theorem hok73 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 5, (some 5)⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc73 = true := base_okH LibAOmega6Q7HC00.ok73

def hc75 : HCert := HCert.base LibAOmega6Q7HC00.c75
theorem hok75 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 4, (some 4)⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc75 = true := base_okH LibAOmega6Q7HC00.ok75

def hc77 : HCert := HCert.base LibAOmega6Q7HC00.c77
theorem hok77 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 5, (some 5)⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc77 = true := base_okH LibAOmega6Q7HC00.ok77

def hc79 : HCert := HCert.base LibAOmega6Q7HC00.c79
theorem hok79 : checkH holes [⟨2, (some 2), 6, (some 6)⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc79 = true := base_okH LibAOmega6Q7HC00.ok79

def hc81 : HCert := HCert.base LibAOmega6Q7HC00.c81
theorem hok81 : checkH holes [⟨2, (some 2), 7, (some 7)⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc81 = true := base_okH LibAOmega6Q7HC00.ok81

def hc83 : HCert := HCert.base LibAOmega6Q7HC00.c83
theorem hok83 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 6, (some 6)⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc83 = true := base_okH LibAOmega6Q7HC00.ok83

def hc85 : HCert := HCert.base LibAOmega6Q7HC00.c85
theorem hok85 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 7, (some 7)⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc85 = true := base_okH LibAOmega6Q7HC00.ok85

def hc87 : HCert := HCert.base LibAOmega6Q7HC00.c87
theorem hok87 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 6, (some 6)⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc87 = true := base_okH LibAOmega6Q7HC00.ok87

def hc89 : HCert := HCert.base LibAOmega6Q7HC00.c89
theorem hok89 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 7, (some 7)⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc89 = true := base_okH LibAOmega6Q7HC00.ok89

def hc91 : HCert := HCert.base LibAOmega6Q7HC01.c91
theorem hok91 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc91 = true := base_okH LibAOmega6Q7HC01.ok91

def hc92 : HCert := HCert.base LibAOmega6Q7HC02.c92
theorem hok92 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨30, (some 30), 7, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc92 = true := base_okH LibAOmega6Q7HC02.ok92

def hc94 : HCert := HCert.base LibAOmega6Q7HC02.c94
theorem hok94 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨31, (some 35), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc94 = true := base_okH LibAOmega6Q7HC02.ok94

def hc96 : HCert := HCert.base LibAOmega6Q7HC03.c96
theorem hok96 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc96 = true := base_okH LibAOmega6Q7HC03.ok96

def hc98 : HCert := HCert.base LibAOmega6Q7HC03.c98
theorem hok98 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨37, (some 39), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc98 = true := base_okH LibAOmega6Q7HC03.ok98

def hc100 : HCert := HCert.base LibAOmega6Q7HC03.c100
theorem hok100 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc100 = true := base_okH LibAOmega6Q7HC03.ok100

def hc101 : HCert := HCert.base LibAOmega6Q7HC04.c101
theorem hok101 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨41, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc101 = true := base_okH LibAOmega6Q7HC04.ok101

def hc103 : HCert := HCert.base LibAOmega6Q7HC04.c103
theorem hok103 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨11, (some 11), 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc103 = true := base_okH LibAOmega6Q7HC04.ok103

def hc109 : HCert := HCert.base LibAOmega6Q7HC04.c109
theorem hok109 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨13, (some 15), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc109 = true := base_okH LibAOmega6Q7HC04.ok109

def hc115 : HCert := HCert.base LibAOmega6Q7HC04.c115
theorem hok115 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨17, (some 17), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc115 = true := base_okH LibAOmega6Q7HC04.ok115

def hc121 : HCert := HCert.base LibAOmega6Q7HC04.c121
theorem hok121 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨19, (some 21), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc121 = true := base_okH LibAOmega6Q7HC04.ok121

def hc123 : HCert := HCert.base LibAOmega6Q7HC05.c123
theorem hok123 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc123 = true := base_okH LibAOmega6Q7HC05.ok123

def hc125 : HCert := HCert.base LibAOmega6Q7HC05.c125
theorem hok125 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨23, (some 27), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc125 = true := base_okH LibAOmega6Q7HC05.ok125

def hc127 : HCert := HCert.base LibAOmega6Q7HC06.c127
theorem hok127 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc127 = true := base_okH LibAOmega6Q7HC06.ok127

def hc128 : HCert := HCert.base LibAOmega6Q7HC07.c128
theorem hok128 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨29, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc128 = true := base_okH LibAOmega6Q7HC07.ok128

def hc130 : HCert := HCert.base LibAOmega6Q7HC07.c130
theorem hok130 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨13, (some 15), 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc130 = true := base_okH LibAOmega6Q7HC07.ok130

def hc136 : HCert := HCert.base LibAOmega6Q7HC07.c136
theorem hok136 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, (some 17), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc136 = true := base_okH LibAOmega6Q7HC07.ok136

def hc140 : HCert := HCert.base LibAOmega6Q7HC07.c140
theorem hok140 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, (some 21), 1, none⟩, ⟨20, none, 1, none⟩] hc140 = true := base_okH LibAOmega6Q7HC07.ok140

def hc143 : HCert := HCert.base LibAOmega6Q7HC07.c143
theorem hok143 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨23, (some 27), 1, none⟩] hc143 = true := base_okH LibAOmega6Q7HC07.ok143

def hc145 : HCert := HCert.base LibAOmega6Q7HC07.c145
theorem hok145 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc145 = true := base_okH LibAOmega6Q7HC07.ok145

def hc147 : HCert := HCert.base LibAOmega6Q7HC07.c147
theorem hok147 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, (some 1)⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc147 = true := base_okH LibAOmega6Q7HC07.ok147

def hc149 : HCert := HCert.base LibAOmega6Q7HC07.c149
theorem hok149 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc149 = true := base_okH LibAOmega6Q7HC07.ok149

def hc151 : HCert := HCert.base LibAOmega6Q7HC07.c151
theorem hok151 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc151 = true := base_okH LibAOmega6Q7HC07.ok151

def hc153 : HCert := HCert.base LibAOmega6Q7HC07.c153
theorem hok153 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc153 = true := base_okH LibAOmega6Q7HC07.ok153

def hc155 : HCert := HCert.base LibAOmega6Q7HC08.c155
theorem hok155 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc155 = true := base_okH LibAOmega6Q7HC08.ok155

def hc156 : HCert := HCert.base LibAOmega6Q7HC09.c156
theorem hok156 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, none⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc156 = true := base_okH LibAOmega6Q7HC09.ok156

def hc157 : HCert := HCert.base LibAOmega6Q7HC10.c157
theorem hok157 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨17, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc157 = true := base_okH LibAOmega6Q7HC10.ok157

def hc27 : HCert := HCert.hole
theorem hok27 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨29, none, 1, none⟩, ⟨30, none, 1, none⟩] hc27 = true := hole_okH (by decide)

def hc113 : HCert := HCert.hole
theorem hok113 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩] hc113 = true := hole_okH (by decide)

def hc119 : HCert := HCert.hole
theorem hok119 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨19, none, 1, none⟩, ⟨20, none, 1, none⟩] hc119 = true := hole_okH (by decide)

def hc26 : HCert := HCert.tight 4 hc27
theorem hok26 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨29, none, 1, none⟩, ⟨13, none, 1, none⟩] hc26 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨29, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc27 (by decide) hok27

def hc25 : HCert := HCert.tight 3 hc26
theorem hok25 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc25 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc26 (by decide) hok26

def hc90 : HCert := HCert.splitE 3 6 hc91 hc92
theorem hok90 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc90 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 3 6 hc91 hc92 (by decide) hok91 hok92

def hc88 : HCert := HCert.splitE 2 7 hc89 hc90
theorem hok88 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 7, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc88 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 7, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 2 7 hc89 hc90 (by decide) hok89 hok90

def hc86 : HCert := HCert.splitE 2 6 hc87 hc88
theorem hok86 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc86 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 2 6 hc87 hc88 (by decide) hok87 hok88

def hc84 : HCert := HCert.splitE 1 7 hc85 hc86
theorem hok84 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 7, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc84 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 7, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 1 7 hc85 hc86 (by decide) hok85 hok86

def hc82 : HCert := HCert.splitE 1 6 hc83 hc84
theorem hok82 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc82 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 1 6 hc83 hc84 (by decide) hok83 hok84

def hc80 : HCert := HCert.splitE 0 7 hc81 hc82
theorem hok80 : checkH holes [⟨2, (some 2), 7, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc80 = true :=
  @splitE_okH holes [⟨2, (some 2), 7, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 0 7 hc81 hc82 (by decide) hok81 hok82

def hc78 : HCert := HCert.splitE 0 6 hc79 hc80
theorem hok78 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc78 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 0 6 hc79 hc80 (by decide) hok79 hok80

def hc76 : HCert := HCert.splitE 3 5 hc77 hc78
theorem hok76 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 5, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc76 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 5, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 3 5 hc77 hc78 (by decide) hok77 hok78

def hc74 : HCert := HCert.splitE 3 4 hc75 hc76
theorem hok74 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc74 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 3 4 hc75 hc76 (by decide) hok75 hok76

def hc72 : HCert := HCert.splitE 2 5 hc73 hc74
theorem hok72 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 5, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc72 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 5, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 2 5 hc73 hc74 (by decide) hok73 hok74

def hc70 : HCert := HCert.splitE 2 4 hc71 hc72
theorem hok70 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc70 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 2 4 hc71 hc72 (by decide) hok71 hok72

def hc68 : HCert := HCert.splitE 1 5 hc69 hc70
theorem hok68 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 5, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc68 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 5, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 1 5 hc69 hc70 (by decide) hok69 hok70

def hc66 : HCert := HCert.splitE 1 4 hc67 hc68
theorem hok66 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc66 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 1 4 hc67 hc68 (by decide) hok67 hok68

def hc64 : HCert := HCert.splitE 0 5 hc65 hc66
theorem hok64 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc64 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 0 5 hc65 hc66 (by decide) hok65 hok66

def hc62 : HCert := HCert.splitE 0 4 hc63 hc64
theorem hok62 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc62 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 0 4 hc63 hc64 (by decide) hok63 hok64

def hc60 : HCert := HCert.splitE 3 3 hc61 hc62
theorem hok60 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 3, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc60 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 3, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 3 3 hc61 hc62 (by decide) hok61 hok62

def hc58 : HCert := HCert.splitE 3 2 hc59 hc60
theorem hok58 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc58 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 3 2 hc59 hc60 (by decide) hok59 hok60

def hc56 : HCert := HCert.splitE 2 3 hc57 hc58
theorem hok56 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 3, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc56 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 3, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 2 3 hc57 hc58 (by decide) hok57 hok58

def hc54 : HCert := HCert.splitE 2 2 hc55 hc56
theorem hok54 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc54 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 2 2 hc55 hc56 (by decide) hok55 hok56

def hc52 : HCert := HCert.splitE 1 3 hc53 hc54
theorem hok52 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc52 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 1 3 hc53 hc54 (by decide) hok53 hok54

def hc50 : HCert := HCert.splitE 1 2 hc51 hc52
theorem hok50 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc50 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 1 2 hc51 hc52 (by decide) hok51 hok52

def hc48 : HCert := HCert.splitE 0 3 hc49 hc50
theorem hok48 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc48 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 0 3 hc49 hc50 (by decide) hok49 hok50

def hc46 : HCert := HCert.splitE 0 2 hc47 hc48
theorem hok46 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc46 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 0 2 hc47 hc48 (by decide) hok47 hok48

def hc44 : HCert := HCert.splitE 3 1 hc45 hc46
theorem hok44 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc44 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 3 1 hc45 hc46 (by decide) hok45 hok46

def hc42 : HCert := HCert.splitE 2 1 hc43 hc44
theorem hok42 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc42 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 2 1 hc43 hc44 (by decide) hok43 hok44

def hc40 : HCert := HCert.splitE 1 1 hc41 hc42
theorem hok40 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc40 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 1 1 hc41 hc42 (by decide) hok41 hok42

def hc38 : HCert := HCert.splitE 0 1 hc39 hc40
theorem hok38 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc38 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 0 1 hc39 hc40 (by decide) hok39 hok40

def hc36 : HCert := HCert.splitP 5 39 hc37 hc38
theorem hok36 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨37, none, 1, none⟩] hc36 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨37, none, 1, none⟩] 5 39 hc37 hc38 (by decide) hok37 hok38

def hc35 : HCert := HCert.tight 4 hc36
theorem hok35 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨32, none, 1, none⟩] hc35 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 hc36 (by decide) hok36

def hc33 : HCert := HCert.splitP 4 35 hc34 hc35
theorem hok33 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, none, 1, none⟩, ⟨32, none, 1, none⟩] hc33 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 35 hc34 hc35 (by decide) hok34 hok35

def hc32 : HCert := HCert.tight 4 hc33
theorem hok32 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, none, 1, none⟩, ⟨13, none, 1, none⟩] hc32 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc33 (by decide) hok33

def hc31 : HCert := HCert.tight 3 hc32
theorem hok31 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc31 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc32 (by decide) hok32

def hc99 : HCert := HCert.splitP 3 40 hc100 hc101
theorem hok99 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨40, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc99 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨40, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 40 hc100 hc101 (by decide) hok100 hok101

def hc97 : HCert := HCert.splitP 3 39 hc98 hc99
theorem hok97 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨37, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc97 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨37, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 39 hc98 hc99 (by decide) hok98 hok99

def hc95 : HCert := HCert.splitP 3 36 hc96 hc97
theorem hok95 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨36, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc95 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨36, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 36 hc96 hc97 (by decide) hok96 hok97

def hc93 : HCert := HCert.splitP 3 35 hc94 hc95
theorem hok93 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨31, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc93 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨31, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 35 hc94 hc95 (by decide) hok94 hok95

def hc30 : HCert := HCert.splitP 3 30 hc31 hc93
theorem hok30 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc30 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 30 hc31 hc93 (by decide) hok31 hok93

def hc28 : HCert := HCert.splitP 3 29 hc29 hc30
theorem hok28 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨29, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc28 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨29, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 29 hc29 hc30 (by decide) hok29 hok30

def hc24 : HCert := HCert.splitP 3 28 hc25 hc28
theorem hok24 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc24 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 28 hc25 hc28 (by decide) hok25 hok28

def hc22 : HCert := HCert.splitP 3 27 hc23 hc24
theorem hok22 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨23, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc22 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨23, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 27 hc23 hc24 (by decide) hok23 hok24

def hc20 : HCert := HCert.splitP 3 22 hc21 hc22
theorem hok20 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨22, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc20 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨22, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 22 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 3 21 hc19 hc20
theorem hok18 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨19, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc18 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨19, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 21 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 3 18 hc17 hc18
theorem hok16 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨18, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc16 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨18, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 18 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 3 17 hc15 hc16
theorem hok14 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨17, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc14 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨17, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 17 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 3 16 hc13 hc14
theorem hok12 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨16, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc12 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨16, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 16 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 3 15 hc11 hc12
theorem hok10 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨13, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc10 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨13, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 15 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 3 12 hc9 hc10
theorem hok8 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc8 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 12 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 3 11 hc7 hc8
theorem hok6 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc6 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 11 hc7 hc8 (by decide) hok7 hok8

def hc5 : HCert := HCert.tight 4 hc6
theorem hok5 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨10, none, 1, none⟩] hc5 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨10, none, 1, none⟩] 4 hc6 (by decide) hok6

def hc4 : HCert := HCert.tight 3 hc5
theorem hok4 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc4 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 3 hc5 (by decide) hok5

def hc3 : HCert := HCert.tight 2 hc4
theorem hok3 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc3 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 2 hc4 (by decide) hok4

def hc112 : HCert := HCert.tight 4 hc113
theorem hok112 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨15, none, 1, none⟩] hc112 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨15, none, 1, none⟩] 4 hc113 (by decide) hok113

def hc111 : HCert := HCert.tight 3 hc112
theorem hok111 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc111 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 hc112 (by decide) hok112

def hc118 : HCert := HCert.tight 4 hc119
theorem hok118 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨19, none, 1, none⟩, ⟨15, none, 1, none⟩] hc118 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨19, none, 1, none⟩, ⟨15, none, 1, none⟩] 4 hc119 (by decide) hok119

def hc117 : HCert := HCert.tight 3 hc118
theorem hok117 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc117 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 hc118 (by decide) hok118

def hc126 : HCert := HCert.splitP 3 28 hc127 hc128
theorem hok126 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨28, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc126 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨28, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 28 hc127 hc128 (by decide) hok127 hok128

def hc124 : HCert := HCert.splitP 3 27 hc125 hc126
theorem hok124 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨23, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc124 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨23, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 27 hc125 hc126 (by decide) hok125 hok126

def hc122 : HCert := HCert.splitP 3 22 hc123 hc124
theorem hok122 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨22, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc122 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨22, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 22 hc123 hc124 (by decide) hok123 hok124

def hc120 : HCert := HCert.splitP 3 21 hc121 hc122
theorem hok120 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨19, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc120 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨19, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 21 hc121 hc122 (by decide) hok121 hok122

def hc116 : HCert := HCert.splitP 3 18 hc117 hc120
theorem hok116 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc116 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 18 hc117 hc120 (by decide) hok117 hok120

def hc114 : HCert := HCert.splitP 3 17 hc115 hc116
theorem hok114 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨17, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc114 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨17, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 17 hc115 hc116 (by decide) hok115 hok116

def hc110 : HCert := HCert.splitP 3 16 hc111 hc114
theorem hok110 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc110 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 16 hc111 hc114 (by decide) hok111 hok114

def hc108 : HCert := HCert.splitP 3 15 hc109 hc110
theorem hok108 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc108 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 15 hc109 hc110 (by decide) hok109 hok110

def hc107 : HCert := HCert.tight 4 hc108
theorem hok107 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨10, none, 1, none⟩] hc107 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨10, none, 1, none⟩] 4 hc108 (by decide) hok108

def hc106 : HCert := HCert.tight 3 hc107
theorem hok106 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨13, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc106 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨13, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 3 hc107 (by decide) hok107

def hc105 : HCert := HCert.tight 2 hc106
theorem hok105 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc105 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 2 hc106 (by decide) hok106

def hc154 : HCert := HCert.splitE 1 2 hc155 hc156
theorem hok154 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc154 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] 1 2 hc155 hc156 (by decide) hok155 hok156

def hc152 : HCert := HCert.splitE 0 3 hc153 hc154
theorem hok152 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc152 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] 0 3 hc153 hc154 (by decide) hok153 hok154

def hc150 : HCert := HCert.splitE 0 2 hc151 hc152
theorem hok150 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc150 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] 0 2 hc151 hc152 (by decide) hok151 hok152

def hc148 : HCert := HCert.splitE 2 1 hc149 hc150
theorem hok148 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc148 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] 2 1 hc149 hc150 (by decide) hok149 hok150

def hc146 : HCert := HCert.splitE 1 1 hc147 hc148
theorem hok146 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc146 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] 1 1 hc147 hc148 (by decide) hok147 hok148

def hc144 : HCert := HCert.splitE 0 1 hc145 hc146
theorem hok144 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc144 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] 0 1 hc145 hc146 (by decide) hok145 hok146

def hc142 : HCert := HCert.splitP 5 27 hc143 hc144
theorem hok142 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨23, none, 1, none⟩] hc142 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨23, none, 1, none⟩] 5 27 hc143 hc144 (by decide) hok143 hok144

def hc141 : HCert := HCert.tight 4 hc142
theorem hok141 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨20, none, 1, none⟩] hc141 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 hc142 (by decide) hok142

def hc139 : HCert := HCert.splitP 4 21 hc140 hc141
theorem hok139 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩, ⟨20, none, 1, none⟩] hc139 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 21 hc140 hc141 (by decide) hok140 hok141

def hc138 : HCert := HCert.tight 4 hc139
theorem hok138 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩, ⟨19, none, 1, none⟩] hc138 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 hc139 (by decide) hok139

def hc137 : HCert := HCert.tight 3 hc138
theorem hok137 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc137 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 hc138 (by decide) hok138

def hc135 : HCert := HCert.splitP 3 17 hc136 hc137
theorem hok135 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc135 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 17 hc136 hc137 (by decide) hok136 hok137

def hc134 : HCert := HCert.tight 4 hc135
theorem hok134 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨10, none, 1, none⟩] hc134 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨10, none, 1, none⟩] 4 hc135 (by decide) hok135

def hc133 : HCert := HCert.tight 3 hc134
theorem hok133 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc133 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 3 hc134 (by decide) hok134

def hc132 : HCert := HCert.tight 2 hc133
theorem hok132 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc132 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 2 hc133 (by decide) hok133

def hc131 : HCert := HCert.splitP 2 16 hc132 hc157
theorem hok131 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc131 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 2 16 hc132 hc157 (by decide) hok132 hok157

def hc129 : HCert := HCert.splitP 2 15 hc130 hc131
theorem hok129 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨13, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc129 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨13, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 2 15 hc130 hc131 (by decide) hok130 hok131

def hc104 : HCert := HCert.splitP 2 12 hc105 hc129
theorem hok104 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc104 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 2 12 hc105 hc129 (by decide) hok105 hok129

def hc102 : HCert := HCert.splitP 2 11 hc103 hc104
theorem hok102 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨11, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc102 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨11, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 2 11 hc103 hc104 (by decide) hok103 hok104

def hc2 : HCert := HCert.splitP 2 10 hc3 hc102
theorem hok2 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc2 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 2 10 hc3 hc102 (by decide) hok3 hok102

def hc0 : HCert := HCert.splitP 2 9 hc1 hc2
theorem hok0 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc0 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 2 9 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q7HBox

#print axioms LibAOmega6Q7HBox.cert_ok

#print axioms LibAOmega6Q7HBox.hok1
#print axioms LibAOmega6Q7HBox.hok7
#print axioms LibAOmega6Q7HBox.hok9
#print axioms LibAOmega6Q7HBox.hok11
#print axioms LibAOmega6Q7HBox.hok13
#print axioms LibAOmega6Q7HBox.hok15
#print axioms LibAOmega6Q7HBox.hok17
#print axioms LibAOmega6Q7HBox.hok19
#print axioms LibAOmega6Q7HBox.hok21
#print axioms LibAOmega6Q7HBox.hok23
#print axioms LibAOmega6Q7HBox.hok29
#print axioms LibAOmega6Q7HBox.hok34
#print axioms LibAOmega6Q7HBox.hok37
#print axioms LibAOmega6Q7HBox.hok39
#print axioms LibAOmega6Q7HBox.hok41
#print axioms LibAOmega6Q7HBox.hok43
#print axioms LibAOmega6Q7HBox.hok45
#print axioms LibAOmega6Q7HBox.hok47
#print axioms LibAOmega6Q7HBox.hok49
#print axioms LibAOmega6Q7HBox.hok51
#print axioms LibAOmega6Q7HBox.hok53
#print axioms LibAOmega6Q7HBox.hok55
#print axioms LibAOmega6Q7HBox.hok57
#print axioms LibAOmega6Q7HBox.hok59
#print axioms LibAOmega6Q7HBox.hok61
#print axioms LibAOmega6Q7HBox.hok63
#print axioms LibAOmega6Q7HBox.hok65
#print axioms LibAOmega6Q7HBox.hok67
#print axioms LibAOmega6Q7HBox.hok69
#print axioms LibAOmega6Q7HBox.hok71
#print axioms LibAOmega6Q7HBox.hok73
#print axioms LibAOmega6Q7HBox.hok75
#print axioms LibAOmega6Q7HBox.hok77
#print axioms LibAOmega6Q7HBox.hok79
#print axioms LibAOmega6Q7HBox.hok81
#print axioms LibAOmega6Q7HBox.hok83
#print axioms LibAOmega6Q7HBox.hok85
#print axioms LibAOmega6Q7HBox.hok87
#print axioms LibAOmega6Q7HBox.hok89
#print axioms LibAOmega6Q7HBox.hok91
#print axioms LibAOmega6Q7HBox.hok92
#print axioms LibAOmega6Q7HBox.hok94
#print axioms LibAOmega6Q7HBox.hok96
#print axioms LibAOmega6Q7HBox.hok98
#print axioms LibAOmega6Q7HBox.hok100
#print axioms LibAOmega6Q7HBox.hok101
#print axioms LibAOmega6Q7HBox.hok103
#print axioms LibAOmega6Q7HBox.hok109
#print axioms LibAOmega6Q7HBox.hok115
#print axioms LibAOmega6Q7HBox.hok121
#print axioms LibAOmega6Q7HBox.hok123
#print axioms LibAOmega6Q7HBox.hok125
#print axioms LibAOmega6Q7HBox.hok127
#print axioms LibAOmega6Q7HBox.hok128
#print axioms LibAOmega6Q7HBox.hok130
#print axioms LibAOmega6Q7HBox.hok136
#print axioms LibAOmega6Q7HBox.hok140
#print axioms LibAOmega6Q7HBox.hok143
#print axioms LibAOmega6Q7HBox.hok145
#print axioms LibAOmega6Q7HBox.hok147
#print axioms LibAOmega6Q7HBox.hok149
#print axioms LibAOmega6Q7HBox.hok151
#print axioms LibAOmega6Q7HBox.hok153
#print axioms LibAOmega6Q7HBox.hok155
#print axioms LibAOmega6Q7HBox.hok156
#print axioms LibAOmega6Q7HBox.hok157
#print axioms LibAOmega6Q7HBox.hok27
#print axioms LibAOmega6Q7HBox.hok113
#print axioms LibAOmega6Q7HBox.hok119
#print axioms LibAOmega6Q7HBox.hok26
#print axioms LibAOmega6Q7HBox.hok25
#print axioms LibAOmega6Q7HBox.hok90
#print axioms LibAOmega6Q7HBox.hok88
#print axioms LibAOmega6Q7HBox.hok86
#print axioms LibAOmega6Q7HBox.hok84
#print axioms LibAOmega6Q7HBox.hok82
#print axioms LibAOmega6Q7HBox.hok80
#print axioms LibAOmega6Q7HBox.hok78
#print axioms LibAOmega6Q7HBox.hok76
#print axioms LibAOmega6Q7HBox.hok74
#print axioms LibAOmega6Q7HBox.hok72
#print axioms LibAOmega6Q7HBox.hok70
#print axioms LibAOmega6Q7HBox.hok68
#print axioms LibAOmega6Q7HBox.hok66
#print axioms LibAOmega6Q7HBox.hok64
#print axioms LibAOmega6Q7HBox.hok62
#print axioms LibAOmega6Q7HBox.hok60
#print axioms LibAOmega6Q7HBox.hok58
#print axioms LibAOmega6Q7HBox.hok56
#print axioms LibAOmega6Q7HBox.hok54
#print axioms LibAOmega6Q7HBox.hok52
#print axioms LibAOmega6Q7HBox.hok50
#print axioms LibAOmega6Q7HBox.hok48
#print axioms LibAOmega6Q7HBox.hok46
#print axioms LibAOmega6Q7HBox.hok44
#print axioms LibAOmega6Q7HBox.hok42
#print axioms LibAOmega6Q7HBox.hok40
#print axioms LibAOmega6Q7HBox.hok38
#print axioms LibAOmega6Q7HBox.hok36
#print axioms LibAOmega6Q7HBox.hok35
#print axioms LibAOmega6Q7HBox.hok33
#print axioms LibAOmega6Q7HBox.hok32
#print axioms LibAOmega6Q7HBox.hok31
#print axioms LibAOmega6Q7HBox.hok99
#print axioms LibAOmega6Q7HBox.hok97
#print axioms LibAOmega6Q7HBox.hok95
#print axioms LibAOmega6Q7HBox.hok93
#print axioms LibAOmega6Q7HBox.hok30
#print axioms LibAOmega6Q7HBox.hok28
#print axioms LibAOmega6Q7HBox.hok24
#print axioms LibAOmega6Q7HBox.hok22
#print axioms LibAOmega6Q7HBox.hok20
#print axioms LibAOmega6Q7HBox.hok18
#print axioms LibAOmega6Q7HBox.hok16
#print axioms LibAOmega6Q7HBox.hok14
#print axioms LibAOmega6Q7HBox.hok12
#print axioms LibAOmega6Q7HBox.hok10
#print axioms LibAOmega6Q7HBox.hok8
#print axioms LibAOmega6Q7HBox.hok6
#print axioms LibAOmega6Q7HBox.hok5
#print axioms LibAOmega6Q7HBox.hok4
#print axioms LibAOmega6Q7HBox.hok3
#print axioms LibAOmega6Q7HBox.hok112
#print axioms LibAOmega6Q7HBox.hok111
#print axioms LibAOmega6Q7HBox.hok118
#print axioms LibAOmega6Q7HBox.hok117
#print axioms LibAOmega6Q7HBox.hok126
#print axioms LibAOmega6Q7HBox.hok124
#print axioms LibAOmega6Q7HBox.hok122
#print axioms LibAOmega6Q7HBox.hok120
#print axioms LibAOmega6Q7HBox.hok116
#print axioms LibAOmega6Q7HBox.hok114
#print axioms LibAOmega6Q7HBox.hok110
#print axioms LibAOmega6Q7HBox.hok108
#print axioms LibAOmega6Q7HBox.hok107
#print axioms LibAOmega6Q7HBox.hok106
#print axioms LibAOmega6Q7HBox.hok105
#print axioms LibAOmega6Q7HBox.hok154
#print axioms LibAOmega6Q7HBox.hok152
#print axioms LibAOmega6Q7HBox.hok150
#print axioms LibAOmega6Q7HBox.hok148
#print axioms LibAOmega6Q7HBox.hok146
#print axioms LibAOmega6Q7HBox.hok144
#print axioms LibAOmega6Q7HBox.hok142
#print axioms LibAOmega6Q7HBox.hok141
#print axioms LibAOmega6Q7HBox.hok139
#print axioms LibAOmega6Q7HBox.hok138
#print axioms LibAOmega6Q7HBox.hok137
#print axioms LibAOmega6Q7HBox.hok135
#print axioms LibAOmega6Q7HBox.hok134
#print axioms LibAOmega6Q7HBox.hok133
#print axioms LibAOmega6Q7HBox.hok132
#print axioms LibAOmega6Q7HBox.hok131
#print axioms LibAOmega6Q7HBox.hok129
#print axioms LibAOmega6Q7HBox.hok104
#print axioms LibAOmega6Q7HBox.hok102
#print axioms LibAOmega6Q7HBox.hok2
#print axioms LibAOmega6Q7HBox.hok0
