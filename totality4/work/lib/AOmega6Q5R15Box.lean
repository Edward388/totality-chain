/-
  lib/AOmega6Q5R15Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R15 above the chunks (133 inner nodes, 1 holes, 130 chunks in 12 modules, 193733 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R15C00
import lib.AOmega6Q5R15C01
import lib.AOmega6Q5R15C02
import lib.AOmega6Q5R15C03
import lib.AOmega6Q5R15C04
import lib.AOmega6Q5R15C05
import lib.AOmega6Q5R15C06
import lib.AOmega6Q5R15C07
import lib.AOmega6Q5R15C08
import lib.AOmega6Q5R15C09
import lib.AOmega6Q5R15C10
import lib.AOmega6Q5R15C11

set_option maxRecDepth 100000

namespace LibAOmega6Q5R15Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R15C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, (some 177), 1, none⟩, ⟨174, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R15C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R15C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨174, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R15C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R15C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨179, (some 179), 1, none⟩, ⟨174, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R15C00.ok5

def hc7 : HCert := HCert.base LibAOmega6Q5R15C00.c7
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨174, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q5R15C00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q5R15C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨181, (some 189), 1, none⟩, ⟨174, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R15C00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q5R15C00.c11
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨174, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5R15C00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5R15C00.c13
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨174, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5R15C00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q5R15C00.c15
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨174, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q5R15C00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q5R15C00.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨174, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R15C00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q5R15C00.c19
theorem hok19 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨174, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q5R15C00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q5R15C00.c21
theorem hok21 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨197, (some 197), 1, none⟩, ⟨174, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q5R15C00.ok21

def hc23 : HCert := HCert.base LibAOmega6Q5R15C00.c23
theorem hok23 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨174, none, 1, none⟩] hc23 = true := base_okH LibAOmega6Q5R15C00.ok23

def hc25 : HCert := HCert.base LibAOmega6Q5R15C00.c25
theorem hok25 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨199, (some 209), 1, none⟩, ⟨174, none, 1, none⟩] hc25 = true := base_okH LibAOmega6Q5R15C00.ok25

def hc27 : HCert := HCert.base LibAOmega6Q5R15C00.c27
theorem hok27 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨210, (some 210), 1, none⟩, ⟨174, none, 1, none⟩] hc27 = true := base_okH LibAOmega6Q5R15C00.ok27

def hc29 : HCert := HCert.base LibAOmega6Q5R15C00.c29
theorem hok29 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨211, (some 221), 1, none⟩, ⟨174, none, 1, none⟩] hc29 = true := base_okH LibAOmega6Q5R15C00.ok29

def hc31 : HCert := HCert.base LibAOmega6Q5R15C00.c31
theorem hok31 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨222, (some 222), 1, none⟩, ⟨174, none, 1, none⟩] hc31 = true := base_okH LibAOmega6Q5R15C00.ok31

def hc33 : HCert := HCert.base LibAOmega6Q5R15C00.c33
theorem hok33 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨223, (some 225), 1, none⟩, ⟨174, none, 1, none⟩] hc33 = true := base_okH LibAOmega6Q5R15C00.ok33

def hc35 : HCert := HCert.base LibAOmega6Q5R15C00.c35
theorem hok35 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨174, none, 1, none⟩] hc35 = true := base_okH LibAOmega6Q5R15C00.ok35

def hc37 : HCert := HCert.base LibAOmega6Q5R15C00.c37
theorem hok37 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨227, (some 227), 1, none⟩, ⟨174, none, 1, none⟩] hc37 = true := base_okH LibAOmega6Q5R15C00.ok37

def hc39 : HCert := HCert.base LibAOmega6Q5R15C00.c39
theorem hok39 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨228, (some 228), 1, none⟩, ⟨174, none, 1, none⟩] hc39 = true := base_okH LibAOmega6Q5R15C00.ok39

def hc41 : HCert := HCert.base LibAOmega6Q5R15C00.c41
theorem hok41 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨229, (some 231), 1, none⟩, ⟨174, none, 1, none⟩] hc41 = true := base_okH LibAOmega6Q5R15C00.ok41

def hc46 : HCert := HCert.base LibAOmega6Q5R15C00.c46
theorem hok46 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨233, (some 237), 1, none⟩, ⟨174, none, 1, none⟩] hc46 = true := base_okH LibAOmega6Q5R15C00.ok46

def hc50 : HCert := HCert.base LibAOmega6Q5R15C00.c50
theorem hok50 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨239, (some 239), 1, none⟩] hc50 = true := base_okH LibAOmega6Q5R15C00.ok50

def hc52 : HCert := HCert.base LibAOmega6Q5R15C00.c52
theorem hok52 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨240, none, 1, none⟩] hc52 = true := base_okH LibAOmega6Q5R15C00.ok52

def hc54 : HCert := HCert.base LibAOmega6Q5R15C00.c54
theorem hok54 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, (some 1)⟩, ⟨172, (some 172), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨240, none, 1, none⟩] hc54 = true := base_okH LibAOmega6Q5R15C00.ok54

def hc56 : HCert := HCert.base LibAOmega6Q5R15C00.c56
theorem hok56 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨238, (some 238), 1, (some 1)⟩, ⟨240, none, 1, none⟩] hc56 = true := base_okH LibAOmega6Q5R15C00.ok56

def hc59 : HCert := HCert.base LibAOmega6Q5R15C00.c59
theorem hok59 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 1, (some 1)⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] hc59 = true := base_okH LibAOmega6Q5R15C00.ok59

def hc61 : HCert := HCert.base LibAOmega6Q5R15C00.c61
theorem hok61 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] hc61 = true := base_okH LibAOmega6Q5R15C00.ok61

def hc63 : HCert := HCert.base LibAOmega6Q5R15C00.c63
theorem hok63 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] hc63 = true := base_okH LibAOmega6Q5R15C00.ok63

def hc65 : HCert := HCert.base LibAOmega6Q5R15C00.c65
theorem hok65 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, (some 2)⟩, ⟨172, (some 172), 2, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] hc65 = true := base_okH LibAOmega6Q5R15C00.ok65

def hc67 : HCert := HCert.base LibAOmega6Q5R15C00.c67
theorem hok67 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, (some 3)⟩, ⟨172, (some 172), 2, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] hc67 = true := base_okH LibAOmega6Q5R15C00.ok67

def hc69 : HCert := HCert.base LibAOmega6Q5R15C00.c69
theorem hok69 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 2, (some 2)⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] hc69 = true := base_okH LibAOmega6Q5R15C00.ok69

def hc71 : HCert := HCert.base LibAOmega6Q5R15C00.c71
theorem hok71 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 3, (some 3)⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] hc71 = true := base_okH LibAOmega6Q5R15C00.ok71

def hc73 : HCert := HCert.base LibAOmega6Q5R15C00.c73
theorem hok73 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨238, (some 238), 2, (some 2)⟩, ⟨240, none, 1, none⟩] hc73 = true := base_okH LibAOmega6Q5R15C00.ok73

def hc75 : HCert := HCert.base LibAOmega6Q5R15C00.c75
theorem hok75 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨238, (some 238), 3, (some 3)⟩, ⟨240, none, 1, none⟩] hc75 = true := base_okH LibAOmega6Q5R15C00.ok75

def hc77 : HCert := HCert.base LibAOmega6Q5R15C00.c77
theorem hok77 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨238, (some 238), 4, none⟩, ⟨240, none, 1, none⟩] hc77 = true := base_okH LibAOmega6Q5R15C00.ok77

def hc79 : HCert := HCert.base LibAOmega6Q5R15C00.c79
theorem hok79 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨238, (some 238), 4, none⟩, ⟨240, none, 1, none⟩] hc79 = true := base_okH LibAOmega6Q5R15C00.ok79

def hc81 : HCert := HCert.base LibAOmega6Q5R15C00.c81
theorem hok81 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, (some 4)⟩, ⟨172, (some 172), 4, none⟩, ⟨238, (some 238), 4, none⟩, ⟨240, none, 1, none⟩] hc81 = true := base_okH LibAOmega6Q5R15C00.ok81

def hc83 : HCert := HCert.base LibAOmega6Q5R15C00.c83
theorem hok83 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, (some 5)⟩, ⟨172, (some 172), 4, none⟩, ⟨238, (some 238), 4, none⟩, ⟨240, none, 1, none⟩] hc83 = true := base_okH LibAOmega6Q5R15C00.ok83

def hc85 : HCert := HCert.base LibAOmega6Q5R15C00.c85
theorem hok85 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 4, (some 4)⟩, ⟨238, (some 238), 4, none⟩, ⟨240, none, 1, none⟩] hc85 = true := base_okH LibAOmega6Q5R15C00.ok85

def hc88 : HCert := HCert.base LibAOmega6Q5R15C00.c88
theorem hok88 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 5, (some 5)⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] hc88 = true := base_okH LibAOmega6Q5R15C00.ok88

def hc90 : HCert := HCert.base LibAOmega6Q5R15C00.c90
theorem hok90 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] hc90 = true := base_okH LibAOmega6Q5R15C00.ok90

def hc92 : HCert := HCert.base LibAOmega6Q5R15C00.c92
theorem hok92 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] hc92 = true := base_okH LibAOmega6Q5R15C00.ok92

def hc94 : HCert := HCert.base LibAOmega6Q5R15C00.c94
theorem hok94 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, (some 6)⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] hc94 = true := base_okH LibAOmega6Q5R15C00.ok94

def hc96 : HCert := HCert.base LibAOmega6Q5R15C00.c96
theorem hok96 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, (some 7)⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] hc96 = true := base_okH LibAOmega6Q5R15C00.ok96

def hc98 : HCert := HCert.base LibAOmega6Q5R15C01.c98
theorem hok98 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] hc98 = true := base_okH LibAOmega6Q5R15C01.ok98

def hc100 : HCert := HCert.base LibAOmega6Q5R15C01.c100
theorem hok100 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 7, (some 7)⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] hc100 = true := base_okH LibAOmega6Q5R15C01.ok100

def hc102 : HCert := HCert.base LibAOmega6Q5R15C01.c102
theorem hok102 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, (some 481), 1, none⟩] hc102 = true := base_okH LibAOmega6Q5R15C01.ok102

def hc104 : HCert := HCert.base LibAOmega6Q5R15C01.c104
theorem hok104 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨482, (some 485), 1, none⟩] hc104 = true := base_okH LibAOmega6Q5R15C01.ok104

def hc106 : HCert := HCert.base LibAOmega6Q5R15C01.c106
theorem hok106 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨486, (some 973), 1, none⟩] hc106 = true := base_okH LibAOmega6Q5R15C01.ok106

def hc108 : HCert := HCert.base LibAOmega6Q5R15C01.c108
theorem hok108 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨974, (some 975), 1, none⟩] hc108 = true := base_okH LibAOmega6Q5R15C01.ok108

def hc110 : HCert := HCert.base LibAOmega6Q5R15C01.c110
theorem hok110 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨976, (some 1953), 1, none⟩] hc110 = true := base_okH LibAOmega6Q5R15C01.ok110

def hc112 : HCert := HCert.base LibAOmega6Q5R15C01.c112
theorem hok112 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨1954, (some 1971), 1, none⟩] hc112 = true := base_okH LibAOmega6Q5R15C01.ok112

def hc114 : HCert := HCert.base LibAOmega6Q5R15C01.c114
theorem hok114 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨1972, (some 3945), 1, none⟩] hc114 = true := base_okH LibAOmega6Q5R15C01.ok114

def hc116 : HCert := HCert.base LibAOmega6Q5R15C01.c116
theorem hok116 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨3946, (some 7893), 1, none⟩] hc116 = true := base_okH LibAOmega6Q5R15C01.ok116

def hc118 : HCert := HCert.base LibAOmega6Q5R15C01.c118
theorem hok118 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨7894, (some 7899), 1, none⟩] hc118 = true := base_okH LibAOmega6Q5R15C01.ok118

def hc120 : HCert := HCert.base LibAOmega6Q5R15C02.c120
theorem hok120 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨7900, (some 15801), 1, none⟩] hc120 = true := base_okH LibAOmega6Q5R15C02.ok120

def hc121 : HCert := HCert.base LibAOmega6Q5R15C03.c121
theorem hok121 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨15802, none, 1, none⟩] hc121 = true := base_okH LibAOmega6Q5R15C03.ok121

def hc123 : HCert := HCert.base LibAOmega6Q5R15C03.c123
theorem hok123 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 5, none⟩, ⟨238, (some 238), 5, (some 5)⟩, ⟨240, none, 1, none⟩] hc123 = true := base_okH LibAOmega6Q5R15C03.ok123

def hc125 : HCert := HCert.base LibAOmega6Q5R15C03.c125
theorem hok125 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 5, (some 5)⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] hc125 = true := base_okH LibAOmega6Q5R15C03.ok125

def hc127 : HCert := HCert.base LibAOmega6Q5R15C03.c127
theorem hok127 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] hc127 = true := base_okH LibAOmega6Q5R15C03.ok127

def hc129 : HCert := HCert.base LibAOmega6Q5R15C03.c129
theorem hok129 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] hc129 = true := base_okH LibAOmega6Q5R15C03.ok129

def hc131 : HCert := HCert.base LibAOmega6Q5R15C03.c131
theorem hok131 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, (some 6)⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] hc131 = true := base_okH LibAOmega6Q5R15C03.ok131

def hc133 : HCert := HCert.base LibAOmega6Q5R15C03.c133
theorem hok133 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, (some 7)⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] hc133 = true := base_okH LibAOmega6Q5R15C03.ok133

def hc136 : HCert := HCert.base LibAOmega6Q5R15C03.c136
theorem hok136 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 6, (some 6)⟩, ⟨240, none, 1, none⟩] hc136 = true := base_okH LibAOmega6Q5R15C03.ok136

def hc138 : HCert := HCert.base LibAOmega6Q5R15C03.c138
theorem hok138 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 7, (some 7)⟩, ⟨240, none, 1, none⟩] hc138 = true := base_okH LibAOmega6Q5R15C03.ok138

def hc140 : HCert := HCert.base LibAOmega6Q5R15C03.c140
theorem hok140 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨240, (some 481), 1, none⟩] hc140 = true := base_okH LibAOmega6Q5R15C03.ok140

def hc142 : HCert := HCert.base LibAOmega6Q5R15C03.c142
theorem hok142 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨482, (some 485), 1, none⟩] hc142 = true := base_okH LibAOmega6Q5R15C03.ok142

def hc144 : HCert := HCert.base LibAOmega6Q5R15C03.c144
theorem hok144 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨486, (some 973), 1, none⟩] hc144 = true := base_okH LibAOmega6Q5R15C03.ok144

def hc146 : HCert := HCert.base LibAOmega6Q5R15C03.c146
theorem hok146 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨974, (some 975), 1, none⟩] hc146 = true := base_okH LibAOmega6Q5R15C03.ok146

def hc148 : HCert := HCert.base LibAOmega6Q5R15C03.c148
theorem hok148 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨976, (some 1953), 1, none⟩] hc148 = true := base_okH LibAOmega6Q5R15C03.ok148

def hc150 : HCert := HCert.base LibAOmega6Q5R15C03.c150
theorem hok150 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨1954, (some 1971), 1, none⟩] hc150 = true := base_okH LibAOmega6Q5R15C03.ok150

def hc152 : HCert := HCert.base LibAOmega6Q5R15C03.c152
theorem hok152 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨1972, (some 3945), 1, none⟩] hc152 = true := base_okH LibAOmega6Q5R15C03.ok152

def hc154 : HCert := HCert.base LibAOmega6Q5R15C03.c154
theorem hok154 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨3946, (some 7893), 1, none⟩] hc154 = true := base_okH LibAOmega6Q5R15C03.ok154

def hc156 : HCert := HCert.base LibAOmega6Q5R15C03.c156
theorem hok156 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨7894, (some 7899), 1, none⟩] hc156 = true := base_okH LibAOmega6Q5R15C03.ok156

def hc158 : HCert := HCert.base LibAOmega6Q5R15C04.c158
theorem hok158 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨7900, (some 15801), 1, none⟩] hc158 = true := base_okH LibAOmega6Q5R15C04.ok158

def hc159 : HCert := HCert.base LibAOmega6Q5R15C05.c159
theorem hok159 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨15802, none, 1, none⟩] hc159 = true := base_okH LibAOmega6Q5R15C05.ok159

def hc161 : HCert := HCert.base LibAOmega6Q5R15C05.c161
theorem hok161 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 7, (some 7)⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] hc161 = true := base_okH LibAOmega6Q5R15C05.ok161

def hc163 : HCert := HCert.base LibAOmega6Q5R15C05.c163
theorem hok163 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 6, (some 6)⟩, ⟨240, none, 1, none⟩] hc163 = true := base_okH LibAOmega6Q5R15C05.ok163

def hc165 : HCert := HCert.base LibAOmega6Q5R15C05.c165
theorem hok165 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 7, (some 7)⟩, ⟨240, none, 1, none⟩] hc165 = true := base_okH LibAOmega6Q5R15C05.ok165

def hc167 : HCert := HCert.base LibAOmega6Q5R15C05.c167
theorem hok167 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨240, (some 481), 1, none⟩] hc167 = true := base_okH LibAOmega6Q5R15C05.ok167

def hc169 : HCert := HCert.base LibAOmega6Q5R15C05.c169
theorem hok169 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨482, (some 485), 1, none⟩] hc169 = true := base_okH LibAOmega6Q5R15C05.ok169

def hc171 : HCert := HCert.base LibAOmega6Q5R15C05.c171
theorem hok171 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨486, (some 973), 1, none⟩] hc171 = true := base_okH LibAOmega6Q5R15C05.ok171

def hc173 : HCert := HCert.base LibAOmega6Q5R15C05.c173
theorem hok173 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨974, (some 975), 1, none⟩] hc173 = true := base_okH LibAOmega6Q5R15C05.ok173

def hc175 : HCert := HCert.base LibAOmega6Q5R15C05.c175
theorem hok175 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨976, (some 1953), 1, none⟩] hc175 = true := base_okH LibAOmega6Q5R15C05.ok175

def hc177 : HCert := HCert.base LibAOmega6Q5R15C05.c177
theorem hok177 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨1954, (some 1971), 1, none⟩] hc177 = true := base_okH LibAOmega6Q5R15C05.ok177

def hc179 : HCert := HCert.base LibAOmega6Q5R15C05.c179
theorem hok179 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨1972, (some 3945), 1, none⟩] hc179 = true := base_okH LibAOmega6Q5R15C05.ok179

def hc181 : HCert := HCert.base LibAOmega6Q5R15C05.c181
theorem hok181 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨3946, (some 7893), 1, none⟩] hc181 = true := base_okH LibAOmega6Q5R15C05.ok181

def hc183 : HCert := HCert.base LibAOmega6Q5R15C05.c183
theorem hok183 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨7894, (some 7899), 1, none⟩] hc183 = true := base_okH LibAOmega6Q5R15C05.ok183

def hc185 : HCert := HCert.base LibAOmega6Q5R15C06.c185
theorem hok185 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨7900, (some 15801), 1, none⟩] hc185 = true := base_okH LibAOmega6Q5R15C06.ok185

def hc186 : HCert := HCert.base LibAOmega6Q5R15C07.c186
theorem hok186 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨15802, none, 1, none⟩] hc186 = true := base_okH LibAOmega6Q5R15C07.ok186

def hc187 : HCert := HCert.base LibAOmega6Q5R15C07.c187
theorem hok187 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] hc187 = true := base_okH LibAOmega6Q5R15C07.ok187

def hc189 : HCert := HCert.base LibAOmega6Q5R15C07.c189
theorem hok189 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨239, (some 239), 1, none⟩, ⟨174, none, 1, none⟩] hc189 = true := base_okH LibAOmega6Q5R15C07.ok189

def hc193 : HCert := HCert.base LibAOmega6Q5R15C07.c193
theorem hok193 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨241, (some 249), 1, none⟩] hc193 = true := base_okH LibAOmega6Q5R15C07.ok193

def hc195 : HCert := HCert.base LibAOmega6Q5R15C07.c195
theorem hok195 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨250, none, 1, none⟩] hc195 = true := base_okH LibAOmega6Q5R15C07.ok195

def hc197 : HCert := HCert.base LibAOmega6Q5R15C07.c197
theorem hok197 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, (some 1)⟩, ⟨172, (some 172), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨250, none, 1, none⟩] hc197 = true := base_okH LibAOmega6Q5R15C07.ok197

def hc200 : HCert := HCert.base LibAOmega6Q5R15C07.c200
theorem hok200 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 1, (some 1)⟩, ⟨240, (some 240), 1, none⟩, ⟨250, none, 1, none⟩] hc200 = true := base_okH LibAOmega6Q5R15C07.ok200

def hc202 : HCert := HCert.base LibAOmega6Q5R15C07.c202
theorem hok202 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨240, (some 240), 1, (some 1)⟩, ⟨250, none, 1, none⟩] hc202 = true := base_okH LibAOmega6Q5R15C07.ok202

def hc204 : HCert := HCert.base LibAOmega6Q5R15C07.c204
theorem hok204 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨240, (some 240), 2, none⟩, ⟨250, none, 1, none⟩] hc204 = true := base_okH LibAOmega6Q5R15C07.ok204

def hc206 : HCert := HCert.base LibAOmega6Q5R15C07.c206
theorem hok206 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨240, (some 240), 2, none⟩, ⟨250, none, 1, none⟩] hc206 = true := base_okH LibAOmega6Q5R15C07.ok206

def hc208 : HCert := HCert.base LibAOmega6Q5R15C07.c208
theorem hok208 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, (some 2)⟩, ⟨172, (some 172), 2, none⟩, ⟨240, (some 240), 2, none⟩, ⟨250, none, 1, none⟩] hc208 = true := base_okH LibAOmega6Q5R15C07.ok208

def hc210 : HCert := HCert.base LibAOmega6Q5R15C07.c210
theorem hok210 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, (some 3)⟩, ⟨172, (some 172), 2, none⟩, ⟨240, (some 240), 2, none⟩, ⟨250, none, 1, none⟩] hc210 = true := base_okH LibAOmega6Q5R15C07.ok210

def hc212 : HCert := HCert.base LibAOmega6Q5R15C07.c212
theorem hok212 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 2, (some 2)⟩, ⟨240, (some 240), 2, none⟩, ⟨250, none, 1, none⟩] hc212 = true := base_okH LibAOmega6Q5R15C07.ok212

def hc214 : HCert := HCert.base LibAOmega6Q5R15C07.c214
theorem hok214 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 3, (some 3)⟩, ⟨240, (some 240), 2, none⟩, ⟨250, none, 1, none⟩] hc214 = true := base_okH LibAOmega6Q5R15C07.ok214

def hc216 : HCert := HCert.base LibAOmega6Q5R15C07.c216
theorem hok216 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨240, (some 240), 2, (some 2)⟩, ⟨250, none, 1, none⟩] hc216 = true := base_okH LibAOmega6Q5R15C07.ok216

def hc218 : HCert := HCert.base LibAOmega6Q5R15C07.c218
theorem hok218 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨240, (some 240), 3, (some 3)⟩, ⟨250, none, 1, none⟩] hc218 = true := base_okH LibAOmega6Q5R15C07.ok218

def hc220 : HCert := HCert.base LibAOmega6Q5R15C07.c220
theorem hok220 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨240, (some 240), 4, none⟩, ⟨250, none, 1, none⟩] hc220 = true := base_okH LibAOmega6Q5R15C07.ok220

def hc222 : HCert := HCert.base LibAOmega6Q5R15C07.c222
theorem hok222 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨240, (some 240), 4, none⟩, ⟨250, none, 1, none⟩] hc222 = true := base_okH LibAOmega6Q5R15C07.ok222

def hc224 : HCert := HCert.base LibAOmega6Q5R15C07.c224
theorem hok224 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, (some 4)⟩, ⟨172, (some 172), 4, none⟩, ⟨240, (some 240), 4, none⟩, ⟨250, none, 1, none⟩] hc224 = true := base_okH LibAOmega6Q5R15C07.ok224

def hc226 : HCert := HCert.base LibAOmega6Q5R15C07.c226
theorem hok226 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, (some 5)⟩, ⟨172, (some 172), 4, none⟩, ⟨240, (some 240), 4, none⟩, ⟨250, none, 1, none⟩] hc226 = true := base_okH LibAOmega6Q5R15C07.ok226

def hc228 : HCert := HCert.base LibAOmega6Q5R15C07.c228
theorem hok228 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 4, (some 4)⟩, ⟨240, (some 240), 4, none⟩, ⟨250, none, 1, none⟩] hc228 = true := base_okH LibAOmega6Q5R15C07.ok228

def hc230 : HCert := HCert.base LibAOmega6Q5R15C07.c230
theorem hok230 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 5, none⟩, ⟨240, (some 240), 4, (some 4)⟩, ⟨250, none, 1, none⟩] hc230 = true := base_okH LibAOmega6Q5R15C07.ok230

def hc232 : HCert := HCert.base LibAOmega6Q5R15C07.c232
theorem hok232 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 5, (some 5)⟩, ⟨240, (some 240), 5, none⟩, ⟨250, none, 1, none⟩] hc232 = true := base_okH LibAOmega6Q5R15C07.ok232

def hc234 : HCert := HCert.base LibAOmega6Q5R15C07.c234
theorem hok234 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨240, (some 240), 5, (some 5)⟩, ⟨250, none, 1, none⟩] hc234 = true := base_okH LibAOmega6Q5R15C07.ok234

def hc236 : HCert := HCert.base LibAOmega6Q5R15C07.c236
theorem hok236 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨240, (some 240), 6, none⟩, ⟨250, none, 1, none⟩] hc236 = true := base_okH LibAOmega6Q5R15C07.ok236

def hc238 : HCert := HCert.base LibAOmega6Q5R15C07.c238
theorem hok238 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨240, (some 240), 6, none⟩, ⟨250, none, 1, none⟩] hc238 = true := base_okH LibAOmega6Q5R15C07.ok238

def hc240 : HCert := HCert.base LibAOmega6Q5R15C07.c240
theorem hok240 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, (some 6)⟩, ⟨172, (some 172), 6, none⟩, ⟨240, (some 240), 6, none⟩, ⟨250, none, 1, none⟩] hc240 = true := base_okH LibAOmega6Q5R15C07.ok240

def hc242 : HCert := HCert.base LibAOmega6Q5R15C07.c242
theorem hok242 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, (some 7)⟩, ⟨172, (some 172), 6, none⟩, ⟨240, (some 240), 6, none⟩, ⟨250, none, 1, none⟩] hc242 = true := base_okH LibAOmega6Q5R15C07.ok242

def hc244 : HCert := HCert.base LibAOmega6Q5R15C08.c244
theorem hok244 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨240, (some 240), 6, none⟩, ⟨250, none, 1, none⟩] hc244 = true := base_okH LibAOmega6Q5R15C08.ok244

def hc245 : HCert := HCert.base LibAOmega6Q5R15C09.c245
theorem hok245 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 7, none⟩, ⟨240, (some 240), 6, none⟩, ⟨250, none, 1, none⟩] hc245 = true := base_okH LibAOmega6Q5R15C09.ok245

def hc246 : HCert := HCert.base LibAOmega6Q5R15C09.c246
theorem hok246 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨250, none, 1, none⟩] hc246 = true := base_okH LibAOmega6Q5R15C09.ok246

def hc248 : HCert := HCert.base LibAOmega6Q5R15C09.c248
theorem hok248 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨241, (some 249), 1, none⟩, ⟨174, none, 1, none⟩] hc248 = true := base_okH LibAOmega6Q5R15C09.ok248

def hc250 : HCert := HCert.base LibAOmega6Q5R15C09.c250
theorem hok250 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨174, none, 1, none⟩] hc250 = true := base_okH LibAOmega6Q5R15C09.ok250

def hc252 : HCert := HCert.base LibAOmega6Q5R15C09.c252
theorem hok252 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨251, (some 255), 1, none⟩, ⟨174, none, 1, none⟩] hc252 = true := base_okH LibAOmega6Q5R15C09.ok252

def hc254 : HCert := HCert.base LibAOmega6Q5R15C10.c254
theorem hok254 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨256, (some 256), 1, none⟩, ⟨174, none, 1, none⟩] hc254 = true := base_okH LibAOmega6Q5R15C10.ok254

def hc256 : HCert := HCert.base LibAOmega6Q5R15C10.c256
theorem hok256 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨257, (some 261), 1, none⟩, ⟨174, none, 1, none⟩] hc256 = true := base_okH LibAOmega6Q5R15C10.ok256

def hc258 : HCert := HCert.base LibAOmega6Q5R15C10.c258
theorem hok258 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨174, none, 1, none⟩] hc258 = true := base_okH LibAOmega6Q5R15C10.ok258

def hc260 : HCert := HCert.base LibAOmega6Q5R15C10.c260
theorem hok260 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨263, (some 267), 1, none⟩, ⟨174, none, 1, none⟩] hc260 = true := base_okH LibAOmega6Q5R15C10.ok260

def hc262 : HCert := HCert.base LibAOmega6Q5R15C10.c262
theorem hok262 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨174, none, 1, none⟩] hc262 = true := base_okH LibAOmega6Q5R15C10.ok262

def hc263 : HCert := HCert.base LibAOmega6Q5R15C11.c263
theorem hok263 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨269, none, 1, none⟩, ⟨174, none, 1, none⟩] hc263 = true := base_okH LibAOmega6Q5R15C11.ok263

def hc44 : HCert := HCert.hole
theorem hok44 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨233, none, 1, none⟩] hc44 = true := hole_okH (by decide)

def hc43 : HCert := HCert.tight 4 hc44
theorem hok43 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨174, none, 1, none⟩] hc43 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨174, none, 1, none⟩] 4 hc44 (by decide) hok44

def hc119 : HCert := HCert.splitP 5 15801 hc120 hc121
theorem hok119 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨7900, none, 1, none⟩] hc119 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨7900, none, 1, none⟩] 5 15801 hc120 hc121 (by decide) hok120 hok121

def hc117 : HCert := HCert.splitP 5 7899 hc118 hc119
theorem hok117 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨7894, none, 1, none⟩] hc117 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨7894, none, 1, none⟩] 5 7899 hc118 hc119 (by decide) hok118 hok119

def hc115 : HCert := HCert.splitP 5 7893 hc116 hc117
theorem hok115 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨3946, none, 1, none⟩] hc115 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨3946, none, 1, none⟩] 5 7893 hc116 hc117 (by decide) hok116 hok117

def hc113 : HCert := HCert.splitP 5 3945 hc114 hc115
theorem hok113 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨1972, none, 1, none⟩] hc113 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨1972, none, 1, none⟩] 5 3945 hc114 hc115 (by decide) hok114 hok115

def hc111 : HCert := HCert.splitP 5 1971 hc112 hc113
theorem hok111 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨1954, none, 1, none⟩] hc111 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨1954, none, 1, none⟩] 5 1971 hc112 hc113 (by decide) hok112 hok113

def hc109 : HCert := HCert.splitP 5 1953 hc110 hc111
theorem hok109 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨976, none, 1, none⟩] hc109 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨976, none, 1, none⟩] 5 1953 hc110 hc111 (by decide) hok110 hok111

def hc107 : HCert := HCert.splitP 5 975 hc108 hc109
theorem hok107 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨974, none, 1, none⟩] hc107 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨974, none, 1, none⟩] 5 975 hc108 hc109 (by decide) hok108 hok109

def hc105 : HCert := HCert.splitP 5 973 hc106 hc107
theorem hok105 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨486, none, 1, none⟩] hc105 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨486, none, 1, none⟩] 5 973 hc106 hc107 (by decide) hok106 hok107

def hc103 : HCert := HCert.splitP 5 485 hc104 hc105
theorem hok103 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨482, none, 1, none⟩] hc103 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨482, none, 1, none⟩] 5 485 hc104 hc105 (by decide) hok104 hok105

def hc101 : HCert := HCert.splitP 5 481 hc102 hc103
theorem hok101 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] hc101 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] 5 481 hc102 hc103 (by decide) hok102 hok103

def hc99 : HCert := HCert.splitE 3 7 hc100 hc101
theorem hok99 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 7, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] hc99 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 7, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] 3 7 hc100 hc101 (by decide) hok100 hok101

def hc97 : HCert := HCert.splitE 3 6 hc98 hc99
theorem hok97 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] hc97 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] 3 6 hc98 hc99 (by decide) hok98 hok99

def hc95 : HCert := HCert.splitE 2 7 hc96 hc97
theorem hok95 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] hc95 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] 2 7 hc96 hc97 (by decide) hok96 hok97

def hc93 : HCert := HCert.splitE 2 6 hc94 hc95
theorem hok93 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] hc93 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] 2 6 hc94 hc95 (by decide) hok94 hok95

def hc91 : HCert := HCert.splitE 0 7 hc92 hc93
theorem hok91 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] hc91 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] 0 7 hc92 hc93 (by decide) hok92 hok93

def hc89 : HCert := HCert.splitE 0 6 hc90 hc91
theorem hok89 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] hc89 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] 0 6 hc90 hc91 (by decide) hok90 hok91

def hc87 : HCert := HCert.splitE 3 5 hc88 hc89
theorem hok87 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 5, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] hc87 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 5, none⟩, ⟨238, (some 238), 4, (some 4)⟩, ⟨240, none, 1, none⟩] 3 5 hc88 hc89 (by decide) hok88 hok89

def hc157 : HCert := HCert.splitP 5 15801 hc158 hc159
theorem hok157 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨7900, none, 1, none⟩] hc157 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨7900, none, 1, none⟩] 5 15801 hc158 hc159 (by decide) hok158 hok159

def hc155 : HCert := HCert.splitP 5 7899 hc156 hc157
theorem hok155 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨7894, none, 1, none⟩] hc155 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨7894, none, 1, none⟩] 5 7899 hc156 hc157 (by decide) hok156 hok157

def hc153 : HCert := HCert.splitP 5 7893 hc154 hc155
theorem hok153 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨3946, none, 1, none⟩] hc153 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨3946, none, 1, none⟩] 5 7893 hc154 hc155 (by decide) hok154 hok155

def hc151 : HCert := HCert.splitP 5 3945 hc152 hc153
theorem hok151 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨1972, none, 1, none⟩] hc151 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨1972, none, 1, none⟩] 5 3945 hc152 hc153 (by decide) hok152 hok153

def hc149 : HCert := HCert.splitP 5 1971 hc150 hc151
theorem hok149 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨1954, none, 1, none⟩] hc149 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨1954, none, 1, none⟩] 5 1971 hc150 hc151 (by decide) hok150 hok151

def hc147 : HCert := HCert.splitP 5 1953 hc148 hc149
theorem hok147 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨976, none, 1, none⟩] hc147 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨976, none, 1, none⟩] 5 1953 hc148 hc149 (by decide) hok148 hok149

def hc145 : HCert := HCert.splitP 5 975 hc146 hc147
theorem hok145 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨974, none, 1, none⟩] hc145 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨974, none, 1, none⟩] 5 975 hc146 hc147 (by decide) hok146 hok147

def hc143 : HCert := HCert.splitP 5 973 hc144 hc145
theorem hok143 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨486, none, 1, none⟩] hc143 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨486, none, 1, none⟩] 5 973 hc144 hc145 (by decide) hok144 hok145

def hc141 : HCert := HCert.splitP 5 485 hc142 hc143
theorem hok141 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨482, none, 1, none⟩] hc141 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨482, none, 1, none⟩] 5 485 hc142 hc143 (by decide) hok142 hok143

def hc139 : HCert := HCert.splitP 5 481 hc140 hc141
theorem hok139 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨240, none, 1, none⟩] hc139 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 8, none⟩, ⟨240, none, 1, none⟩] 5 481 hc140 hc141 (by decide) hok140 hok141

def hc137 : HCert := HCert.splitE 4 7 hc138 hc139
theorem hok137 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 7, none⟩, ⟨240, none, 1, none⟩] hc137 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 7, none⟩, ⟨240, none, 1, none⟩] 4 7 hc138 hc139 (by decide) hok138 hok139

def hc135 : HCert := HCert.splitE 4 6 hc136 hc137
theorem hok135 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] hc135 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, (some 6)⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] 4 6 hc136 hc137 (by decide) hok136 hok137

def hc184 : HCert := HCert.splitP 5 15801 hc185 hc186
theorem hok184 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨7900, none, 1, none⟩] hc184 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨7900, none, 1, none⟩] 5 15801 hc185 hc186 (by decide) hok185 hok186

def hc182 : HCert := HCert.splitP 5 7899 hc183 hc184
theorem hok182 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨7894, none, 1, none⟩] hc182 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨7894, none, 1, none⟩] 5 7899 hc183 hc184 (by decide) hok183 hok184

def hc180 : HCert := HCert.splitP 5 7893 hc181 hc182
theorem hok180 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨3946, none, 1, none⟩] hc180 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨3946, none, 1, none⟩] 5 7893 hc181 hc182 (by decide) hok181 hok182

def hc178 : HCert := HCert.splitP 5 3945 hc179 hc180
theorem hok178 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨1972, none, 1, none⟩] hc178 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨1972, none, 1, none⟩] 5 3945 hc179 hc180 (by decide) hok179 hok180

def hc176 : HCert := HCert.splitP 5 1971 hc177 hc178
theorem hok176 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨1954, none, 1, none⟩] hc176 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨1954, none, 1, none⟩] 5 1971 hc177 hc178 (by decide) hok177 hok178

def hc174 : HCert := HCert.splitP 5 1953 hc175 hc176
theorem hok174 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨976, none, 1, none⟩] hc174 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨976, none, 1, none⟩] 5 1953 hc175 hc176 (by decide) hok175 hok176

def hc172 : HCert := HCert.splitP 5 975 hc173 hc174
theorem hok172 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨974, none, 1, none⟩] hc172 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨974, none, 1, none⟩] 5 975 hc173 hc174 (by decide) hok173 hok174

def hc170 : HCert := HCert.splitP 5 973 hc171 hc172
theorem hok170 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨486, none, 1, none⟩] hc170 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨486, none, 1, none⟩] 5 973 hc171 hc172 (by decide) hok171 hok172

def hc168 : HCert := HCert.splitP 5 485 hc169 hc170
theorem hok168 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨482, none, 1, none⟩] hc168 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨482, none, 1, none⟩] 5 485 hc169 hc170 (by decide) hok169 hok170

def hc166 : HCert := HCert.splitP 5 481 hc167 hc168
theorem hok166 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨240, none, 1, none⟩] hc166 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 8, none⟩, ⟨240, none, 1, none⟩] 5 481 hc167 hc168 (by decide) hok167 hok168

def hc164 : HCert := HCert.splitE 4 7 hc165 hc166
theorem hok164 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 7, none⟩, ⟨240, none, 1, none⟩] hc164 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 7, none⟩, ⟨240, none, 1, none⟩] 4 7 hc165 hc166 (by decide) hok165 hok166

def hc162 : HCert := HCert.splitE 4 6 hc163 hc164
theorem hok162 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] hc162 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 8, none⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] 4 6 hc163 hc164 (by decide) hok163 hok164

def hc160 : HCert := HCert.splitE 3 7 hc161 hc162
theorem hok160 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 7, none⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] hc160 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 7, none⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] 3 7 hc161 hc162 (by decide) hok161 hok162

def hc134 : HCert := HCert.splitE 3 6 hc135 hc160
theorem hok134 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] hc134 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] 3 6 hc135 hc160 (by decide) hok135 hok160

def hc132 : HCert := HCert.splitE 2 7 hc133 hc134
theorem hok132 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] hc132 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] 2 7 hc133 hc134 (by decide) hok133 hok134

def hc130 : HCert := HCert.splitE 2 6 hc131 hc132
theorem hok130 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] hc130 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] 2 6 hc131 hc132 (by decide) hok131 hok132

def hc128 : HCert := HCert.splitE 0 7 hc129 hc130
theorem hok128 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] hc128 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] 0 7 hc129 hc130 (by decide) hok129 hok130

def hc126 : HCert := HCert.splitE 0 6 hc127 hc128
theorem hok126 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] hc126 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] 0 6 hc127 hc128 (by decide) hok127 hok128

def hc124 : HCert := HCert.splitE 3 5 hc125 hc126
theorem hok124 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 5, none⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] hc124 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 5, none⟩, ⟨238, (some 238), 6, none⟩, ⟨240, none, 1, none⟩] 3 5 hc125 hc126 (by decide) hok125 hok126

def hc122 : HCert := HCert.splitE 4 5 hc123 hc124
theorem hok122 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 5, none⟩, ⟨238, (some 238), 5, none⟩, ⟨240, none, 1, none⟩] hc122 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 5, none⟩, ⟨238, (some 238), 5, none⟩, ⟨240, none, 1, none⟩] 4 5 hc123 hc124 (by decide) hok123 hok124

def hc86 : HCert := HCert.splitE 4 4 hc87 hc122
theorem hok86 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 5, none⟩, ⟨238, (some 238), 4, none⟩, ⟨240, none, 1, none⟩] hc86 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 5, none⟩, ⟨238, (some 238), 4, none⟩, ⟨240, none, 1, none⟩] 4 4 hc87 hc122 (by decide) hok87 hok122

def hc84 : HCert := HCert.splitE 3 4 hc85 hc86
theorem hok84 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 4, none⟩, ⟨238, (some 238), 4, none⟩, ⟨240, none, 1, none⟩] hc84 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 4, none⟩, ⟨238, (some 238), 4, none⟩, ⟨240, none, 1, none⟩] 3 4 hc85 hc86 (by decide) hok85 hok86

def hc82 : HCert := HCert.splitE 2 5 hc83 hc84
theorem hok82 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨172, (some 172), 4, none⟩, ⟨238, (some 238), 4, none⟩, ⟨240, none, 1, none⟩] hc82 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨172, (some 172), 4, none⟩, ⟨238, (some 238), 4, none⟩, ⟨240, none, 1, none⟩] 2 5 hc83 hc84 (by decide) hok83 hok84

def hc80 : HCert := HCert.splitE 2 4 hc81 hc82
theorem hok80 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨238, (some 238), 4, none⟩, ⟨240, none, 1, none⟩] hc80 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨238, (some 238), 4, none⟩, ⟨240, none, 1, none⟩] 2 4 hc81 hc82 (by decide) hok81 hok82

def hc78 : HCert := HCert.splitE 0 5 hc79 hc80
theorem hok78 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨238, (some 238), 4, none⟩, ⟨240, none, 1, none⟩] hc78 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨238, (some 238), 4, none⟩, ⟨240, none, 1, none⟩] 0 5 hc79 hc80 (by decide) hok79 hok80

def hc76 : HCert := HCert.splitE 0 4 hc77 hc78
theorem hok76 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨238, (some 238), 4, none⟩, ⟨240, none, 1, none⟩] hc76 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨238, (some 238), 4, none⟩, ⟨240, none, 1, none⟩] 0 4 hc77 hc78 (by decide) hok77 hok78

def hc74 : HCert := HCert.splitE 4 3 hc75 hc76
theorem hok74 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨238, (some 238), 3, none⟩, ⟨240, none, 1, none⟩] hc74 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨238, (some 238), 3, none⟩, ⟨240, none, 1, none⟩] 4 3 hc75 hc76 (by decide) hok75 hok76

def hc72 : HCert := HCert.splitE 4 2 hc73 hc74
theorem hok72 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] hc72 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] 4 2 hc73 hc74 (by decide) hok73 hok74

def hc70 : HCert := HCert.splitE 3 3 hc71 hc72
theorem hok70 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 3, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] hc70 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 3, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] 3 3 hc71 hc72 (by decide) hok71 hok72

def hc68 : HCert := HCert.splitE 3 2 hc69 hc70
theorem hok68 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 2, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] hc68 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 2, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] 3 2 hc69 hc70 (by decide) hok69 hok70

def hc66 : HCert := HCert.splitE 2 3 hc67 hc68
theorem hok66 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨172, (some 172), 2, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] hc66 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨172, (some 172), 2, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] 2 3 hc67 hc68 (by decide) hok67 hok68

def hc64 : HCert := HCert.splitE 2 2 hc65 hc66
theorem hok64 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] hc64 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] 2 2 hc65 hc66 (by decide) hok65 hok66

def hc62 : HCert := HCert.splitE 0 3 hc63 hc64
theorem hok62 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] hc62 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] 0 3 hc63 hc64 (by decide) hok63 hok64

def hc60 : HCert := HCert.splitE 0 2 hc61 hc62
theorem hok60 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] hc60 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] 0 2 hc61 hc62 (by decide) hok61 hok62

def hc58 : HCert := HCert.splitE 3 1 hc59 hc60
theorem hok58 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] hc58 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] 3 1 hc59 hc60 (by decide) hok59 hok60

def hc57 : HCert := HCert.splitE 1 1 hc58 hc187
theorem hok57 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] hc57 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨238, (some 238), 2, none⟩, ⟨240, none, 1, none⟩] 1 1 hc58 hc187 (by decide) hok58 hok187

def hc55 : HCert := HCert.splitE 4 1 hc56 hc57
theorem hok55 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨240, none, 1, none⟩] hc55 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨240, none, 1, none⟩] 4 1 hc56 hc57 (by decide) hok56 hok57

def hc53 : HCert := HCert.splitE 2 1 hc54 hc55
theorem hok53 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨240, none, 1, none⟩] hc53 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨240, none, 1, none⟩] 2 1 hc54 hc55 (by decide) hok54 hok55

def hc51 : HCert := HCert.splitE 0 1 hc52 hc53
theorem hok51 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨240, none, 1, none⟩] hc51 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨240, none, 1, none⟩] 0 1 hc52 hc53 (by decide) hok52 hok53

def hc49 : HCert := HCert.splitP 5 239 hc50 hc51
theorem hok49 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨239, none, 1, none⟩] hc49 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨239, none, 1, none⟩] 5 239 hc50 hc51 (by decide) hok50 hok51

def hc48 : HCert := HCert.tight 4 hc49
theorem hok48 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨174, none, 1, none⟩] hc48 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨174, none, 1, none⟩] 4 hc49 (by decide) hok49

def hc243 : HCert := HCert.splitE 3 6 hc244 hc245
theorem hok243 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, none⟩, ⟨240, (some 240), 6, none⟩, ⟨250, none, 1, none⟩] hc243 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨172, (some 172), 6, none⟩, ⟨240, (some 240), 6, none⟩, ⟨250, none, 1, none⟩] 3 6 hc244 hc245 (by decide) hok244 hok245

def hc241 : HCert := HCert.splitE 2 7 hc242 hc243
theorem hok241 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨172, (some 172), 6, none⟩, ⟨240, (some 240), 6, none⟩, ⟨250, none, 1, none⟩] hc241 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨172, (some 172), 6, none⟩, ⟨240, (some 240), 6, none⟩, ⟨250, none, 1, none⟩] 2 7 hc242 hc243 (by decide) hok242 hok243

def hc239 : HCert := HCert.splitE 2 6 hc240 hc241
theorem hok239 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨240, (some 240), 6, none⟩, ⟨250, none, 1, none⟩] hc239 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨240, (some 240), 6, none⟩, ⟨250, none, 1, none⟩] 2 6 hc240 hc241 (by decide) hok240 hok241

def hc237 : HCert := HCert.splitE 0 7 hc238 hc239
theorem hok237 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨240, (some 240), 6, none⟩, ⟨250, none, 1, none⟩] hc237 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨240, (some 240), 6, none⟩, ⟨250, none, 1, none⟩] 0 7 hc238 hc239 (by decide) hok238 hok239

def hc235 : HCert := HCert.splitE 0 6 hc236 hc237
theorem hok235 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨240, (some 240), 6, none⟩, ⟨250, none, 1, none⟩] hc235 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨240, (some 240), 6, none⟩, ⟨250, none, 1, none⟩] 0 6 hc236 hc237 (by decide) hok236 hok237

def hc233 : HCert := HCert.splitE 4 5 hc234 hc235
theorem hok233 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨240, (some 240), 5, none⟩, ⟨250, none, 1, none⟩] hc233 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 6, none⟩, ⟨240, (some 240), 5, none⟩, ⟨250, none, 1, none⟩] 4 5 hc234 hc235 (by decide) hok234 hok235

def hc231 : HCert := HCert.splitE 3 5 hc232 hc233
theorem hok231 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 5, none⟩, ⟨240, (some 240), 5, none⟩, ⟨250, none, 1, none⟩] hc231 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 5, none⟩, ⟨240, (some 240), 5, none⟩, ⟨250, none, 1, none⟩] 3 5 hc232 hc233 (by decide) hok232 hok233

def hc229 : HCert := HCert.splitE 4 4 hc230 hc231
theorem hok229 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 5, none⟩, ⟨240, (some 240), 4, none⟩, ⟨250, none, 1, none⟩] hc229 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 5, none⟩, ⟨240, (some 240), 4, none⟩, ⟨250, none, 1, none⟩] 4 4 hc230 hc231 (by decide) hok230 hok231

def hc227 : HCert := HCert.splitE 3 4 hc228 hc229
theorem hok227 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 4, none⟩, ⟨240, (some 240), 4, none⟩, ⟨250, none, 1, none⟩] hc227 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨172, (some 172), 4, none⟩, ⟨240, (some 240), 4, none⟩, ⟨250, none, 1, none⟩] 3 4 hc228 hc229 (by decide) hok228 hok229

def hc225 : HCert := HCert.splitE 2 5 hc226 hc227
theorem hok225 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨172, (some 172), 4, none⟩, ⟨240, (some 240), 4, none⟩, ⟨250, none, 1, none⟩] hc225 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨172, (some 172), 4, none⟩, ⟨240, (some 240), 4, none⟩, ⟨250, none, 1, none⟩] 2 5 hc226 hc227 (by decide) hok226 hok227

def hc223 : HCert := HCert.splitE 2 4 hc224 hc225
theorem hok223 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨240, (some 240), 4, none⟩, ⟨250, none, 1, none⟩] hc223 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨240, (some 240), 4, none⟩, ⟨250, none, 1, none⟩] 2 4 hc224 hc225 (by decide) hok224 hok225

def hc221 : HCert := HCert.splitE 0 5 hc222 hc223
theorem hok221 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨240, (some 240), 4, none⟩, ⟨250, none, 1, none⟩] hc221 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨240, (some 240), 4, none⟩, ⟨250, none, 1, none⟩] 0 5 hc222 hc223 (by decide) hok222 hok223

def hc219 : HCert := HCert.splitE 0 4 hc220 hc221
theorem hok219 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨240, (some 240), 4, none⟩, ⟨250, none, 1, none⟩] hc219 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨240, (some 240), 4, none⟩, ⟨250, none, 1, none⟩] 0 4 hc220 hc221 (by decide) hok220 hok221

def hc217 : HCert := HCert.splitE 4 3 hc218 hc219
theorem hok217 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨240, (some 240), 3, none⟩, ⟨250, none, 1, none⟩] hc217 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨240, (some 240), 3, none⟩, ⟨250, none, 1, none⟩] 4 3 hc218 hc219 (by decide) hok218 hok219

def hc215 : HCert := HCert.splitE 4 2 hc216 hc217
theorem hok215 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨240, (some 240), 2, none⟩, ⟨250, none, 1, none⟩] hc215 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 4, none⟩, ⟨240, (some 240), 2, none⟩, ⟨250, none, 1, none⟩] 4 2 hc216 hc217 (by decide) hok216 hok217

def hc213 : HCert := HCert.splitE 3 3 hc214 hc215
theorem hok213 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 3, none⟩, ⟨240, (some 240), 2, none⟩, ⟨250, none, 1, none⟩] hc213 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 3, none⟩, ⟨240, (some 240), 2, none⟩, ⟨250, none, 1, none⟩] 3 3 hc214 hc215 (by decide) hok214 hok215

def hc211 : HCert := HCert.splitE 3 2 hc212 hc213
theorem hok211 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 2, none⟩, ⟨240, (some 240), 2, none⟩, ⟨250, none, 1, none⟩] hc211 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨172, (some 172), 2, none⟩, ⟨240, (some 240), 2, none⟩, ⟨250, none, 1, none⟩] 3 2 hc212 hc213 (by decide) hok212 hok213

def hc209 : HCert := HCert.splitE 2 3 hc210 hc211
theorem hok209 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨172, (some 172), 2, none⟩, ⟨240, (some 240), 2, none⟩, ⟨250, none, 1, none⟩] hc209 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨172, (some 172), 2, none⟩, ⟨240, (some 240), 2, none⟩, ⟨250, none, 1, none⟩] 2 3 hc210 hc211 (by decide) hok210 hok211

def hc207 : HCert := HCert.splitE 2 2 hc208 hc209
theorem hok207 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨240, (some 240), 2, none⟩, ⟨250, none, 1, none⟩] hc207 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨240, (some 240), 2, none⟩, ⟨250, none, 1, none⟩] 2 2 hc208 hc209 (by decide) hok208 hok209

def hc205 : HCert := HCert.splitE 0 3 hc206 hc207
theorem hok205 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨240, (some 240), 2, none⟩, ⟨250, none, 1, none⟩] hc205 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨240, (some 240), 2, none⟩, ⟨250, none, 1, none⟩] 0 3 hc206 hc207 (by decide) hok206 hok207

def hc203 : HCert := HCert.splitE 0 2 hc204 hc205
theorem hok203 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨240, (some 240), 2, none⟩, ⟨250, none, 1, none⟩] hc203 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨240, (some 240), 2, none⟩, ⟨250, none, 1, none⟩] 0 2 hc204 hc205 (by decide) hok204 hok205

def hc201 : HCert := HCert.splitE 4 1 hc202 hc203
theorem hok201 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨240, (some 240), 1, none⟩, ⟨250, none, 1, none⟩] hc201 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 2, none⟩, ⟨240, (some 240), 1, none⟩, ⟨250, none, 1, none⟩] 4 1 hc202 hc203 (by decide) hok202 hok203

def hc199 : HCert := HCert.splitE 3 1 hc200 hc201
theorem hok199 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨250, none, 1, none⟩] hc199 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨250, none, 1, none⟩] 3 1 hc200 hc201 (by decide) hok200 hok201

def hc198 : HCert := HCert.splitE 1 1 hc199 hc246
theorem hok198 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨250, none, 1, none⟩] hc198 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨172, (some 172), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨250, none, 1, none⟩] 1 1 hc199 hc246 (by decide) hok199 hok246

def hc196 : HCert := HCert.splitE 2 1 hc197 hc198
theorem hok196 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨250, none, 1, none⟩] hc196 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨250, none, 1, none⟩] 2 1 hc197 hc198 (by decide) hok197 hok198

def hc194 : HCert := HCert.splitE 0 1 hc195 hc196
theorem hok194 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨250, none, 1, none⟩] hc194 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨250, none, 1, none⟩] 0 1 hc195 hc196 (by decide) hok195 hok196

def hc192 : HCert := HCert.splitP 5 249 hc193 hc194
theorem hok192 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨241, none, 1, none⟩] hc192 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨241, none, 1, none⟩] 5 249 hc193 hc194 (by decide) hok193 hok194

def hc191 : HCert := HCert.tight 4 hc192
theorem hok191 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨174, none, 1, none⟩] hc191 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨174, none, 1, none⟩] 4 hc192 (by decide) hok192

def hc261 : HCert := HCert.splitP 4 268 hc262 hc263
theorem hok261 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨268, none, 1, none⟩, ⟨174, none, 1, none⟩] hc261 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨268, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 268 hc262 hc263 (by decide) hok262 hok263

def hc259 : HCert := HCert.splitP 4 267 hc260 hc261
theorem hok259 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨263, none, 1, none⟩, ⟨174, none, 1, none⟩] hc259 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨263, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 267 hc260 hc261 (by decide) hok260 hok261

def hc257 : HCert := HCert.splitP 4 262 hc258 hc259
theorem hok257 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨262, none, 1, none⟩, ⟨174, none, 1, none⟩] hc257 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨262, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 262 hc258 hc259 (by decide) hok258 hok259

def hc255 : HCert := HCert.splitP 4 261 hc256 hc257
theorem hok255 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨257, none, 1, none⟩, ⟨174, none, 1, none⟩] hc255 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨257, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 261 hc256 hc257 (by decide) hok256 hok257

def hc253 : HCert := HCert.splitP 4 256 hc254 hc255
theorem hok253 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨256, none, 1, none⟩, ⟨174, none, 1, none⟩] hc253 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨256, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 256 hc254 hc255 (by decide) hok254 hok255

def hc251 : HCert := HCert.splitP 4 255 hc252 hc253
theorem hok251 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨251, none, 1, none⟩, ⟨174, none, 1, none⟩] hc251 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨251, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 255 hc252 hc253 (by decide) hok252 hok253

def hc249 : HCert := HCert.splitP 4 250 hc250 hc251
theorem hok249 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨250, none, 1, none⟩, ⟨174, none, 1, none⟩] hc249 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨250, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 250 hc250 hc251 (by decide) hok250 hok251

def hc247 : HCert := HCert.splitP 4 249 hc248 hc249
theorem hok247 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨241, none, 1, none⟩, ⟨174, none, 1, none⟩] hc247 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨241, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 249 hc248 hc249 (by decide) hok248 hok249

def hc190 : HCert := HCert.splitP 4 240 hc191 hc247
theorem hok190 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨240, none, 1, none⟩, ⟨174, none, 1, none⟩] hc190 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨240, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 240 hc191 hc247 (by decide) hok191 hok247

def hc188 : HCert := HCert.splitP 4 239 hc189 hc190
theorem hok188 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨239, none, 1, none⟩, ⟨174, none, 1, none⟩] hc188 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨239, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 239 hc189 hc190 (by decide) hok189 hok190

def hc47 : HCert := HCert.splitP 4 238 hc48 hc188
theorem hok47 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨238, none, 1, none⟩, ⟨174, none, 1, none⟩] hc47 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨238, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 238 hc48 hc188 (by decide) hok48 hok188

def hc45 : HCert := HCert.splitP 4 237 hc46 hc47
theorem hok45 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨233, none, 1, none⟩, ⟨174, none, 1, none⟩] hc45 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨233, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 237 hc46 hc47 (by decide) hok46 hok47

def hc42 : HCert := HCert.splitP 4 232 hc43 hc45
theorem hok42 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨232, none, 1, none⟩, ⟨174, none, 1, none⟩] hc42 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨232, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 232 hc43 hc45 (by decide) hok43 hok45

def hc40 : HCert := HCert.splitP 4 231 hc41 hc42
theorem hok40 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨229, none, 1, none⟩, ⟨174, none, 1, none⟩] hc40 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨229, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 231 hc41 hc42 (by decide) hok41 hok42

def hc38 : HCert := HCert.splitP 4 228 hc39 hc40
theorem hok38 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨228, none, 1, none⟩, ⟨174, none, 1, none⟩] hc38 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨228, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 228 hc39 hc40 (by decide) hok39 hok40

def hc36 : HCert := HCert.splitP 4 227 hc37 hc38
theorem hok36 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨227, none, 1, none⟩, ⟨174, none, 1, none⟩] hc36 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨227, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 227 hc37 hc38 (by decide) hok37 hok38

def hc34 : HCert := HCert.splitP 4 226 hc35 hc36
theorem hok34 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨226, none, 1, none⟩, ⟨174, none, 1, none⟩] hc34 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨226, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 226 hc35 hc36 (by decide) hok35 hok36

def hc32 : HCert := HCert.splitP 4 225 hc33 hc34
theorem hok32 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨223, none, 1, none⟩, ⟨174, none, 1, none⟩] hc32 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨223, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 225 hc33 hc34 (by decide) hok33 hok34

def hc30 : HCert := HCert.splitP 4 222 hc31 hc32
theorem hok30 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨222, none, 1, none⟩, ⟨174, none, 1, none⟩] hc30 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨222, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 222 hc31 hc32 (by decide) hok31 hok32

def hc28 : HCert := HCert.splitP 4 221 hc29 hc30
theorem hok28 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨211, none, 1, none⟩, ⟨174, none, 1, none⟩] hc28 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨211, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 221 hc29 hc30 (by decide) hok29 hok30

def hc26 : HCert := HCert.splitP 4 210 hc27 hc28
theorem hok26 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨210, none, 1, none⟩, ⟨174, none, 1, none⟩] hc26 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨210, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 210 hc27 hc28 (by decide) hok27 hok28

def hc24 : HCert := HCert.splitP 4 209 hc25 hc26
theorem hok24 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨199, none, 1, none⟩, ⟨174, none, 1, none⟩] hc24 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨199, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 209 hc25 hc26 (by decide) hok25 hok26

def hc22 : HCert := HCert.splitP 4 198 hc23 hc24
theorem hok22 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨198, none, 1, none⟩, ⟨174, none, 1, none⟩] hc22 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨198, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 198 hc23 hc24 (by decide) hok23 hok24

def hc20 : HCert := HCert.splitP 4 197 hc21 hc22
theorem hok20 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨197, none, 1, none⟩, ⟨174, none, 1, none⟩] hc20 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨197, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 197 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 4 196 hc19 hc20
theorem hok18 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨196, none, 1, none⟩, ⟨174, none, 1, none⟩] hc18 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨196, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 196 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 4 195 hc17 hc18
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨193, none, 1, none⟩, ⟨174, none, 1, none⟩] hc16 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨193, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 195 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 4 192 hc15 hc16
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨192, none, 1, none⟩, ⟨174, none, 1, none⟩] hc14 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨192, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 192 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 4 191 hc13 hc14
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨191, none, 1, none⟩, ⟨174, none, 1, none⟩] hc12 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨191, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 191 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 4 190 hc11 hc12
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨190, none, 1, none⟩, ⟨174, none, 1, none⟩] hc10 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨190, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 190 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 4 189 hc9 hc10
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨181, none, 1, none⟩, ⟨174, none, 1, none⟩] hc8 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨181, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 189 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 4 180 hc7 hc8
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨180, none, 1, none⟩, ⟨174, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨180, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 180 hc7 hc8 (by decide) hok7 hok8

def hc4 : HCert := HCert.splitP 4 179 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨179, none, 1, none⟩, ⟨174, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨179, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 179 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 4 178 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩, ⟨174, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨178, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 178 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 4 177 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, none, 1, none⟩, ⟨174, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, none, 1, none⟩, ⟨174, none, 1, none⟩] 4 177 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨173, none, 1, none⟩, ⟨174, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R15Box

#print axioms LibAOmega6Q5R15Box.cert_ok

#print axioms LibAOmega6Q5R15Box.hok1
#print axioms LibAOmega6Q5R15Box.hok3
#print axioms LibAOmega6Q5R15Box.hok5
#print axioms LibAOmega6Q5R15Box.hok7
#print axioms LibAOmega6Q5R15Box.hok9
#print axioms LibAOmega6Q5R15Box.hok11
#print axioms LibAOmega6Q5R15Box.hok13
#print axioms LibAOmega6Q5R15Box.hok15
#print axioms LibAOmega6Q5R15Box.hok17
#print axioms LibAOmega6Q5R15Box.hok19
#print axioms LibAOmega6Q5R15Box.hok21
#print axioms LibAOmega6Q5R15Box.hok23
#print axioms LibAOmega6Q5R15Box.hok25
#print axioms LibAOmega6Q5R15Box.hok27
#print axioms LibAOmega6Q5R15Box.hok29
#print axioms LibAOmega6Q5R15Box.hok31
#print axioms LibAOmega6Q5R15Box.hok33
#print axioms LibAOmega6Q5R15Box.hok35
#print axioms LibAOmega6Q5R15Box.hok37
#print axioms LibAOmega6Q5R15Box.hok39
#print axioms LibAOmega6Q5R15Box.hok41
#print axioms LibAOmega6Q5R15Box.hok46
#print axioms LibAOmega6Q5R15Box.hok50
#print axioms LibAOmega6Q5R15Box.hok52
#print axioms LibAOmega6Q5R15Box.hok54
#print axioms LibAOmega6Q5R15Box.hok56
#print axioms LibAOmega6Q5R15Box.hok59
#print axioms LibAOmega6Q5R15Box.hok61
#print axioms LibAOmega6Q5R15Box.hok63
#print axioms LibAOmega6Q5R15Box.hok65
#print axioms LibAOmega6Q5R15Box.hok67
#print axioms LibAOmega6Q5R15Box.hok69
#print axioms LibAOmega6Q5R15Box.hok71
#print axioms LibAOmega6Q5R15Box.hok73
#print axioms LibAOmega6Q5R15Box.hok75
#print axioms LibAOmega6Q5R15Box.hok77
#print axioms LibAOmega6Q5R15Box.hok79
#print axioms LibAOmega6Q5R15Box.hok81
#print axioms LibAOmega6Q5R15Box.hok83
#print axioms LibAOmega6Q5R15Box.hok85
#print axioms LibAOmega6Q5R15Box.hok88
#print axioms LibAOmega6Q5R15Box.hok90
#print axioms LibAOmega6Q5R15Box.hok92
#print axioms LibAOmega6Q5R15Box.hok94
#print axioms LibAOmega6Q5R15Box.hok96
#print axioms LibAOmega6Q5R15Box.hok98
#print axioms LibAOmega6Q5R15Box.hok100
#print axioms LibAOmega6Q5R15Box.hok102
#print axioms LibAOmega6Q5R15Box.hok104
#print axioms LibAOmega6Q5R15Box.hok106
#print axioms LibAOmega6Q5R15Box.hok108
#print axioms LibAOmega6Q5R15Box.hok110
#print axioms LibAOmega6Q5R15Box.hok112
#print axioms LibAOmega6Q5R15Box.hok114
#print axioms LibAOmega6Q5R15Box.hok116
#print axioms LibAOmega6Q5R15Box.hok118
#print axioms LibAOmega6Q5R15Box.hok120
#print axioms LibAOmega6Q5R15Box.hok121
#print axioms LibAOmega6Q5R15Box.hok123
#print axioms LibAOmega6Q5R15Box.hok125
#print axioms LibAOmega6Q5R15Box.hok127
#print axioms LibAOmega6Q5R15Box.hok129
#print axioms LibAOmega6Q5R15Box.hok131
#print axioms LibAOmega6Q5R15Box.hok133
#print axioms LibAOmega6Q5R15Box.hok136
#print axioms LibAOmega6Q5R15Box.hok138
#print axioms LibAOmega6Q5R15Box.hok140
#print axioms LibAOmega6Q5R15Box.hok142
#print axioms LibAOmega6Q5R15Box.hok144
#print axioms LibAOmega6Q5R15Box.hok146
#print axioms LibAOmega6Q5R15Box.hok148
#print axioms LibAOmega6Q5R15Box.hok150
#print axioms LibAOmega6Q5R15Box.hok152
#print axioms LibAOmega6Q5R15Box.hok154
#print axioms LibAOmega6Q5R15Box.hok156
#print axioms LibAOmega6Q5R15Box.hok158
#print axioms LibAOmega6Q5R15Box.hok159
#print axioms LibAOmega6Q5R15Box.hok161
#print axioms LibAOmega6Q5R15Box.hok163
#print axioms LibAOmega6Q5R15Box.hok165
#print axioms LibAOmega6Q5R15Box.hok167
#print axioms LibAOmega6Q5R15Box.hok169
#print axioms LibAOmega6Q5R15Box.hok171
#print axioms LibAOmega6Q5R15Box.hok173
#print axioms LibAOmega6Q5R15Box.hok175
#print axioms LibAOmega6Q5R15Box.hok177
#print axioms LibAOmega6Q5R15Box.hok179
#print axioms LibAOmega6Q5R15Box.hok181
#print axioms LibAOmega6Q5R15Box.hok183
#print axioms LibAOmega6Q5R15Box.hok185
#print axioms LibAOmega6Q5R15Box.hok186
#print axioms LibAOmega6Q5R15Box.hok187
#print axioms LibAOmega6Q5R15Box.hok189
#print axioms LibAOmega6Q5R15Box.hok193
#print axioms LibAOmega6Q5R15Box.hok195
#print axioms LibAOmega6Q5R15Box.hok197
#print axioms LibAOmega6Q5R15Box.hok200
#print axioms LibAOmega6Q5R15Box.hok202
#print axioms LibAOmega6Q5R15Box.hok204
#print axioms LibAOmega6Q5R15Box.hok206
#print axioms LibAOmega6Q5R15Box.hok208
#print axioms LibAOmega6Q5R15Box.hok210
#print axioms LibAOmega6Q5R15Box.hok212
#print axioms LibAOmega6Q5R15Box.hok214
#print axioms LibAOmega6Q5R15Box.hok216
#print axioms LibAOmega6Q5R15Box.hok218
#print axioms LibAOmega6Q5R15Box.hok220
#print axioms LibAOmega6Q5R15Box.hok222
#print axioms LibAOmega6Q5R15Box.hok224
#print axioms LibAOmega6Q5R15Box.hok226
#print axioms LibAOmega6Q5R15Box.hok228
#print axioms LibAOmega6Q5R15Box.hok230
#print axioms LibAOmega6Q5R15Box.hok232
#print axioms LibAOmega6Q5R15Box.hok234
#print axioms LibAOmega6Q5R15Box.hok236
#print axioms LibAOmega6Q5R15Box.hok238
#print axioms LibAOmega6Q5R15Box.hok240
#print axioms LibAOmega6Q5R15Box.hok242
#print axioms LibAOmega6Q5R15Box.hok244
#print axioms LibAOmega6Q5R15Box.hok245
#print axioms LibAOmega6Q5R15Box.hok246
#print axioms LibAOmega6Q5R15Box.hok248
#print axioms LibAOmega6Q5R15Box.hok250
#print axioms LibAOmega6Q5R15Box.hok252
#print axioms LibAOmega6Q5R15Box.hok254
#print axioms LibAOmega6Q5R15Box.hok256
#print axioms LibAOmega6Q5R15Box.hok258
#print axioms LibAOmega6Q5R15Box.hok260
#print axioms LibAOmega6Q5R15Box.hok262
#print axioms LibAOmega6Q5R15Box.hok263
#print axioms LibAOmega6Q5R15Box.hok44
#print axioms LibAOmega6Q5R15Box.hok43
#print axioms LibAOmega6Q5R15Box.hok119
#print axioms LibAOmega6Q5R15Box.hok117
#print axioms LibAOmega6Q5R15Box.hok115
#print axioms LibAOmega6Q5R15Box.hok113
#print axioms LibAOmega6Q5R15Box.hok111
#print axioms LibAOmega6Q5R15Box.hok109
#print axioms LibAOmega6Q5R15Box.hok107
#print axioms LibAOmega6Q5R15Box.hok105
#print axioms LibAOmega6Q5R15Box.hok103
#print axioms LibAOmega6Q5R15Box.hok101
#print axioms LibAOmega6Q5R15Box.hok99
#print axioms LibAOmega6Q5R15Box.hok97
#print axioms LibAOmega6Q5R15Box.hok95
#print axioms LibAOmega6Q5R15Box.hok93
#print axioms LibAOmega6Q5R15Box.hok91
#print axioms LibAOmega6Q5R15Box.hok89
#print axioms LibAOmega6Q5R15Box.hok87
#print axioms LibAOmega6Q5R15Box.hok157
#print axioms LibAOmega6Q5R15Box.hok155
#print axioms LibAOmega6Q5R15Box.hok153
#print axioms LibAOmega6Q5R15Box.hok151
#print axioms LibAOmega6Q5R15Box.hok149
#print axioms LibAOmega6Q5R15Box.hok147
#print axioms LibAOmega6Q5R15Box.hok145
#print axioms LibAOmega6Q5R15Box.hok143
#print axioms LibAOmega6Q5R15Box.hok141
#print axioms LibAOmega6Q5R15Box.hok139
#print axioms LibAOmega6Q5R15Box.hok137
#print axioms LibAOmega6Q5R15Box.hok135
#print axioms LibAOmega6Q5R15Box.hok184
#print axioms LibAOmega6Q5R15Box.hok182
#print axioms LibAOmega6Q5R15Box.hok180
#print axioms LibAOmega6Q5R15Box.hok178
#print axioms LibAOmega6Q5R15Box.hok176
#print axioms LibAOmega6Q5R15Box.hok174
#print axioms LibAOmega6Q5R15Box.hok172
#print axioms LibAOmega6Q5R15Box.hok170
#print axioms LibAOmega6Q5R15Box.hok168
#print axioms LibAOmega6Q5R15Box.hok166
#print axioms LibAOmega6Q5R15Box.hok164
#print axioms LibAOmega6Q5R15Box.hok162
#print axioms LibAOmega6Q5R15Box.hok160
#print axioms LibAOmega6Q5R15Box.hok134
#print axioms LibAOmega6Q5R15Box.hok132
#print axioms LibAOmega6Q5R15Box.hok130
#print axioms LibAOmega6Q5R15Box.hok128
#print axioms LibAOmega6Q5R15Box.hok126
#print axioms LibAOmega6Q5R15Box.hok124
#print axioms LibAOmega6Q5R15Box.hok122
#print axioms LibAOmega6Q5R15Box.hok86
#print axioms LibAOmega6Q5R15Box.hok84
#print axioms LibAOmega6Q5R15Box.hok82
#print axioms LibAOmega6Q5R15Box.hok80
#print axioms LibAOmega6Q5R15Box.hok78
#print axioms LibAOmega6Q5R15Box.hok76
#print axioms LibAOmega6Q5R15Box.hok74
#print axioms LibAOmega6Q5R15Box.hok72
#print axioms LibAOmega6Q5R15Box.hok70
#print axioms LibAOmega6Q5R15Box.hok68
#print axioms LibAOmega6Q5R15Box.hok66
#print axioms LibAOmega6Q5R15Box.hok64
#print axioms LibAOmega6Q5R15Box.hok62
#print axioms LibAOmega6Q5R15Box.hok60
#print axioms LibAOmega6Q5R15Box.hok58
#print axioms LibAOmega6Q5R15Box.hok57
#print axioms LibAOmega6Q5R15Box.hok55
#print axioms LibAOmega6Q5R15Box.hok53
#print axioms LibAOmega6Q5R15Box.hok51
#print axioms LibAOmega6Q5R15Box.hok49
#print axioms LibAOmega6Q5R15Box.hok48
#print axioms LibAOmega6Q5R15Box.hok243
#print axioms LibAOmega6Q5R15Box.hok241
#print axioms LibAOmega6Q5R15Box.hok239
#print axioms LibAOmega6Q5R15Box.hok237
#print axioms LibAOmega6Q5R15Box.hok235
#print axioms LibAOmega6Q5R15Box.hok233
#print axioms LibAOmega6Q5R15Box.hok231
#print axioms LibAOmega6Q5R15Box.hok229
#print axioms LibAOmega6Q5R15Box.hok227
#print axioms LibAOmega6Q5R15Box.hok225
#print axioms LibAOmega6Q5R15Box.hok223
#print axioms LibAOmega6Q5R15Box.hok221
#print axioms LibAOmega6Q5R15Box.hok219
#print axioms LibAOmega6Q5R15Box.hok217
#print axioms LibAOmega6Q5R15Box.hok215
#print axioms LibAOmega6Q5R15Box.hok213
#print axioms LibAOmega6Q5R15Box.hok211
#print axioms LibAOmega6Q5R15Box.hok209
#print axioms LibAOmega6Q5R15Box.hok207
#print axioms LibAOmega6Q5R15Box.hok205
#print axioms LibAOmega6Q5R15Box.hok203
#print axioms LibAOmega6Q5R15Box.hok201
#print axioms LibAOmega6Q5R15Box.hok199
#print axioms LibAOmega6Q5R15Box.hok198
#print axioms LibAOmega6Q5R15Box.hok196
#print axioms LibAOmega6Q5R15Box.hok194
#print axioms LibAOmega6Q5R15Box.hok192
#print axioms LibAOmega6Q5R15Box.hok191
#print axioms LibAOmega6Q5R15Box.hok261
#print axioms LibAOmega6Q5R15Box.hok259
#print axioms LibAOmega6Q5R15Box.hok257
#print axioms LibAOmega6Q5R15Box.hok255
#print axioms LibAOmega6Q5R15Box.hok253
#print axioms LibAOmega6Q5R15Box.hok251
#print axioms LibAOmega6Q5R15Box.hok249
#print axioms LibAOmega6Q5R15Box.hok247
#print axioms LibAOmega6Q5R15Box.hok190
#print axioms LibAOmega6Q5R15Box.hok188
#print axioms LibAOmega6Q5R15Box.hok47
#print axioms LibAOmega6Q5R15Box.hok45
#print axioms LibAOmega6Q5R15Box.hok42
#print axioms LibAOmega6Q5R15Box.hok40
#print axioms LibAOmega6Q5R15Box.hok38
#print axioms LibAOmega6Q5R15Box.hok36
#print axioms LibAOmega6Q5R15Box.hok34
#print axioms LibAOmega6Q5R15Box.hok32
#print axioms LibAOmega6Q5R15Box.hok30
#print axioms LibAOmega6Q5R15Box.hok28
#print axioms LibAOmega6Q5R15Box.hok26
#print axioms LibAOmega6Q5R15Box.hok24
#print axioms LibAOmega6Q5R15Box.hok22
#print axioms LibAOmega6Q5R15Box.hok20
#print axioms LibAOmega6Q5R15Box.hok18
#print axioms LibAOmega6Q5R15Box.hok16
#print axioms LibAOmega6Q5R15Box.hok14
#print axioms LibAOmega6Q5R15Box.hok12
#print axioms LibAOmega6Q5R15Box.hok10
#print axioms LibAOmega6Q5R15Box.hok8
#print axioms LibAOmega6Q5R15Box.hok6
#print axioms LibAOmega6Q5R15Box.hok4
#print axioms LibAOmega6Q5R15Box.hok2
#print axioms LibAOmega6Q5R15Box.hok0
