/-
  lib/AOmega6Q5R37Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R37 above the chunks (211 inner nodes, 3 holes, 205 chunks in 11 modules, 223686 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R37C00
import lib.AOmega6Q5R37C01
import lib.AOmega6Q5R37C02
import lib.AOmega6Q5R37C03
import lib.AOmega6Q5R37C04
import lib.AOmega6Q5R37C05
import lib.AOmega6Q5R37C06
import lib.AOmega6Q5R37C07
import lib.AOmega6Q5R37C08
import lib.AOmega6Q5R37C09
import lib.AOmega6Q5R37C10

set_option maxRecDepth 100000

namespace LibAOmega6Q5R37Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R37C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨192, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R37C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R37C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨192, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R37C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R37C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨192, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R37C00.ok5

def hc7 : HCert := HCert.base LibAOmega6Q5R37C00.c7
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨192, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q5R37C00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q5R37C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨197, (some 197), 1, none⟩, ⟨192, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R37C00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q5R37C00.c11
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨192, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5R37C00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5R37C00.c13
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨199, (some 209), 1, none⟩, ⟨192, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5R37C00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q5R37C00.c15
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨210, (some 210), 1, none⟩, ⟨192, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q5R37C00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q5R37C00.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨211, (some 221), 1, none⟩, ⟨192, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R37C00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q5R37C00.c19
theorem hok19 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨222, (some 222), 1, none⟩, ⟨192, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q5R37C00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q5R37C00.c21
theorem hok21 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨223, (some 225), 1, none⟩, ⟨192, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q5R37C00.ok21

def hc23 : HCert := HCert.base LibAOmega6Q5R37C00.c23
theorem hok23 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨192, none, 1, none⟩] hc23 = true := base_okH LibAOmega6Q5R37C00.ok23

def hc25 : HCert := HCert.base LibAOmega6Q5R37C00.c25
theorem hok25 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨227, (some 227), 1, none⟩, ⟨192, none, 1, none⟩] hc25 = true := base_okH LibAOmega6Q5R37C00.ok25

def hc27 : HCert := HCert.base LibAOmega6Q5R37C00.c27
theorem hok27 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨228, (some 228), 1, none⟩, ⟨192, none, 1, none⟩] hc27 = true := base_okH LibAOmega6Q5R37C00.ok27

def hc29 : HCert := HCert.base LibAOmega6Q5R37C00.c29
theorem hok29 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨229, (some 231), 1, none⟩, ⟨192, none, 1, none⟩] hc29 = true := base_okH LibAOmega6Q5R37C00.ok29

def hc31 : HCert := HCert.base LibAOmega6Q5R37C00.c31
theorem hok31 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨192, none, 1, none⟩] hc31 = true := base_okH LibAOmega6Q5R37C00.ok31

def hc33 : HCert := HCert.base LibAOmega6Q5R37C00.c33
theorem hok33 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨233, (some 237), 1, none⟩, ⟨192, none, 1, none⟩] hc33 = true := base_okH LibAOmega6Q5R37C00.ok33

def hc35 : HCert := HCert.base LibAOmega6Q5R37C00.c35
theorem hok35 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨192, none, 1, none⟩] hc35 = true := base_okH LibAOmega6Q5R37C00.ok35

def hc37 : HCert := HCert.base LibAOmega6Q5R37C00.c37
theorem hok37 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨239, (some 239), 1, none⟩, ⟨192, none, 1, none⟩] hc37 = true := base_okH LibAOmega6Q5R37C00.ok37

def hc39 : HCert := HCert.base LibAOmega6Q5R37C00.c39
theorem hok39 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨192, none, 1, none⟩] hc39 = true := base_okH LibAOmega6Q5R37C00.ok39

def hc41 : HCert := HCert.base LibAOmega6Q5R37C00.c41
theorem hok41 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨241, (some 249), 1, none⟩, ⟨192, none, 1, none⟩] hc41 = true := base_okH LibAOmega6Q5R37C00.ok41

def hc43 : HCert := HCert.base LibAOmega6Q5R37C00.c43
theorem hok43 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨192, none, 1, none⟩] hc43 = true := base_okH LibAOmega6Q5R37C00.ok43

def hc45 : HCert := HCert.base LibAOmega6Q5R37C00.c45
theorem hok45 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨251, (some 255), 1, none⟩, ⟨192, none, 1, none⟩] hc45 = true := base_okH LibAOmega6Q5R37C00.ok45

def hc47 : HCert := HCert.base LibAOmega6Q5R37C00.c47
theorem hok47 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨256, (some 256), 1, none⟩, ⟨192, none, 1, none⟩] hc47 = true := base_okH LibAOmega6Q5R37C00.ok47

def hc49 : HCert := HCert.base LibAOmega6Q5R37C00.c49
theorem hok49 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨257, (some 261), 1, none⟩, ⟨192, none, 1, none⟩] hc49 = true := base_okH LibAOmega6Q5R37C00.ok49

def hc51 : HCert := HCert.base LibAOmega6Q5R37C00.c51
theorem hok51 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨192, none, 1, none⟩] hc51 = true := base_okH LibAOmega6Q5R37C00.ok51

def hc53 : HCert := HCert.base LibAOmega6Q5R37C00.c53
theorem hok53 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨263, (some 267), 1, none⟩, ⟨192, none, 1, none⟩] hc53 = true := base_okH LibAOmega6Q5R37C00.ok53

def hc55 : HCert := HCert.base LibAOmega6Q5R37C00.c55
theorem hok55 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨192, none, 1, none⟩] hc55 = true := base_okH LibAOmega6Q5R37C00.ok55

def hc57 : HCert := HCert.base LibAOmega6Q5R37C00.c57
theorem hok57 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨269, (some 269), 1, none⟩, ⟨192, none, 1, none⟩] hc57 = true := base_okH LibAOmega6Q5R37C00.ok57

def hc59 : HCert := HCert.base LibAOmega6Q5R37C00.c59
theorem hok59 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨270, (some 270), 1, none⟩, ⟨192, none, 1, none⟩] hc59 = true := base_okH LibAOmega6Q5R37C00.ok59

def hc61 : HCert := HCert.base LibAOmega6Q5R37C00.c61
theorem hok61 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨271, (some 275), 1, none⟩, ⟨192, none, 1, none⟩] hc61 = true := base_okH LibAOmega6Q5R37C00.ok61

def hc63 : HCert := HCert.base LibAOmega6Q5R37C00.c63
theorem hok63 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨276, (some 276), 1, none⟩, ⟨192, none, 1, none⟩] hc63 = true := base_okH LibAOmega6Q5R37C00.ok63

def hc65 : HCert := HCert.base LibAOmega6Q5R37C00.c65
theorem hok65 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨277, (some 279), 1, none⟩, ⟨192, none, 1, none⟩] hc65 = true := base_okH LibAOmega6Q5R37C00.ok65

def hc67 : HCert := HCert.base LibAOmega6Q5R37C00.c67
theorem hok67 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨280, (some 280), 1, none⟩, ⟨192, none, 1, none⟩] hc67 = true := base_okH LibAOmega6Q5R37C00.ok67

def hc69 : HCert := HCert.base LibAOmega6Q5R37C00.c69
theorem hok69 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨281, (some 281), 1, none⟩, ⟨192, none, 1, none⟩] hc69 = true := base_okH LibAOmega6Q5R37C00.ok69

def hc71 : HCert := HCert.base LibAOmega6Q5R37C00.c71
theorem hok71 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨282, (some 282), 1, none⟩, ⟨192, none, 1, none⟩] hc71 = true := base_okH LibAOmega6Q5R37C00.ok71

def hc73 : HCert := HCert.base LibAOmega6Q5R37C00.c73
theorem hok73 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨283, (some 291), 1, none⟩, ⟨192, none, 1, none⟩] hc73 = true := base_okH LibAOmega6Q5R37C00.ok73

def hc75 : HCert := HCert.base LibAOmega6Q5R37C00.c75
theorem hok75 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨292, (some 292), 1, none⟩, ⟨192, none, 1, none⟩] hc75 = true := base_okH LibAOmega6Q5R37C00.ok75

def hc77 : HCert := HCert.base LibAOmega6Q5R37C00.c77
theorem hok77 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨293, (some 305), 1, none⟩, ⟨192, none, 1, none⟩] hc77 = true := base_okH LibAOmega6Q5R37C00.ok77

def hc79 : HCert := HCert.base LibAOmega6Q5R37C00.c79
theorem hok79 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨306, (some 306), 1, none⟩, ⟨192, none, 1, none⟩] hc79 = true := base_okH LibAOmega6Q5R37C00.ok79

def hc81 : HCert := HCert.base LibAOmega6Q5R37C00.c81
theorem hok81 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨307, (some 309), 1, none⟩, ⟨192, none, 1, none⟩] hc81 = true := base_okH LibAOmega6Q5R37C00.ok81

def hc83 : HCert := HCert.base LibAOmega6Q5R37C00.c83
theorem hok83 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨192, none, 1, none⟩] hc83 = true := base_okH LibAOmega6Q5R37C00.ok83

def hc85 : HCert := HCert.base LibAOmega6Q5R37C00.c85
theorem hok85 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨311, (some 311), 1, none⟩, ⟨192, none, 1, none⟩] hc85 = true := base_okH LibAOmega6Q5R37C00.ok85

def hc87 : HCert := HCert.base LibAOmega6Q5R37C00.c87
theorem hok87 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨192, none, 1, none⟩] hc87 = true := base_okH LibAOmega6Q5R37C00.ok87

def hc89 : HCert := HCert.base LibAOmega6Q5R37C00.c89
theorem hok89 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨313, (some 315), 1, none⟩, ⟨192, none, 1, none⟩] hc89 = true := base_okH LibAOmega6Q5R37C00.ok89

def hc91 : HCert := HCert.base LibAOmega6Q5R37C00.c91
theorem hok91 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨316, (some 316), 1, none⟩, ⟨192, none, 1, none⟩] hc91 = true := base_okH LibAOmega6Q5R37C00.ok91

def hc93 : HCert := HCert.base LibAOmega6Q5R37C00.c93
theorem hok93 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨317, (some 329), 1, none⟩, ⟨192, none, 1, none⟩] hc93 = true := base_okH LibAOmega6Q5R37C00.ok93

def hc95 : HCert := HCert.base LibAOmega6Q5R37C00.c95
theorem hok95 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨192, none, 1, none⟩] hc95 = true := base_okH LibAOmega6Q5R37C00.ok95

def hc97 : HCert := HCert.base LibAOmega6Q5R37C00.c97
theorem hok97 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨331, (some 335), 1, none⟩, ⟨192, none, 1, none⟩] hc97 = true := base_okH LibAOmega6Q5R37C00.ok97

def hc99 : HCert := HCert.base LibAOmega6Q5R37C00.c99
theorem hok99 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨336, (some 336), 1, none⟩, ⟨192, none, 1, none⟩] hc99 = true := base_okH LibAOmega6Q5R37C00.ok99

def hc101 : HCert := HCert.base LibAOmega6Q5R37C00.c101
theorem hok101 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨337, (some 345), 1, none⟩, ⟨192, none, 1, none⟩] hc101 = true := base_okH LibAOmega6Q5R37C00.ok101

def hc103 : HCert := HCert.base LibAOmega6Q5R37C00.c103
theorem hok103 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨346, (some 346), 1, none⟩, ⟨192, none, 1, none⟩] hc103 = true := base_okH LibAOmega6Q5R37C00.ok103

def hc105 : HCert := HCert.base LibAOmega6Q5R37C00.c105
theorem hok105 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨347, (some 347), 1, none⟩, ⟨192, none, 1, none⟩] hc105 = true := base_okH LibAOmega6Q5R37C00.ok105

def hc107 : HCert := HCert.base LibAOmega6Q5R37C00.c107
theorem hok107 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨348, (some 348), 1, none⟩, ⟨192, none, 1, none⟩] hc107 = true := base_okH LibAOmega6Q5R37C00.ok107

def hc109 : HCert := HCert.base LibAOmega6Q5R37C00.c109
theorem hok109 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨349, (some 351), 1, none⟩, ⟨192, none, 1, none⟩] hc109 = true := base_okH LibAOmega6Q5R37C00.ok109

def hc111 : HCert := HCert.base LibAOmega6Q5R37C00.c111
theorem hok111 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨352, (some 352), 1, none⟩, ⟨192, none, 1, none⟩] hc111 = true := base_okH LibAOmega6Q5R37C00.ok111

def hc113 : HCert := HCert.base LibAOmega6Q5R37C00.c113
theorem hok113 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨353, (some 357), 1, none⟩, ⟨192, none, 1, none⟩] hc113 = true := base_okH LibAOmega6Q5R37C00.ok113

def hc115 : HCert := HCert.base LibAOmega6Q5R37C00.c115
theorem hok115 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨358, (some 358), 1, none⟩, ⟨192, none, 1, none⟩] hc115 = true := base_okH LibAOmega6Q5R37C00.ok115

def hc117 : HCert := HCert.base LibAOmega6Q5R37C00.c117
theorem hok117 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨359, (some 365), 1, none⟩, ⟨192, none, 1, none⟩] hc117 = true := base_okH LibAOmega6Q5R37C00.ok117

def hc119 : HCert := HCert.base LibAOmega6Q5R37C00.c119
theorem hok119 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨366, (some 366), 1, none⟩, ⟨192, none, 1, none⟩] hc119 = true := base_okH LibAOmega6Q5R37C00.ok119

def hc121 : HCert := HCert.base LibAOmega6Q5R37C00.c121
theorem hok121 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨367, (some 371), 1, none⟩, ⟨192, none, 1, none⟩] hc121 = true := base_okH LibAOmega6Q5R37C00.ok121

def hc123 : HCert := HCert.base LibAOmega6Q5R37C00.c123
theorem hok123 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨192, none, 1, none⟩] hc123 = true := base_okH LibAOmega6Q5R37C00.ok123

def hc125 : HCert := HCert.base LibAOmega6Q5R37C00.c125
theorem hok125 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨373, (some 377), 1, none⟩, ⟨192, none, 1, none⟩] hc125 = true := base_okH LibAOmega6Q5R37C00.ok125

def hc127 : HCert := HCert.base LibAOmega6Q5R37C00.c127
theorem hok127 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨378, (some 378), 1, none⟩, ⟨192, none, 1, none⟩] hc127 = true := base_okH LibAOmega6Q5R37C00.ok127

def hc129 : HCert := HCert.base LibAOmega6Q5R37C00.c129
theorem hok129 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨379, (some 381), 1, none⟩, ⟨192, none, 1, none⟩] hc129 = true := base_okH LibAOmega6Q5R37C00.ok129

def hc131 : HCert := HCert.base LibAOmega6Q5R37C00.c131
theorem hok131 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨382, (some 382), 1, none⟩, ⟨192, none, 1, none⟩] hc131 = true := base_okH LibAOmega6Q5R37C00.ok131

def hc133 : HCert := HCert.base LibAOmega6Q5R37C00.c133
theorem hok133 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨383, (some 387), 1, none⟩, ⟨192, none, 1, none⟩] hc133 = true := base_okH LibAOmega6Q5R37C00.ok133

def hc135 : HCert := HCert.base LibAOmega6Q5R37C00.c135
theorem hok135 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨388, (some 388), 1, none⟩, ⟨192, none, 1, none⟩] hc135 = true := base_okH LibAOmega6Q5R37C00.ok135

def hc137 : HCert := HCert.base LibAOmega6Q5R37C00.c137
theorem hok137 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨389, (some 395), 1, none⟩, ⟨192, none, 1, none⟩] hc137 = true := base_okH LibAOmega6Q5R37C00.ok137

def hc139 : HCert := HCert.base LibAOmega6Q5R37C00.c139
theorem hok139 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨396, (some 396), 1, none⟩, ⟨192, none, 1, none⟩] hc139 = true := base_okH LibAOmega6Q5R37C00.ok139

def hc141 : HCert := HCert.base LibAOmega6Q5R37C00.c141
theorem hok141 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨397, (some 399), 1, none⟩, ⟨192, none, 1, none⟩] hc141 = true := base_okH LibAOmega6Q5R37C00.ok141

def hc143 : HCert := HCert.base LibAOmega6Q5R37C00.c143
theorem hok143 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨400, (some 400), 1, none⟩, ⟨192, none, 1, none⟩] hc143 = true := base_okH LibAOmega6Q5R37C00.ok143

def hc145 : HCert := HCert.base LibAOmega6Q5R37C00.c145
theorem hok145 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨401, (some 407), 1, none⟩, ⟨192, none, 1, none⟩] hc145 = true := base_okH LibAOmega6Q5R37C00.ok145

def hc147 : HCert := HCert.base LibAOmega6Q5R37C00.c147
theorem hok147 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨408, (some 408), 1, none⟩, ⟨192, none, 1, none⟩] hc147 = true := base_okH LibAOmega6Q5R37C00.ok147

def hc149 : HCert := HCert.base LibAOmega6Q5R37C00.c149
theorem hok149 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨409, (some 417), 1, none⟩, ⟨192, none, 1, none⟩] hc149 = true := base_okH LibAOmega6Q5R37C00.ok149

def hc151 : HCert := HCert.base LibAOmega6Q5R37C00.c151
theorem hok151 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨418, (some 418), 1, none⟩, ⟨192, none, 1, none⟩] hc151 = true := base_okH LibAOmega6Q5R37C00.ok151

def hc153 : HCert := HCert.base LibAOmega6Q5R37C00.c153
theorem hok153 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨419, (some 419), 1, none⟩, ⟨192, none, 1, none⟩] hc153 = true := base_okH LibAOmega6Q5R37C00.ok153

def hc155 : HCert := HCert.base LibAOmega6Q5R37C00.c155
theorem hok155 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨420, (some 420), 1, none⟩, ⟨192, none, 1, none⟩] hc155 = true := base_okH LibAOmega6Q5R37C00.ok155

def hc157 : HCert := HCert.base LibAOmega6Q5R37C00.c157
theorem hok157 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨421, (some 429), 1, none⟩, ⟨192, none, 1, none⟩] hc157 = true := base_okH LibAOmega6Q5R37C00.ok157

def hc159 : HCert := HCert.base LibAOmega6Q5R37C00.c159
theorem hok159 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨430, (some 430), 1, none⟩, ⟨192, none, 1, none⟩] hc159 = true := base_okH LibAOmega6Q5R37C00.ok159

def hc161 : HCert := HCert.base LibAOmega6Q5R37C00.c161
theorem hok161 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨431, (some 431), 1, none⟩, ⟨192, none, 1, none⟩] hc161 = true := base_okH LibAOmega6Q5R37C00.ok161

def hc163 : HCert := HCert.base LibAOmega6Q5R37C00.c163
theorem hok163 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨192, none, 1, none⟩] hc163 = true := base_okH LibAOmega6Q5R37C00.ok163

def hc165 : HCert := HCert.base LibAOmega6Q5R37C00.c165
theorem hok165 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨433, (some 437), 1, none⟩, ⟨192, none, 1, none⟩] hc165 = true := base_okH LibAOmega6Q5R37C00.ok165

def hc167 : HCert := HCert.base LibAOmega6Q5R37C00.c167
theorem hok167 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨192, none, 1, none⟩] hc167 = true := base_okH LibAOmega6Q5R37C00.ok167

def hc169 : HCert := HCert.base LibAOmega6Q5R37C00.c169
theorem hok169 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨439, (some 441), 1, none⟩, ⟨192, none, 1, none⟩] hc169 = true := base_okH LibAOmega6Q5R37C00.ok169

def hc171 : HCert := HCert.base LibAOmega6Q5R37C00.c171
theorem hok171 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨192, none, 1, none⟩] hc171 = true := base_okH LibAOmega6Q5R37C00.ok171

def hc173 : HCert := HCert.base LibAOmega6Q5R37C00.c173
theorem hok173 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨443, (some 447), 1, none⟩, ⟨192, none, 1, none⟩] hc173 = true := base_okH LibAOmega6Q5R37C00.ok173

def hc175 : HCert := HCert.base LibAOmega6Q5R37C00.c175
theorem hok175 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨448, (some 448), 1, none⟩, ⟨192, none, 1, none⟩] hc175 = true := base_okH LibAOmega6Q5R37C00.ok175

def hc177 : HCert := HCert.base LibAOmega6Q5R37C00.c177
theorem hok177 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨449, (some 455), 1, none⟩, ⟨192, none, 1, none⟩] hc177 = true := base_okH LibAOmega6Q5R37C00.ok177

def hc179 : HCert := HCert.base LibAOmega6Q5R37C00.c179
theorem hok179 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨456, (some 456), 1, none⟩, ⟨192, none, 1, none⟩] hc179 = true := base_okH LibAOmega6Q5R37C00.ok179

def hc181 : HCert := HCert.base LibAOmega6Q5R37C00.c181
theorem hok181 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨457, (some 459), 1, none⟩, ⟨192, none, 1, none⟩] hc181 = true := base_okH LibAOmega6Q5R37C00.ok181

def hc186 : HCert := HCert.base LibAOmega6Q5R37C00.c186
theorem hok186 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨461, (some 461), 1, none⟩, ⟨192, none, 1, none⟩] hc186 = true := base_okH LibAOmega6Q5R37C00.ok186

def hc191 : HCert := HCert.base LibAOmega6Q5R37C00.c191
theorem hok191 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨463, (some 465), 1, none⟩, ⟨192, none, 1, none⟩] hc191 = true := base_okH LibAOmega6Q5R37C00.ok191

def hc196 : HCert := HCert.base LibAOmega6Q5R37C00.c196
theorem hok196 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨467, (some 477), 1, none⟩, ⟨192, none, 1, none⟩] hc196 = true := base_okH LibAOmega6Q5R37C00.ok196

def hc200 : HCert := HCert.base LibAOmega6Q5R37C00.c200
theorem hok200 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨478, (some 478), 1, none⟩, ⟨479, (some 485), 1, none⟩] hc200 = true := base_okH LibAOmega6Q5R37C00.ok200

def hc202 : HCert := HCert.base LibAOmega6Q5R37C00.c202
theorem hok202 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨478, (some 478), 1, none⟩, ⟨486, none, 1, none⟩] hc202 = true := base_okH LibAOmega6Q5R37C00.ok202

def hc204 : HCert := HCert.base LibAOmega6Q5R37C00.c204
theorem hok204 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, (some 1)⟩, ⟨478, (some 478), 1, none⟩, ⟨486, none, 1, none⟩] hc204 = true := base_okH LibAOmega6Q5R37C00.ok204

def hc206 : HCert := HCert.base LibAOmega6Q5R37C00.c206
theorem hok206 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 1, (some 1)⟩, ⟨486, none, 1, none⟩] hc206 = true := base_okH LibAOmega6Q5R37C00.ok206

def hc208 : HCert := HCert.base LibAOmega6Q5R37C00.c208
theorem hok208 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] hc208 = true := base_okH LibAOmega6Q5R37C00.ok208

def hc211 : HCert := HCert.base LibAOmega6Q5R37C00.c211
theorem hok211 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] hc211 = true := base_okH LibAOmega6Q5R37C00.ok211

def hc213 : HCert := HCert.base LibAOmega6Q5R37C00.c213
theorem hok213 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 2, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] hc213 = true := base_okH LibAOmega6Q5R37C00.ok213

def hc215 : HCert := HCert.base LibAOmega6Q5R37C00.c215
theorem hok215 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] hc215 = true := base_okH LibAOmega6Q5R37C00.ok215

def hc217 : HCert := HCert.base LibAOmega6Q5R37C00.c217
theorem hok217 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, (some 3)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] hc217 = true := base_okH LibAOmega6Q5R37C00.ok217

def hc219 : HCert := HCert.base LibAOmega6Q5R37C00.c219
theorem hok219 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 2, (some 2)⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] hc219 = true := base_okH LibAOmega6Q5R37C00.ok219

def hc221 : HCert := HCert.base LibAOmega6Q5R37C00.c221
theorem hok221 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 3, (some 3)⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] hc221 = true := base_okH LibAOmega6Q5R37C00.ok221

def hc223 : HCert := HCert.base LibAOmega6Q5R37C00.c223
theorem hok223 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 4, none⟩, ⟨478, (some 478), 2, (some 2)⟩, ⟨486, none, 1, none⟩] hc223 = true := base_okH LibAOmega6Q5R37C00.ok223

def hc225 : HCert := HCert.base LibAOmega6Q5R37C00.c225
theorem hok225 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 4, none⟩, ⟨478, (some 478), 3, (some 3)⟩, ⟨486, none, 1, none⟩] hc225 = true := base_okH LibAOmega6Q5R37C00.ok225

def hc227 : HCert := HCert.base LibAOmega6Q5R37C00.c227
theorem hok227 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 4, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 4, none⟩, ⟨478, (some 478), 4, none⟩, ⟨486, none, 1, none⟩] hc227 = true := base_okH LibAOmega6Q5R37C00.ok227

def hc229 : HCert := HCert.base LibAOmega6Q5R37C00.c229
theorem hok229 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 4, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 4, none⟩, ⟨478, (some 478), 4, none⟩, ⟨486, none, 1, none⟩] hc229 = true := base_okH LibAOmega6Q5R37C00.ok229

def hc231 : HCert := HCert.base LibAOmega6Q5R37C00.c231
theorem hok231 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, (some 4)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 4, none⟩, ⟨478, (some 478), 4, none⟩, ⟨486, none, 1, none⟩] hc231 = true := base_okH LibAOmega6Q5R37C00.ok231

def hc233 : HCert := HCert.base LibAOmega6Q5R37C00.c233
theorem hok233 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 4, (some 4)⟩, ⟨478, (some 478), 4, none⟩, ⟨486, none, 1, none⟩] hc233 = true := base_okH LibAOmega6Q5R37C00.ok233

def hc235 : HCert := HCert.base LibAOmega6Q5R37C00.c235
theorem hok235 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 5, (some 5)⟩, ⟨478, (some 478), 4, none⟩, ⟨486, none, 1, none⟩] hc235 = true := base_okH LibAOmega6Q5R37C00.ok235

def hc238 : HCert := HCert.base LibAOmega6Q5R37C00.c238
theorem hok238 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] hc238 = true := base_okH LibAOmega6Q5R37C00.ok238

def hc240 : HCert := HCert.base LibAOmega6Q5R37C00.c240
theorem hok240 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] hc240 = true := base_okH LibAOmega6Q5R37C00.ok240

def hc242 : HCert := HCert.base LibAOmega6Q5R37C00.c242
theorem hok242 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] hc242 = true := base_okH LibAOmega6Q5R37C00.ok242

def hc244 : HCert := HCert.base LibAOmega6Q5R37C00.c244
theorem hok244 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] hc244 = true := base_okH LibAOmega6Q5R37C00.ok244

def hc246 : HCert := HCert.base LibAOmega6Q5R37C00.c246
theorem hok246 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] hc246 = true := base_okH LibAOmega6Q5R37C00.ok246

def hc248 : HCert := HCert.base LibAOmega6Q5R37C00.c248
theorem hok248 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, (some 6)⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] hc248 = true := base_okH LibAOmega6Q5R37C00.ok248

def hc250 : HCert := HCert.base LibAOmega6Q5R37C00.c250
theorem hok250 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 7, (some 7)⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] hc250 = true := base_okH LibAOmega6Q5R37C00.ok250

def hc252 : HCert := HCert.base LibAOmega6Q5R37C00.c252
theorem hok252 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, (some 973), 1, none⟩] hc252 = true := base_okH LibAOmega6Q5R37C00.ok252

def hc254 : HCert := HCert.base LibAOmega6Q5R37C00.c254
theorem hok254 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨974, (some 975), 1, none⟩] hc254 = true := base_okH LibAOmega6Q5R37C00.ok254

def hc256 : HCert := HCert.base LibAOmega6Q5R37C00.c256
theorem hok256 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨976, (some 1953), 1, none⟩] hc256 = true := base_okH LibAOmega6Q5R37C00.ok256

def hc258 : HCert := HCert.base LibAOmega6Q5R37C00.c258
theorem hok258 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨1954, (some 1971), 1, none⟩] hc258 = true := base_okH LibAOmega6Q5R37C00.ok258

def hc260 : HCert := HCert.base LibAOmega6Q5R37C00.c260
theorem hok260 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨1972, (some 3945), 1, none⟩] hc260 = true := base_okH LibAOmega6Q5R37C00.ok260

def hc262 : HCert := HCert.base LibAOmega6Q5R37C00.c262
theorem hok262 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨3946, (some 7893), 1, none⟩] hc262 = true := base_okH LibAOmega6Q5R37C00.ok262

def hc264 : HCert := HCert.base LibAOmega6Q5R37C00.c264
theorem hok264 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨7894, (some 7899), 1, none⟩] hc264 = true := base_okH LibAOmega6Q5R37C00.ok264

def hc266 : HCert := HCert.base LibAOmega6Q5R37C00.c266
theorem hok266 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨7900, (some 15801), 1, none⟩] hc266 = true := base_okH LibAOmega6Q5R37C00.ok266

def hc272 : HCert := HCert.base LibAOmega6Q5R37C01.c272
theorem hok272 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨15802, (some 19745), 1, none⟩] hc272 = true := base_okH LibAOmega6Q5R37C01.ok272

def hc273 : HCert := HCert.base LibAOmega6Q5R37C02.c273
theorem hok273 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨19746, (some 23688), 1, none⟩] hc273 = true := base_okH LibAOmega6Q5R37C02.ok273

def hc274 : HCert := HCert.base LibAOmega6Q5R37C02.c274
theorem hok274 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨23689, (some 23701), 1, none⟩] hc274 = true := base_okH LibAOmega6Q5R37C02.ok274

def hc275 : HCert := HCert.base LibAOmega6Q5R37C02.c275
theorem hok275 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨23702, (some 31600), 1, none⟩] hc275 = true := base_okH LibAOmega6Q5R37C02.ok275

def hc276 : HCert := HCert.base LibAOmega6Q5R37C02.c276
theorem hok276 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨31601, (some 31605), 1, none⟩] hc276 = true := base_okH LibAOmega6Q5R37C02.ok276

def hc277 : HCert := HCert.base LibAOmega6Q5R37C02.c277
theorem hok277 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨31606, none, 1, none⟩] hc277 = true := base_okH LibAOmega6Q5R37C02.ok277

def hc279 : HCert := HCert.base LibAOmega6Q5R37C02.c279
theorem hok279 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 5, (some 5)⟩, ⟨486, none, 1, none⟩] hc279 = true := base_okH LibAOmega6Q5R37C02.ok279

def hc281 : HCert := HCert.base LibAOmega6Q5R37C02.c281
theorem hok281 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] hc281 = true := base_okH LibAOmega6Q5R37C02.ok281

def hc283 : HCert := HCert.base LibAOmega6Q5R37C02.c283
theorem hok283 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] hc283 = true := base_okH LibAOmega6Q5R37C02.ok283

def hc285 : HCert := HCert.base LibAOmega6Q5R37C02.c285
theorem hok285 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] hc285 = true := base_okH LibAOmega6Q5R37C02.ok285

def hc287 : HCert := HCert.base LibAOmega6Q5R37C02.c287
theorem hok287 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] hc287 = true := base_okH LibAOmega6Q5R37C02.ok287

def hc289 : HCert := HCert.base LibAOmega6Q5R37C02.c289
theorem hok289 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] hc289 = true := base_okH LibAOmega6Q5R37C02.ok289

def hc291 : HCert := HCert.base LibAOmega6Q5R37C02.c291
theorem hok291 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, (some 6)⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] hc291 = true := base_okH LibAOmega6Q5R37C02.ok291

def hc293 : HCert := HCert.base LibAOmega6Q5R37C02.c293
theorem hok293 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 7, (some 7)⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] hc293 = true := base_okH LibAOmega6Q5R37C02.ok293

def hc295 : HCert := HCert.base LibAOmega6Q5R37C02.c295
theorem hok295 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 6, (some 6)⟩, ⟨486, none, 1, none⟩] hc295 = true := base_okH LibAOmega6Q5R37C02.ok295

def hc297 : HCert := HCert.base LibAOmega6Q5R37C02.c297
theorem hok297 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 7, (some 7)⟩, ⟨486, none, 1, none⟩] hc297 = true := base_okH LibAOmega6Q5R37C02.ok297

def hc299 : HCert := HCert.base LibAOmega6Q5R37C02.c299
theorem hok299 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨486, (some 973), 1, none⟩] hc299 = true := base_okH LibAOmega6Q5R37C02.ok299

def hc301 : HCert := HCert.base LibAOmega6Q5R37C02.c301
theorem hok301 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨974, (some 975), 1, none⟩] hc301 = true := base_okH LibAOmega6Q5R37C02.ok301

def hc303 : HCert := HCert.base LibAOmega6Q5R37C02.c303
theorem hok303 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨976, (some 1953), 1, none⟩] hc303 = true := base_okH LibAOmega6Q5R37C02.ok303

def hc305 : HCert := HCert.base LibAOmega6Q5R37C02.c305
theorem hok305 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨1954, (some 1971), 1, none⟩] hc305 = true := base_okH LibAOmega6Q5R37C02.ok305

def hc307 : HCert := HCert.base LibAOmega6Q5R37C02.c307
theorem hok307 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨1972, (some 3945), 1, none⟩] hc307 = true := base_okH LibAOmega6Q5R37C02.ok307

def hc309 : HCert := HCert.base LibAOmega6Q5R37C02.c309
theorem hok309 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨3946, (some 7893), 1, none⟩] hc309 = true := base_okH LibAOmega6Q5R37C02.ok309

def hc311 : HCert := HCert.base LibAOmega6Q5R37C02.c311
theorem hok311 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨7894, (some 7899), 1, none⟩] hc311 = true := base_okH LibAOmega6Q5R37C02.ok311

def hc313 : HCert := HCert.base LibAOmega6Q5R37C03.c313
theorem hok313 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨7900, (some 15801), 1, none⟩] hc313 = true := base_okH LibAOmega6Q5R37C03.ok313

def hc319 : HCert := HCert.base LibAOmega6Q5R37C03.c319
theorem hok319 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨15802, (some 19745), 1, none⟩] hc319 = true := base_okH LibAOmega6Q5R37C03.ok319

def hc320 : HCert := HCert.base LibAOmega6Q5R37C04.c320
theorem hok320 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨19746, (some 23688), 1, none⟩] hc320 = true := base_okH LibAOmega6Q5R37C04.ok320

def hc321 : HCert := HCert.base LibAOmega6Q5R37C04.c321
theorem hok321 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨23689, (some 23701), 1, none⟩] hc321 = true := base_okH LibAOmega6Q5R37C04.ok321

def hc322 : HCert := HCert.base LibAOmega6Q5R37C04.c322
theorem hok322 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨23702, (some 31600), 1, none⟩] hc322 = true := base_okH LibAOmega6Q5R37C04.ok322

def hc323 : HCert := HCert.base LibAOmega6Q5R37C04.c323
theorem hok323 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨31601, (some 31605), 1, none⟩] hc323 = true := base_okH LibAOmega6Q5R37C04.ok323

def hc324 : HCert := HCert.base LibAOmega6Q5R37C04.c324
theorem hok324 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨31606, none, 1, none⟩] hc324 = true := base_okH LibAOmega6Q5R37C04.ok324

def hc325 : HCert := HCert.base LibAOmega6Q5R37C04.c325
theorem hok325 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨16, (some 16), 2, none⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] hc325 = true := base_okH LibAOmega6Q5R37C04.ok325

def hc327 : HCert := HCert.base LibAOmega6Q5R37C04.c327
theorem hok327 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨479, (some 485), 1, none⟩, ⟨192, none, 1, none⟩] hc327 = true := base_okH LibAOmega6Q5R37C04.ok327

def hc329 : HCert := HCert.base LibAOmega6Q5R37C05.c329
theorem hok329 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨486, (some 486), 1, none⟩, ⟨192, none, 1, none⟩] hc329 = true := base_okH LibAOmega6Q5R37C05.ok329

def hc331 : HCert := HCert.base LibAOmega6Q5R37C05.c331
theorem hok331 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨487, (some 489), 1, none⟩, ⟨192, none, 1, none⟩] hc331 = true := base_okH LibAOmega6Q5R37C05.ok331

def hc333 : HCert := HCert.base LibAOmega6Q5R37C06.c333
theorem hok333 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨490, (some 490), 1, none⟩, ⟨192, none, 1, none⟩] hc333 = true := base_okH LibAOmega6Q5R37C06.ok333

def hc335 : HCert := HCert.base LibAOmega6Q5R37C06.c335
theorem hok335 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨491, (some 497), 1, none⟩, ⟨192, none, 1, none⟩] hc335 = true := base_okH LibAOmega6Q5R37C06.ok335

def hc337 : HCert := HCert.base LibAOmega6Q5R37C06.c337
theorem hok337 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨498, (some 498), 1, none⟩, ⟨192, none, 1, none⟩] hc337 = true := base_okH LibAOmega6Q5R37C06.ok337

def hc339 : HCert := HCert.base LibAOmega6Q5R37C06.c339
theorem hok339 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨499, (some 501), 1, none⟩, ⟨192, none, 1, none⟩] hc339 = true := base_okH LibAOmega6Q5R37C06.ok339

def hc341 : HCert := HCert.base LibAOmega6Q5R37C07.c341
theorem hok341 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨502, (some 502), 1, none⟩, ⟨192, none, 1, none⟩] hc341 = true := base_okH LibAOmega6Q5R37C07.ok341

def hc343 : HCert := HCert.base LibAOmega6Q5R37C07.c343
theorem hok343 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨503, (some 507), 1, none⟩, ⟨192, none, 1, none⟩] hc343 = true := base_okH LibAOmega6Q5R37C07.ok343

def hc345 : HCert := HCert.base LibAOmega6Q5R37C07.c345
theorem hok345 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨508, (some 508), 1, none⟩, ⟨192, none, 1, none⟩] hc345 = true := base_okH LibAOmega6Q5R37C07.ok345

def hc347 : HCert := HCert.base LibAOmega6Q5R37C07.c347
theorem hok347 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨509, (some 519), 1, none⟩, ⟨192, none, 1, none⟩] hc347 = true := base_okH LibAOmega6Q5R37C07.ok347

def hc349 : HCert := HCert.base LibAOmega6Q5R37C08.c349
theorem hok349 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨520, (some 520), 1, none⟩, ⟨192, none, 1, none⟩] hc349 = true := base_okH LibAOmega6Q5R37C08.ok349

def hc351 : HCert := HCert.base LibAOmega6Q5R37C08.c351
theorem hok351 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨521, (some 521), 1, none⟩, ⟨192, none, 1, none⟩] hc351 = true := base_okH LibAOmega6Q5R37C08.ok351

def hc353 : HCert := HCert.base LibAOmega6Q5R37C08.c353
theorem hok353 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨522, (some 522), 1, none⟩, ⟨192, none, 1, none⟩] hc353 = true := base_okH LibAOmega6Q5R37C08.ok353

def hc355 : HCert := HCert.base LibAOmega6Q5R37C08.c355
theorem hok355 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨523, (some 539), 1, none⟩, ⟨192, none, 1, none⟩] hc355 = true := base_okH LibAOmega6Q5R37C08.ok355

def hc357 : HCert := HCert.base LibAOmega6Q5R37C08.c357
theorem hok357 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨540, (some 540), 1, none⟩, ⟨192, none, 1, none⟩] hc357 = true := base_okH LibAOmega6Q5R37C08.ok357

def hc359 : HCert := HCert.base LibAOmega6Q5R37C08.c359
theorem hok359 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨541, (some 545), 1, none⟩, ⟨192, none, 1, none⟩] hc359 = true := base_okH LibAOmega6Q5R37C08.ok359

def hc361 : HCert := HCert.base LibAOmega6Q5R37C08.c361
theorem hok361 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨546, (some 546), 1, none⟩, ⟨192, none, 1, none⟩] hc361 = true := base_okH LibAOmega6Q5R37C08.ok361

def hc363 : HCert := HCert.base LibAOmega6Q5R37C08.c363
theorem hok363 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨547, (some 555), 1, none⟩, ⟨192, none, 1, none⟩] hc363 = true := base_okH LibAOmega6Q5R37C08.ok363

def hc365 : HCert := HCert.base LibAOmega6Q5R37C08.c365
theorem hok365 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨556, (some 556), 1, none⟩, ⟨192, none, 1, none⟩] hc365 = true := base_okH LibAOmega6Q5R37C08.ok365

def hc367 : HCert := HCert.base LibAOmega6Q5R37C08.c367
theorem hok367 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨557, (some 561), 1, none⟩, ⟨192, none, 1, none⟩] hc367 = true := base_okH LibAOmega6Q5R37C08.ok367

def hc369 : HCert := HCert.base LibAOmega6Q5R37C08.c369
theorem hok369 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨562, (some 562), 1, none⟩, ⟨192, none, 1, none⟩] hc369 = true := base_okH LibAOmega6Q5R37C08.ok369

def hc371 : HCert := HCert.base LibAOmega6Q5R37C08.c371
theorem hok371 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨563, (some 567), 1, none⟩, ⟨192, none, 1, none⟩] hc371 = true := base_okH LibAOmega6Q5R37C08.ok371

def hc373 : HCert := HCert.base LibAOmega6Q5R37C08.c373
theorem hok373 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨568, (some 568), 1, none⟩, ⟨192, none, 1, none⟩] hc373 = true := base_okH LibAOmega6Q5R37C08.ok373

def hc375 : HCert := HCert.base LibAOmega6Q5R37C08.c375
theorem hok375 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨569, (some 569), 1, none⟩, ⟨192, none, 1, none⟩] hc375 = true := base_okH LibAOmega6Q5R37C08.ok375

def hc377 : HCert := HCert.base LibAOmega6Q5R37C09.c377
theorem hok377 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨570, (some 570), 1, none⟩, ⟨192, none, 1, none⟩] hc377 = true := base_okH LibAOmega6Q5R37C09.ok377

def hc379 : HCert := HCert.base LibAOmega6Q5R37C09.c379
theorem hok379 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨571, (some 575), 1, none⟩, ⟨192, none, 1, none⟩] hc379 = true := base_okH LibAOmega6Q5R37C09.ok379

def hc381 : HCert := HCert.base LibAOmega6Q5R37C09.c381
theorem hok381 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨576, (some 576), 1, none⟩, ⟨192, none, 1, none⟩] hc381 = true := base_okH LibAOmega6Q5R37C09.ok381

def hc383 : HCert := HCert.base LibAOmega6Q5R37C09.c383
theorem hok383 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨577, (some 585), 1, none⟩, ⟨192, none, 1, none⟩] hc383 = true := base_okH LibAOmega6Q5R37C09.ok383

def hc385 : HCert := HCert.base LibAOmega6Q5R37C09.c385
theorem hok385 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨586, (some 586), 1, none⟩, ⟨192, none, 1, none⟩] hc385 = true := base_okH LibAOmega6Q5R37C09.ok385

def hc387 : HCert := HCert.base LibAOmega6Q5R37C09.c387
theorem hok387 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨587, (some 591), 1, none⟩, ⟨192, none, 1, none⟩] hc387 = true := base_okH LibAOmega6Q5R37C09.ok387

def hc389 : HCert := HCert.base LibAOmega6Q5R37C09.c389
theorem hok389 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨592, (some 592), 1, none⟩, ⟨192, none, 1, none⟩] hc389 = true := base_okH LibAOmega6Q5R37C09.ok389

def hc391 : HCert := HCert.base LibAOmega6Q5R37C09.c391
theorem hok391 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨593, (some 597), 1, none⟩, ⟨192, none, 1, none⟩] hc391 = true := base_okH LibAOmega6Q5R37C09.ok391

def hc393 : HCert := HCert.base LibAOmega6Q5R37C09.c393
theorem hok393 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨598, (some 598), 1, none⟩, ⟨192, none, 1, none⟩] hc393 = true := base_okH LibAOmega6Q5R37C09.ok393

def hc395 : HCert := HCert.base LibAOmega6Q5R37C09.c395
theorem hok395 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨599, (some 599), 1, none⟩, ⟨192, none, 1, none⟩] hc395 = true := base_okH LibAOmega6Q5R37C09.ok395

def hc397 : HCert := HCert.base LibAOmega6Q5R37C09.c397
theorem hok397 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨600, (some 600), 1, none⟩, ⟨192, none, 1, none⟩] hc397 = true := base_okH LibAOmega6Q5R37C09.ok397

def hc399 : HCert := HCert.base LibAOmega6Q5R37C09.c399
theorem hok399 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨601, (some 605), 1, none⟩, ⟨192, none, 1, none⟩] hc399 = true := base_okH LibAOmega6Q5R37C09.ok399

def hc401 : HCert := HCert.base LibAOmega6Q5R37C09.c401
theorem hok401 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨606, (some 606), 1, none⟩, ⟨192, none, 1, none⟩] hc401 = true := base_okH LibAOmega6Q5R37C09.ok401

def hc403 : HCert := HCert.base LibAOmega6Q5R37C09.c403
theorem hok403 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨607, (some 611), 1, none⟩, ⟨192, none, 1, none⟩] hc403 = true := base_okH LibAOmega6Q5R37C09.ok403

def hc405 : HCert := HCert.base LibAOmega6Q5R37C09.c405
theorem hok405 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨612, (some 612), 1, none⟩, ⟨192, none, 1, none⟩] hc405 = true := base_okH LibAOmega6Q5R37C09.ok405

def hc407 : HCert := HCert.base LibAOmega6Q5R37C09.c407
theorem hok407 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨613, (some 615), 1, none⟩, ⟨192, none, 1, none⟩] hc407 = true := base_okH LibAOmega6Q5R37C09.ok407

def hc409 : HCert := HCert.base LibAOmega6Q5R37C09.c409
theorem hok409 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨616, (some 616), 1, none⟩, ⟨192, none, 1, none⟩] hc409 = true := base_okH LibAOmega6Q5R37C09.ok409

def hc411 : HCert := HCert.base LibAOmega6Q5R37C09.c411
theorem hok411 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨617, (some 617), 1, none⟩, ⟨192, none, 1, none⟩] hc411 = true := base_okH LibAOmega6Q5R37C09.ok411

def hc413 : HCert := HCert.base LibAOmega6Q5R37C09.c413
theorem hok413 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨618, (some 618), 1, none⟩, ⟨192, none, 1, none⟩] hc413 = true := base_okH LibAOmega6Q5R37C09.ok413

def hc415 : HCert := HCert.base LibAOmega6Q5R37C09.c415
theorem hok415 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨619, (some 629), 1, none⟩, ⟨192, none, 1, none⟩] hc415 = true := base_okH LibAOmega6Q5R37C09.ok415

def hc417 : HCert := HCert.base LibAOmega6Q5R37C09.c417
theorem hok417 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨630, (some 630), 1, none⟩, ⟨192, none, 1, none⟩] hc417 = true := base_okH LibAOmega6Q5R37C09.ok417

def hc418 : HCert := HCert.base LibAOmega6Q5R37C10.c418
theorem hok418 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨631, none, 1, none⟩, ⟨192, none, 1, none⟩] hc418 = true := base_okH LibAOmega6Q5R37C10.ok418

def hc184 : HCert := HCert.hole
theorem hok184 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨460, (some 460), 1, none⟩, ⟨461, none, 1, none⟩] hc184 = true := hole_okH (by decide)

def hc189 : HCert := HCert.hole
theorem hok189 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨462, (some 462), 1, none⟩, ⟨463, none, 1, none⟩] hc189 = true := hole_okH (by decide)

def hc194 : HCert := HCert.hole
theorem hok194 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨466, (some 466), 1, none⟩, ⟨467, none, 1, none⟩] hc194 = true := hole_okH (by decide)

def hc183 : HCert := HCert.tight 4 hc184
theorem hok183 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨460, (some 460), 1, none⟩, ⟨192, none, 1, none⟩] hc183 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨460, (some 460), 1, none⟩, ⟨192, none, 1, none⟩] 4 hc184 (by decide) hok184

def hc188 : HCert := HCert.tight 4 hc189
theorem hok188 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨462, (some 462), 1, none⟩, ⟨192, none, 1, none⟩] hc188 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨462, (some 462), 1, none⟩, ⟨192, none, 1, none⟩] 4 hc189 (by decide) hok189

def hc193 : HCert := HCert.tight 4 hc194
theorem hok193 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨466, (some 466), 1, none⟩, ⟨192, none, 1, none⟩] hc193 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨466, (some 466), 1, none⟩, ⟨192, none, 1, none⟩] 4 hc194 (by decide) hok194

def hc271 : HCert := HCert.splitP 5 19745 hc272 hc273
theorem hok271 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨15802, (some 23688), 1, none⟩] hc271 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨15802, (some 23688), 1, none⟩] 5 19745 hc272 hc273 (by decide) hok272 hok273

def hc270 : HCert := HCert.splitP 5 23688 hc271 hc274
theorem hok270 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨15802, (some 23701), 1, none⟩] hc270 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨15802, (some 23701), 1, none⟩] 5 23688 hc271 hc274 (by decide) hok271 hok274

def hc269 : HCert := HCert.splitP 5 23701 hc270 hc275
theorem hok269 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨15802, (some 31600), 1, none⟩] hc269 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨15802, (some 31600), 1, none⟩] 5 23701 hc270 hc275 (by decide) hok270 hok275

def hc268 : HCert := HCert.splitP 5 31600 hc269 hc276
theorem hok268 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨15802, (some 31605), 1, none⟩] hc268 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨15802, (some 31605), 1, none⟩] 5 31600 hc269 hc276 (by decide) hok269 hok276

def hc267 : HCert := HCert.splitP 5 31605 hc268 hc277
theorem hok267 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨15802, none, 1, none⟩] hc267 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨15802, none, 1, none⟩] 5 31605 hc268 hc277 (by decide) hok268 hok277

def hc265 : HCert := HCert.splitP 5 15801 hc266 hc267
theorem hok265 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨7900, none, 1, none⟩] hc265 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨7900, none, 1, none⟩] 5 15801 hc266 hc267 (by decide) hok266 hok267

def hc263 : HCert := HCert.splitP 5 7899 hc264 hc265
theorem hok263 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨7894, none, 1, none⟩] hc263 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨7894, none, 1, none⟩] 5 7899 hc264 hc265 (by decide) hok264 hok265

def hc261 : HCert := HCert.splitP 5 7893 hc262 hc263
theorem hok261 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨3946, none, 1, none⟩] hc261 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨3946, none, 1, none⟩] 5 7893 hc262 hc263 (by decide) hok262 hok263

def hc259 : HCert := HCert.splitP 5 3945 hc260 hc261
theorem hok259 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨1972, none, 1, none⟩] hc259 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨1972, none, 1, none⟩] 5 3945 hc260 hc261 (by decide) hok260 hok261

def hc257 : HCert := HCert.splitP 5 1971 hc258 hc259
theorem hok257 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨1954, none, 1, none⟩] hc257 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨1954, none, 1, none⟩] 5 1971 hc258 hc259 (by decide) hok258 hok259

def hc255 : HCert := HCert.splitP 5 1953 hc256 hc257
theorem hok255 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨976, none, 1, none⟩] hc255 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨976, none, 1, none⟩] 5 1953 hc256 hc257 (by decide) hok256 hok257

def hc253 : HCert := HCert.splitP 5 975 hc254 hc255
theorem hok253 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨974, none, 1, none⟩] hc253 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨974, none, 1, none⟩] 5 975 hc254 hc255 (by decide) hok254 hok255

def hc251 : HCert := HCert.splitP 5 973 hc252 hc253
theorem hok251 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] hc251 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] 5 973 hc252 hc253 (by decide) hok252 hok253

def hc249 : HCert := HCert.splitE 3 7 hc250 hc251
theorem hok249 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 7, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] hc249 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 7, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] 3 7 hc250 hc251 (by decide) hok250 hok251

def hc247 : HCert := HCert.splitE 3 6 hc248 hc249
theorem hok247 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] hc247 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] 3 6 hc248 hc249 (by decide) hok248 hok249

def hc245 : HCert := HCert.splitE 1 7 hc246 hc247
theorem hok245 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] hc245 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] 1 7 hc246 hc247 (by decide) hok246 hok247

def hc243 : HCert := HCert.splitE 1 6 hc244 hc245
theorem hok243 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] hc243 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] 1 6 hc244 hc245 (by decide) hok244 hok245

def hc241 : HCert := HCert.splitE 0 7 hc242 hc243
theorem hok241 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] hc241 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] 0 7 hc242 hc243 (by decide) hok242 hok243

def hc239 : HCert := HCert.splitE 0 6 hc240 hc241
theorem hok239 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] hc239 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] 0 6 hc240 hc241 (by decide) hok240 hok241

def hc237 : HCert := HCert.splitE 1 5 hc238 hc239
theorem hok237 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] hc237 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 4, (some 4)⟩, ⟨486, none, 1, none⟩] 1 5 hc238 hc239 (by decide) hok238 hok239

def hc318 : HCert := HCert.splitP 5 19745 hc319 hc320
theorem hok318 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨15802, (some 23688), 1, none⟩] hc318 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨15802, (some 23688), 1, none⟩] 5 19745 hc319 hc320 (by decide) hok319 hok320

def hc317 : HCert := HCert.splitP 5 23688 hc318 hc321
theorem hok317 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨15802, (some 23701), 1, none⟩] hc317 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨15802, (some 23701), 1, none⟩] 5 23688 hc318 hc321 (by decide) hok318 hok321

def hc316 : HCert := HCert.splitP 5 23701 hc317 hc322
theorem hok316 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨15802, (some 31600), 1, none⟩] hc316 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨15802, (some 31600), 1, none⟩] 5 23701 hc317 hc322 (by decide) hok317 hok322

def hc315 : HCert := HCert.splitP 5 31600 hc316 hc323
theorem hok315 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨15802, (some 31605), 1, none⟩] hc315 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨15802, (some 31605), 1, none⟩] 5 31600 hc316 hc323 (by decide) hok316 hok323

def hc314 : HCert := HCert.splitP 5 31605 hc315 hc324
theorem hok314 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨15802, none, 1, none⟩] hc314 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨15802, none, 1, none⟩] 5 31605 hc315 hc324 (by decide) hok315 hok324

def hc312 : HCert := HCert.splitP 5 15801 hc313 hc314
theorem hok312 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨7900, none, 1, none⟩] hc312 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨7900, none, 1, none⟩] 5 15801 hc313 hc314 (by decide) hok313 hok314

def hc310 : HCert := HCert.splitP 5 7899 hc311 hc312
theorem hok310 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨7894, none, 1, none⟩] hc310 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨7894, none, 1, none⟩] 5 7899 hc311 hc312 (by decide) hok311 hok312

def hc308 : HCert := HCert.splitP 5 7893 hc309 hc310
theorem hok308 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨3946, none, 1, none⟩] hc308 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨3946, none, 1, none⟩] 5 7893 hc309 hc310 (by decide) hok309 hok310

def hc306 : HCert := HCert.splitP 5 3945 hc307 hc308
theorem hok306 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨1972, none, 1, none⟩] hc306 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨1972, none, 1, none⟩] 5 3945 hc307 hc308 (by decide) hok307 hok308

def hc304 : HCert := HCert.splitP 5 1971 hc305 hc306
theorem hok304 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨1954, none, 1, none⟩] hc304 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨1954, none, 1, none⟩] 5 1971 hc305 hc306 (by decide) hok305 hok306

def hc302 : HCert := HCert.splitP 5 1953 hc303 hc304
theorem hok302 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨976, none, 1, none⟩] hc302 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨976, none, 1, none⟩] 5 1953 hc303 hc304 (by decide) hok303 hok304

def hc300 : HCert := HCert.splitP 5 975 hc301 hc302
theorem hok300 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨974, none, 1, none⟩] hc300 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨974, none, 1, none⟩] 5 975 hc301 hc302 (by decide) hok301 hok302

def hc298 : HCert := HCert.splitP 5 973 hc299 hc300
theorem hok298 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨486, none, 1, none⟩] hc298 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 8, none⟩, ⟨486, none, 1, none⟩] 5 973 hc299 hc300 (by decide) hok299 hok300

def hc296 : HCert := HCert.splitE 4 7 hc297 hc298
theorem hok296 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 7, none⟩, ⟨486, none, 1, none⟩] hc296 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 7, none⟩, ⟨486, none, 1, none⟩] 4 7 hc297 hc298 (by decide) hok297 hok298

def hc294 : HCert := HCert.splitE 4 6 hc295 hc296
theorem hok294 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] hc294 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 8, none⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] 4 6 hc295 hc296 (by decide) hok295 hok296

def hc292 : HCert := HCert.splitE 3 7 hc293 hc294
theorem hok292 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 7, none⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] hc292 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 7, none⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] 3 7 hc293 hc294 (by decide) hok293 hok294

def hc290 : HCert := HCert.splitE 3 6 hc291 hc292
theorem hok290 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] hc290 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] 3 6 hc291 hc292 (by decide) hok291 hok292

def hc288 : HCert := HCert.splitE 1 7 hc289 hc290
theorem hok288 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] hc288 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] 1 7 hc289 hc290 (by decide) hok289 hok290

def hc286 : HCert := HCert.splitE 1 6 hc287 hc288
theorem hok286 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] hc286 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] 1 6 hc287 hc288 (by decide) hok287 hok288

def hc284 : HCert := HCert.splitE 0 7 hc285 hc286
theorem hok284 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] hc284 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] 0 7 hc285 hc286 (by decide) hok285 hok286

def hc282 : HCert := HCert.splitE 0 6 hc283 hc284
theorem hok282 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] hc282 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] 0 6 hc283 hc284 (by decide) hok283 hok284

def hc280 : HCert := HCert.splitE 1 5 hc281 hc282
theorem hok280 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] hc280 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 6, none⟩, ⟨486, none, 1, none⟩] 1 5 hc281 hc282 (by decide) hok281 hok282

def hc278 : HCert := HCert.splitE 4 5 hc279 hc280
theorem hok278 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 5, none⟩, ⟨486, none, 1, none⟩] hc278 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 5, none⟩, ⟨486, none, 1, none⟩] 4 5 hc279 hc280 (by decide) hok279 hok280

def hc236 : HCert := HCert.splitE 4 4 hc237 hc278
theorem hok236 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 4, none⟩, ⟨486, none, 1, none⟩] hc236 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 6, none⟩, ⟨478, (some 478), 4, none⟩, ⟨486, none, 1, none⟩] 4 4 hc237 hc278 (by decide) hok237 hok278

def hc234 : HCert := HCert.splitE 3 5 hc235 hc236
theorem hok234 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 5, none⟩, ⟨478, (some 478), 4, none⟩, ⟨486, none, 1, none⟩] hc234 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 5, none⟩, ⟨478, (some 478), 4, none⟩, ⟨486, none, 1, none⟩] 3 5 hc235 hc236 (by decide) hok235 hok236

def hc232 : HCert := HCert.splitE 3 4 hc233 hc234
theorem hok232 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 4, none⟩, ⟨478, (some 478), 4, none⟩, ⟨486, none, 1, none⟩] hc232 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 4, none⟩, ⟨478, (some 478), 4, none⟩, ⟨486, none, 1, none⟩] 3 4 hc233 hc234 (by decide) hok233 hok234

def hc230 : HCert := HCert.splitE 1 4 hc231 hc232
theorem hok230 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 4, none⟩, ⟨478, (some 478), 4, none⟩, ⟨486, none, 1, none⟩] hc230 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 4, none⟩, ⟨478, (some 478), 4, none⟩, ⟨486, none, 1, none⟩] 1 4 hc231 hc232 (by decide) hok231 hok232

def hc228 : HCert := HCert.splitE 0 5 hc229 hc230
theorem hok228 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 4, none⟩, ⟨478, (some 478), 4, none⟩, ⟨486, none, 1, none⟩] hc228 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 4, none⟩, ⟨478, (some 478), 4, none⟩, ⟨486, none, 1, none⟩] 0 5 hc229 hc230 (by decide) hok229 hok230

def hc226 : HCert := HCert.splitE 0 4 hc227 hc228
theorem hok226 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 4, none⟩, ⟨478, (some 478), 4, none⟩, ⟨486, none, 1, none⟩] hc226 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 4, none⟩, ⟨478, (some 478), 4, none⟩, ⟨486, none, 1, none⟩] 0 4 hc227 hc228 (by decide) hok227 hok228

def hc224 : HCert := HCert.splitE 4 3 hc225 hc226
theorem hok224 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 4, none⟩, ⟨478, (some 478), 3, none⟩, ⟨486, none, 1, none⟩] hc224 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 4, none⟩, ⟨478, (some 478), 3, none⟩, ⟨486, none, 1, none⟩] 4 3 hc225 hc226 (by decide) hok225 hok226

def hc222 : HCert := HCert.splitE 4 2 hc223 hc224
theorem hok222 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 4, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] hc222 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 4, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] 4 2 hc223 hc224 (by decide) hok223 hok224

def hc220 : HCert := HCert.splitE 3 3 hc221 hc222
theorem hok220 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 3, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] hc220 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 3, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] 3 3 hc221 hc222 (by decide) hok221 hok222

def hc218 : HCert := HCert.splitE 3 2 hc219 hc220
theorem hok218 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] hc218 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] 3 2 hc219 hc220 (by decide) hok219 hok220

def hc216 : HCert := HCert.splitE 1 3 hc217 hc218
theorem hok216 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] hc216 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] 1 3 hc217 hc218 (by decide) hok217 hok218

def hc214 : HCert := HCert.splitE 1 2 hc215 hc216
theorem hok214 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] hc214 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] 1 2 hc215 hc216 (by decide) hok215 hok216

def hc212 : HCert := HCert.splitE 0 3 hc213 hc214
theorem hok212 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] hc212 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] 0 3 hc213 hc214 (by decide) hok213 hok214

def hc210 : HCert := HCert.splitE 0 2 hc211 hc212
theorem hok210 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] hc210 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] 0 2 hc211 hc212 (by decide) hok211 hok212

def hc209 : HCert := HCert.splitE 2 1 hc210 hc325
theorem hok209 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] hc209 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] 2 1 hc210 hc325 (by decide) hok210 hok325

def hc207 : HCert := HCert.splitE 1 1 hc208 hc209
theorem hok207 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] hc207 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 2, none⟩, ⟨486, none, 1, none⟩] 1 1 hc208 hc209 (by decide) hok208 hok209

def hc205 : HCert := HCert.splitE 4 1 hc206 hc207
theorem hok205 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 1, none⟩, ⟨486, none, 1, none⟩] hc205 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 2, none⟩, ⟨478, (some 478), 1, none⟩, ⟨486, none, 1, none⟩] 4 1 hc206 hc207 (by decide) hok206 hok207

def hc203 : HCert := HCert.splitE 3 1 hc204 hc205
theorem hok203 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨478, (some 478), 1, none⟩, ⟨486, none, 1, none⟩] hc203 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨478, (some 478), 1, none⟩, ⟨486, none, 1, none⟩] 3 1 hc204 hc205 (by decide) hok204 hok205

def hc201 : HCert := HCert.splitE 0 1 hc202 hc203
theorem hok201 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨478, (some 478), 1, none⟩, ⟨486, none, 1, none⟩] hc201 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨478, (some 478), 1, none⟩, ⟨486, none, 1, none⟩] 0 1 hc202 hc203 (by decide) hok202 hok203

def hc199 : HCert := HCert.splitP 5 485 hc200 hc201
theorem hok199 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨478, (some 478), 1, none⟩, ⟨479, none, 1, none⟩] hc199 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨478, (some 478), 1, none⟩, ⟨479, none, 1, none⟩] 5 485 hc200 hc201 (by decide) hok200 hok201

def hc198 : HCert := HCert.tight 4 hc199
theorem hok198 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨478, (some 478), 1, none⟩, ⟨192, none, 1, none⟩] hc198 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨478, (some 478), 1, none⟩, ⟨192, none, 1, none⟩] 4 hc199 (by decide) hok199

def hc416 : HCert := HCert.splitP 4 630 hc417 hc418
theorem hok416 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨630, none, 1, none⟩, ⟨192, none, 1, none⟩] hc416 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨630, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 630 hc417 hc418 (by decide) hok417 hok418

def hc414 : HCert := HCert.splitP 4 629 hc415 hc416
theorem hok414 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨619, none, 1, none⟩, ⟨192, none, 1, none⟩] hc414 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨619, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 629 hc415 hc416 (by decide) hok415 hok416

def hc412 : HCert := HCert.splitP 4 618 hc413 hc414
theorem hok412 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨618, none, 1, none⟩, ⟨192, none, 1, none⟩] hc412 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨618, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 618 hc413 hc414 (by decide) hok413 hok414

def hc410 : HCert := HCert.splitP 4 617 hc411 hc412
theorem hok410 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨617, none, 1, none⟩, ⟨192, none, 1, none⟩] hc410 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨617, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 617 hc411 hc412 (by decide) hok411 hok412

def hc408 : HCert := HCert.splitP 4 616 hc409 hc410
theorem hok408 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨616, none, 1, none⟩, ⟨192, none, 1, none⟩] hc408 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨616, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 616 hc409 hc410 (by decide) hok409 hok410

def hc406 : HCert := HCert.splitP 4 615 hc407 hc408
theorem hok406 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨613, none, 1, none⟩, ⟨192, none, 1, none⟩] hc406 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨613, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 615 hc407 hc408 (by decide) hok407 hok408

def hc404 : HCert := HCert.splitP 4 612 hc405 hc406
theorem hok404 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨612, none, 1, none⟩, ⟨192, none, 1, none⟩] hc404 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨612, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 612 hc405 hc406 (by decide) hok405 hok406

def hc402 : HCert := HCert.splitP 4 611 hc403 hc404
theorem hok402 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨607, none, 1, none⟩, ⟨192, none, 1, none⟩] hc402 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨607, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 611 hc403 hc404 (by decide) hok403 hok404

def hc400 : HCert := HCert.splitP 4 606 hc401 hc402
theorem hok400 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨606, none, 1, none⟩, ⟨192, none, 1, none⟩] hc400 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨606, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 606 hc401 hc402 (by decide) hok401 hok402

def hc398 : HCert := HCert.splitP 4 605 hc399 hc400
theorem hok398 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨601, none, 1, none⟩, ⟨192, none, 1, none⟩] hc398 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨601, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 605 hc399 hc400 (by decide) hok399 hok400

def hc396 : HCert := HCert.splitP 4 600 hc397 hc398
theorem hok396 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨600, none, 1, none⟩, ⟨192, none, 1, none⟩] hc396 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨600, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 600 hc397 hc398 (by decide) hok397 hok398

def hc394 : HCert := HCert.splitP 4 599 hc395 hc396
theorem hok394 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨599, none, 1, none⟩, ⟨192, none, 1, none⟩] hc394 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨599, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 599 hc395 hc396 (by decide) hok395 hok396

def hc392 : HCert := HCert.splitP 4 598 hc393 hc394
theorem hok392 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨598, none, 1, none⟩, ⟨192, none, 1, none⟩] hc392 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨598, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 598 hc393 hc394 (by decide) hok393 hok394

def hc390 : HCert := HCert.splitP 4 597 hc391 hc392
theorem hok390 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨593, none, 1, none⟩, ⟨192, none, 1, none⟩] hc390 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨593, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 597 hc391 hc392 (by decide) hok391 hok392

def hc388 : HCert := HCert.splitP 4 592 hc389 hc390
theorem hok388 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨592, none, 1, none⟩, ⟨192, none, 1, none⟩] hc388 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨592, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 592 hc389 hc390 (by decide) hok389 hok390

def hc386 : HCert := HCert.splitP 4 591 hc387 hc388
theorem hok386 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨587, none, 1, none⟩, ⟨192, none, 1, none⟩] hc386 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨587, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 591 hc387 hc388 (by decide) hok387 hok388

def hc384 : HCert := HCert.splitP 4 586 hc385 hc386
theorem hok384 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨586, none, 1, none⟩, ⟨192, none, 1, none⟩] hc384 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨586, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 586 hc385 hc386 (by decide) hok385 hok386

def hc382 : HCert := HCert.splitP 4 585 hc383 hc384
theorem hok382 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨577, none, 1, none⟩, ⟨192, none, 1, none⟩] hc382 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨577, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 585 hc383 hc384 (by decide) hok383 hok384

def hc380 : HCert := HCert.splitP 4 576 hc381 hc382
theorem hok380 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨576, none, 1, none⟩, ⟨192, none, 1, none⟩] hc380 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨576, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 576 hc381 hc382 (by decide) hok381 hok382

def hc378 : HCert := HCert.splitP 4 575 hc379 hc380
theorem hok378 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨571, none, 1, none⟩, ⟨192, none, 1, none⟩] hc378 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨571, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 575 hc379 hc380 (by decide) hok379 hok380

def hc376 : HCert := HCert.splitP 4 570 hc377 hc378
theorem hok376 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨570, none, 1, none⟩, ⟨192, none, 1, none⟩] hc376 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨570, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 570 hc377 hc378 (by decide) hok377 hok378

def hc374 : HCert := HCert.splitP 4 569 hc375 hc376
theorem hok374 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨569, none, 1, none⟩, ⟨192, none, 1, none⟩] hc374 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨569, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 569 hc375 hc376 (by decide) hok375 hok376

def hc372 : HCert := HCert.splitP 4 568 hc373 hc374
theorem hok372 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨568, none, 1, none⟩, ⟨192, none, 1, none⟩] hc372 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨568, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 568 hc373 hc374 (by decide) hok373 hok374

def hc370 : HCert := HCert.splitP 4 567 hc371 hc372
theorem hok370 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨563, none, 1, none⟩, ⟨192, none, 1, none⟩] hc370 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨563, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 567 hc371 hc372 (by decide) hok371 hok372

def hc368 : HCert := HCert.splitP 4 562 hc369 hc370
theorem hok368 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨562, none, 1, none⟩, ⟨192, none, 1, none⟩] hc368 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨562, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 562 hc369 hc370 (by decide) hok369 hok370

def hc366 : HCert := HCert.splitP 4 561 hc367 hc368
theorem hok366 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨557, none, 1, none⟩, ⟨192, none, 1, none⟩] hc366 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨557, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 561 hc367 hc368 (by decide) hok367 hok368

def hc364 : HCert := HCert.splitP 4 556 hc365 hc366
theorem hok364 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨556, none, 1, none⟩, ⟨192, none, 1, none⟩] hc364 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨556, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 556 hc365 hc366 (by decide) hok365 hok366

def hc362 : HCert := HCert.splitP 4 555 hc363 hc364
theorem hok362 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨547, none, 1, none⟩, ⟨192, none, 1, none⟩] hc362 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨547, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 555 hc363 hc364 (by decide) hok363 hok364

def hc360 : HCert := HCert.splitP 4 546 hc361 hc362
theorem hok360 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨546, none, 1, none⟩, ⟨192, none, 1, none⟩] hc360 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨546, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 546 hc361 hc362 (by decide) hok361 hok362

def hc358 : HCert := HCert.splitP 4 545 hc359 hc360
theorem hok358 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨541, none, 1, none⟩, ⟨192, none, 1, none⟩] hc358 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨541, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 545 hc359 hc360 (by decide) hok359 hok360

def hc356 : HCert := HCert.splitP 4 540 hc357 hc358
theorem hok356 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨540, none, 1, none⟩, ⟨192, none, 1, none⟩] hc356 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨540, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 540 hc357 hc358 (by decide) hok357 hok358

def hc354 : HCert := HCert.splitP 4 539 hc355 hc356
theorem hok354 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨523, none, 1, none⟩, ⟨192, none, 1, none⟩] hc354 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨523, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 539 hc355 hc356 (by decide) hok355 hok356

def hc352 : HCert := HCert.splitP 4 522 hc353 hc354
theorem hok352 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨522, none, 1, none⟩, ⟨192, none, 1, none⟩] hc352 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨522, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 522 hc353 hc354 (by decide) hok353 hok354

def hc350 : HCert := HCert.splitP 4 521 hc351 hc352
theorem hok350 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨521, none, 1, none⟩, ⟨192, none, 1, none⟩] hc350 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨521, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 521 hc351 hc352 (by decide) hok351 hok352

def hc348 : HCert := HCert.splitP 4 520 hc349 hc350
theorem hok348 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨520, none, 1, none⟩, ⟨192, none, 1, none⟩] hc348 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨520, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 520 hc349 hc350 (by decide) hok349 hok350

def hc346 : HCert := HCert.splitP 4 519 hc347 hc348
theorem hok346 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨509, none, 1, none⟩, ⟨192, none, 1, none⟩] hc346 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨509, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 519 hc347 hc348 (by decide) hok347 hok348

def hc344 : HCert := HCert.splitP 4 508 hc345 hc346
theorem hok344 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨508, none, 1, none⟩, ⟨192, none, 1, none⟩] hc344 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨508, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 508 hc345 hc346 (by decide) hok345 hok346

def hc342 : HCert := HCert.splitP 4 507 hc343 hc344
theorem hok342 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨503, none, 1, none⟩, ⟨192, none, 1, none⟩] hc342 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨503, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 507 hc343 hc344 (by decide) hok343 hok344

def hc340 : HCert := HCert.splitP 4 502 hc341 hc342
theorem hok340 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨502, none, 1, none⟩, ⟨192, none, 1, none⟩] hc340 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨502, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 502 hc341 hc342 (by decide) hok341 hok342

def hc338 : HCert := HCert.splitP 4 501 hc339 hc340
theorem hok338 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨499, none, 1, none⟩, ⟨192, none, 1, none⟩] hc338 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨499, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 501 hc339 hc340 (by decide) hok339 hok340

def hc336 : HCert := HCert.splitP 4 498 hc337 hc338
theorem hok336 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨498, none, 1, none⟩, ⟨192, none, 1, none⟩] hc336 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨498, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 498 hc337 hc338 (by decide) hok337 hok338

def hc334 : HCert := HCert.splitP 4 497 hc335 hc336
theorem hok334 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨491, none, 1, none⟩, ⟨192, none, 1, none⟩] hc334 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨491, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 497 hc335 hc336 (by decide) hok335 hok336

def hc332 : HCert := HCert.splitP 4 490 hc333 hc334
theorem hok332 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨490, none, 1, none⟩, ⟨192, none, 1, none⟩] hc332 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨490, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 490 hc333 hc334 (by decide) hok333 hok334

def hc330 : HCert := HCert.splitP 4 489 hc331 hc332
theorem hok330 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨487, none, 1, none⟩, ⟨192, none, 1, none⟩] hc330 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨487, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 489 hc331 hc332 (by decide) hok331 hok332

def hc328 : HCert := HCert.splitP 4 486 hc329 hc330
theorem hok328 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨486, none, 1, none⟩, ⟨192, none, 1, none⟩] hc328 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨486, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 486 hc329 hc330 (by decide) hok329 hok330

def hc326 : HCert := HCert.splitP 4 485 hc327 hc328
theorem hok326 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨479, none, 1, none⟩, ⟨192, none, 1, none⟩] hc326 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨479, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 485 hc327 hc328 (by decide) hok327 hok328

def hc197 : HCert := HCert.splitP 4 478 hc198 hc326
theorem hok197 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨478, none, 1, none⟩, ⟨192, none, 1, none⟩] hc197 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨478, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 478 hc198 hc326 (by decide) hok198 hok326

def hc195 : HCert := HCert.splitP 4 477 hc196 hc197
theorem hok195 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨467, none, 1, none⟩, ⟨192, none, 1, none⟩] hc195 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨467, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 477 hc196 hc197 (by decide) hok196 hok197

def hc192 : HCert := HCert.splitP 4 466 hc193 hc195
theorem hok192 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨466, none, 1, none⟩, ⟨192, none, 1, none⟩] hc192 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨466, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 466 hc193 hc195 (by decide) hok193 hok195

def hc190 : HCert := HCert.splitP 4 465 hc191 hc192
theorem hok190 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨463, none, 1, none⟩, ⟨192, none, 1, none⟩] hc190 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨463, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 465 hc191 hc192 (by decide) hok191 hok192

def hc187 : HCert := HCert.splitP 4 462 hc188 hc190
theorem hok187 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨462, none, 1, none⟩, ⟨192, none, 1, none⟩] hc187 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨462, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 462 hc188 hc190 (by decide) hok188 hok190

def hc185 : HCert := HCert.splitP 4 461 hc186 hc187
theorem hok185 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨461, none, 1, none⟩, ⟨192, none, 1, none⟩] hc185 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨461, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 461 hc186 hc187 (by decide) hok186 hok187

def hc182 : HCert := HCert.splitP 4 460 hc183 hc185
theorem hok182 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨460, none, 1, none⟩, ⟨192, none, 1, none⟩] hc182 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨460, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 460 hc183 hc185 (by decide) hok183 hok185

def hc180 : HCert := HCert.splitP 4 459 hc181 hc182
theorem hok180 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨457, none, 1, none⟩, ⟨192, none, 1, none⟩] hc180 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨457, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 459 hc181 hc182 (by decide) hok181 hok182

def hc178 : HCert := HCert.splitP 4 456 hc179 hc180
theorem hok178 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨456, none, 1, none⟩, ⟨192, none, 1, none⟩] hc178 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨456, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 456 hc179 hc180 (by decide) hok179 hok180

def hc176 : HCert := HCert.splitP 4 455 hc177 hc178
theorem hok176 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨449, none, 1, none⟩, ⟨192, none, 1, none⟩] hc176 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨449, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 455 hc177 hc178 (by decide) hok177 hok178

def hc174 : HCert := HCert.splitP 4 448 hc175 hc176
theorem hok174 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨448, none, 1, none⟩, ⟨192, none, 1, none⟩] hc174 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨448, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 448 hc175 hc176 (by decide) hok175 hok176

def hc172 : HCert := HCert.splitP 4 447 hc173 hc174
theorem hok172 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨443, none, 1, none⟩, ⟨192, none, 1, none⟩] hc172 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨443, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 447 hc173 hc174 (by decide) hok173 hok174

def hc170 : HCert := HCert.splitP 4 442 hc171 hc172
theorem hok170 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨442, none, 1, none⟩, ⟨192, none, 1, none⟩] hc170 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨442, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 442 hc171 hc172 (by decide) hok171 hok172

def hc168 : HCert := HCert.splitP 4 441 hc169 hc170
theorem hok168 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨439, none, 1, none⟩, ⟨192, none, 1, none⟩] hc168 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨439, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 441 hc169 hc170 (by decide) hok169 hok170

def hc166 : HCert := HCert.splitP 4 438 hc167 hc168
theorem hok166 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨438, none, 1, none⟩, ⟨192, none, 1, none⟩] hc166 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨438, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 438 hc167 hc168 (by decide) hok167 hok168

def hc164 : HCert := HCert.splitP 4 437 hc165 hc166
theorem hok164 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨433, none, 1, none⟩, ⟨192, none, 1, none⟩] hc164 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨433, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 437 hc165 hc166 (by decide) hok165 hok166

def hc162 : HCert := HCert.splitP 4 432 hc163 hc164
theorem hok162 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨432, none, 1, none⟩, ⟨192, none, 1, none⟩] hc162 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨432, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 432 hc163 hc164 (by decide) hok163 hok164

def hc160 : HCert := HCert.splitP 4 431 hc161 hc162
theorem hok160 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨431, none, 1, none⟩, ⟨192, none, 1, none⟩] hc160 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨431, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 431 hc161 hc162 (by decide) hok161 hok162

def hc158 : HCert := HCert.splitP 4 430 hc159 hc160
theorem hok158 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨430, none, 1, none⟩, ⟨192, none, 1, none⟩] hc158 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨430, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 430 hc159 hc160 (by decide) hok159 hok160

def hc156 : HCert := HCert.splitP 4 429 hc157 hc158
theorem hok156 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨421, none, 1, none⟩, ⟨192, none, 1, none⟩] hc156 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨421, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 429 hc157 hc158 (by decide) hok157 hok158

def hc154 : HCert := HCert.splitP 4 420 hc155 hc156
theorem hok154 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨420, none, 1, none⟩, ⟨192, none, 1, none⟩] hc154 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨420, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 420 hc155 hc156 (by decide) hok155 hok156

def hc152 : HCert := HCert.splitP 4 419 hc153 hc154
theorem hok152 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨419, none, 1, none⟩, ⟨192, none, 1, none⟩] hc152 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨419, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 419 hc153 hc154 (by decide) hok153 hok154

def hc150 : HCert := HCert.splitP 4 418 hc151 hc152
theorem hok150 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨418, none, 1, none⟩, ⟨192, none, 1, none⟩] hc150 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨418, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 418 hc151 hc152 (by decide) hok151 hok152

def hc148 : HCert := HCert.splitP 4 417 hc149 hc150
theorem hok148 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨409, none, 1, none⟩, ⟨192, none, 1, none⟩] hc148 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨409, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 417 hc149 hc150 (by decide) hok149 hok150

def hc146 : HCert := HCert.splitP 4 408 hc147 hc148
theorem hok146 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨408, none, 1, none⟩, ⟨192, none, 1, none⟩] hc146 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨408, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 408 hc147 hc148 (by decide) hok147 hok148

def hc144 : HCert := HCert.splitP 4 407 hc145 hc146
theorem hok144 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨401, none, 1, none⟩, ⟨192, none, 1, none⟩] hc144 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨401, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 407 hc145 hc146 (by decide) hok145 hok146

def hc142 : HCert := HCert.splitP 4 400 hc143 hc144
theorem hok142 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨400, none, 1, none⟩, ⟨192, none, 1, none⟩] hc142 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨400, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 400 hc143 hc144 (by decide) hok143 hok144

def hc140 : HCert := HCert.splitP 4 399 hc141 hc142
theorem hok140 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨397, none, 1, none⟩, ⟨192, none, 1, none⟩] hc140 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨397, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 399 hc141 hc142 (by decide) hok141 hok142

def hc138 : HCert := HCert.splitP 4 396 hc139 hc140
theorem hok138 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨396, none, 1, none⟩, ⟨192, none, 1, none⟩] hc138 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨396, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 396 hc139 hc140 (by decide) hok139 hok140

def hc136 : HCert := HCert.splitP 4 395 hc137 hc138
theorem hok136 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨389, none, 1, none⟩, ⟨192, none, 1, none⟩] hc136 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨389, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 395 hc137 hc138 (by decide) hok137 hok138

def hc134 : HCert := HCert.splitP 4 388 hc135 hc136
theorem hok134 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨388, none, 1, none⟩, ⟨192, none, 1, none⟩] hc134 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨388, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 388 hc135 hc136 (by decide) hok135 hok136

def hc132 : HCert := HCert.splitP 4 387 hc133 hc134
theorem hok132 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨383, none, 1, none⟩, ⟨192, none, 1, none⟩] hc132 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨383, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 387 hc133 hc134 (by decide) hok133 hok134

def hc130 : HCert := HCert.splitP 4 382 hc131 hc132
theorem hok130 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨382, none, 1, none⟩, ⟨192, none, 1, none⟩] hc130 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨382, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 382 hc131 hc132 (by decide) hok131 hok132

def hc128 : HCert := HCert.splitP 4 381 hc129 hc130
theorem hok128 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨379, none, 1, none⟩, ⟨192, none, 1, none⟩] hc128 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨379, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 381 hc129 hc130 (by decide) hok129 hok130

def hc126 : HCert := HCert.splitP 4 378 hc127 hc128
theorem hok126 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨378, none, 1, none⟩, ⟨192, none, 1, none⟩] hc126 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨378, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 378 hc127 hc128 (by decide) hok127 hok128

def hc124 : HCert := HCert.splitP 4 377 hc125 hc126
theorem hok124 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨373, none, 1, none⟩, ⟨192, none, 1, none⟩] hc124 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨373, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 377 hc125 hc126 (by decide) hok125 hok126

def hc122 : HCert := HCert.splitP 4 372 hc123 hc124
theorem hok122 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨372, none, 1, none⟩, ⟨192, none, 1, none⟩] hc122 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨372, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 372 hc123 hc124 (by decide) hok123 hok124

def hc120 : HCert := HCert.splitP 4 371 hc121 hc122
theorem hok120 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨367, none, 1, none⟩, ⟨192, none, 1, none⟩] hc120 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨367, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 371 hc121 hc122 (by decide) hok121 hok122

def hc118 : HCert := HCert.splitP 4 366 hc119 hc120
theorem hok118 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨366, none, 1, none⟩, ⟨192, none, 1, none⟩] hc118 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨366, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 366 hc119 hc120 (by decide) hok119 hok120

def hc116 : HCert := HCert.splitP 4 365 hc117 hc118
theorem hok116 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨359, none, 1, none⟩, ⟨192, none, 1, none⟩] hc116 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨359, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 365 hc117 hc118 (by decide) hok117 hok118

def hc114 : HCert := HCert.splitP 4 358 hc115 hc116
theorem hok114 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨358, none, 1, none⟩, ⟨192, none, 1, none⟩] hc114 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨358, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 358 hc115 hc116 (by decide) hok115 hok116

def hc112 : HCert := HCert.splitP 4 357 hc113 hc114
theorem hok112 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨353, none, 1, none⟩, ⟨192, none, 1, none⟩] hc112 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨353, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 357 hc113 hc114 (by decide) hok113 hok114

def hc110 : HCert := HCert.splitP 4 352 hc111 hc112
theorem hok110 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨352, none, 1, none⟩, ⟨192, none, 1, none⟩] hc110 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨352, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 352 hc111 hc112 (by decide) hok111 hok112

def hc108 : HCert := HCert.splitP 4 351 hc109 hc110
theorem hok108 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨349, none, 1, none⟩, ⟨192, none, 1, none⟩] hc108 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨349, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 351 hc109 hc110 (by decide) hok109 hok110

def hc106 : HCert := HCert.splitP 4 348 hc107 hc108
theorem hok106 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨348, none, 1, none⟩, ⟨192, none, 1, none⟩] hc106 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨348, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 348 hc107 hc108 (by decide) hok107 hok108

def hc104 : HCert := HCert.splitP 4 347 hc105 hc106
theorem hok104 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨347, none, 1, none⟩, ⟨192, none, 1, none⟩] hc104 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨347, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 347 hc105 hc106 (by decide) hok105 hok106

def hc102 : HCert := HCert.splitP 4 346 hc103 hc104
theorem hok102 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨346, none, 1, none⟩, ⟨192, none, 1, none⟩] hc102 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨346, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 346 hc103 hc104 (by decide) hok103 hok104

def hc100 : HCert := HCert.splitP 4 345 hc101 hc102
theorem hok100 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨337, none, 1, none⟩, ⟨192, none, 1, none⟩] hc100 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨337, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 345 hc101 hc102 (by decide) hok101 hok102

def hc98 : HCert := HCert.splitP 4 336 hc99 hc100
theorem hok98 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨336, none, 1, none⟩, ⟨192, none, 1, none⟩] hc98 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨336, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 336 hc99 hc100 (by decide) hok99 hok100

def hc96 : HCert := HCert.splitP 4 335 hc97 hc98
theorem hok96 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨331, none, 1, none⟩, ⟨192, none, 1, none⟩] hc96 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨331, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 335 hc97 hc98 (by decide) hok97 hok98

def hc94 : HCert := HCert.splitP 4 330 hc95 hc96
theorem hok94 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨330, none, 1, none⟩, ⟨192, none, 1, none⟩] hc94 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨330, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 330 hc95 hc96 (by decide) hok95 hok96

def hc92 : HCert := HCert.splitP 4 329 hc93 hc94
theorem hok92 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨317, none, 1, none⟩, ⟨192, none, 1, none⟩] hc92 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨317, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 329 hc93 hc94 (by decide) hok93 hok94

def hc90 : HCert := HCert.splitP 4 316 hc91 hc92
theorem hok90 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨316, none, 1, none⟩, ⟨192, none, 1, none⟩] hc90 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨316, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 316 hc91 hc92 (by decide) hok91 hok92

def hc88 : HCert := HCert.splitP 4 315 hc89 hc90
theorem hok88 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨313, none, 1, none⟩, ⟨192, none, 1, none⟩] hc88 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨313, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 315 hc89 hc90 (by decide) hok89 hok90

def hc86 : HCert := HCert.splitP 4 312 hc87 hc88
theorem hok86 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨312, none, 1, none⟩, ⟨192, none, 1, none⟩] hc86 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨312, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 312 hc87 hc88 (by decide) hok87 hok88

def hc84 : HCert := HCert.splitP 4 311 hc85 hc86
theorem hok84 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨311, none, 1, none⟩, ⟨192, none, 1, none⟩] hc84 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨311, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 311 hc85 hc86 (by decide) hok85 hok86

def hc82 : HCert := HCert.splitP 4 310 hc83 hc84
theorem hok82 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨310, none, 1, none⟩, ⟨192, none, 1, none⟩] hc82 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨310, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 310 hc83 hc84 (by decide) hok83 hok84

def hc80 : HCert := HCert.splitP 4 309 hc81 hc82
theorem hok80 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨307, none, 1, none⟩, ⟨192, none, 1, none⟩] hc80 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨307, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 309 hc81 hc82 (by decide) hok81 hok82

def hc78 : HCert := HCert.splitP 4 306 hc79 hc80
theorem hok78 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨306, none, 1, none⟩, ⟨192, none, 1, none⟩] hc78 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨306, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 306 hc79 hc80 (by decide) hok79 hok80

def hc76 : HCert := HCert.splitP 4 305 hc77 hc78
theorem hok76 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨293, none, 1, none⟩, ⟨192, none, 1, none⟩] hc76 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨293, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 305 hc77 hc78 (by decide) hok77 hok78

def hc74 : HCert := HCert.splitP 4 292 hc75 hc76
theorem hok74 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨292, none, 1, none⟩, ⟨192, none, 1, none⟩] hc74 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨292, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 292 hc75 hc76 (by decide) hok75 hok76

def hc72 : HCert := HCert.splitP 4 291 hc73 hc74
theorem hok72 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨283, none, 1, none⟩, ⟨192, none, 1, none⟩] hc72 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨283, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 291 hc73 hc74 (by decide) hok73 hok74

def hc70 : HCert := HCert.splitP 4 282 hc71 hc72
theorem hok70 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨282, none, 1, none⟩, ⟨192, none, 1, none⟩] hc70 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨282, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 282 hc71 hc72 (by decide) hok71 hok72

def hc68 : HCert := HCert.splitP 4 281 hc69 hc70
theorem hok68 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨281, none, 1, none⟩, ⟨192, none, 1, none⟩] hc68 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨281, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 281 hc69 hc70 (by decide) hok69 hok70

def hc66 : HCert := HCert.splitP 4 280 hc67 hc68
theorem hok66 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨280, none, 1, none⟩, ⟨192, none, 1, none⟩] hc66 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨280, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 280 hc67 hc68 (by decide) hok67 hok68

def hc64 : HCert := HCert.splitP 4 279 hc65 hc66
theorem hok64 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨277, none, 1, none⟩, ⟨192, none, 1, none⟩] hc64 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨277, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 279 hc65 hc66 (by decide) hok65 hok66

def hc62 : HCert := HCert.splitP 4 276 hc63 hc64
theorem hok62 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨276, none, 1, none⟩, ⟨192, none, 1, none⟩] hc62 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨276, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 276 hc63 hc64 (by decide) hok63 hok64

def hc60 : HCert := HCert.splitP 4 275 hc61 hc62
theorem hok60 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨271, none, 1, none⟩, ⟨192, none, 1, none⟩] hc60 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨271, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 275 hc61 hc62 (by decide) hok61 hok62

def hc58 : HCert := HCert.splitP 4 270 hc59 hc60
theorem hok58 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨270, none, 1, none⟩, ⟨192, none, 1, none⟩] hc58 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨270, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 270 hc59 hc60 (by decide) hok59 hok60

def hc56 : HCert := HCert.splitP 4 269 hc57 hc58
theorem hok56 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨269, none, 1, none⟩, ⟨192, none, 1, none⟩] hc56 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨269, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 269 hc57 hc58 (by decide) hok57 hok58

def hc54 : HCert := HCert.splitP 4 268 hc55 hc56
theorem hok54 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨268, none, 1, none⟩, ⟨192, none, 1, none⟩] hc54 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨268, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 268 hc55 hc56 (by decide) hok55 hok56

def hc52 : HCert := HCert.splitP 4 267 hc53 hc54
theorem hok52 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨263, none, 1, none⟩, ⟨192, none, 1, none⟩] hc52 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨263, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 267 hc53 hc54 (by decide) hok53 hok54

def hc50 : HCert := HCert.splitP 4 262 hc51 hc52
theorem hok50 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨262, none, 1, none⟩, ⟨192, none, 1, none⟩] hc50 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨262, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 262 hc51 hc52 (by decide) hok51 hok52

def hc48 : HCert := HCert.splitP 4 261 hc49 hc50
theorem hok48 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨257, none, 1, none⟩, ⟨192, none, 1, none⟩] hc48 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨257, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 261 hc49 hc50 (by decide) hok49 hok50

def hc46 : HCert := HCert.splitP 4 256 hc47 hc48
theorem hok46 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨256, none, 1, none⟩, ⟨192, none, 1, none⟩] hc46 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨256, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 256 hc47 hc48 (by decide) hok47 hok48

def hc44 : HCert := HCert.splitP 4 255 hc45 hc46
theorem hok44 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨251, none, 1, none⟩, ⟨192, none, 1, none⟩] hc44 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨251, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 255 hc45 hc46 (by decide) hok45 hok46

def hc42 : HCert := HCert.splitP 4 250 hc43 hc44
theorem hok42 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨250, none, 1, none⟩, ⟨192, none, 1, none⟩] hc42 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨250, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 250 hc43 hc44 (by decide) hok43 hok44

def hc40 : HCert := HCert.splitP 4 249 hc41 hc42
theorem hok40 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨241, none, 1, none⟩, ⟨192, none, 1, none⟩] hc40 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨241, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 249 hc41 hc42 (by decide) hok41 hok42

def hc38 : HCert := HCert.splitP 4 240 hc39 hc40
theorem hok38 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨240, none, 1, none⟩, ⟨192, none, 1, none⟩] hc38 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨240, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 240 hc39 hc40 (by decide) hok39 hok40

def hc36 : HCert := HCert.splitP 4 239 hc37 hc38
theorem hok36 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨239, none, 1, none⟩, ⟨192, none, 1, none⟩] hc36 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨239, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 239 hc37 hc38 (by decide) hok37 hok38

def hc34 : HCert := HCert.splitP 4 238 hc35 hc36
theorem hok34 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨238, none, 1, none⟩, ⟨192, none, 1, none⟩] hc34 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨238, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 238 hc35 hc36 (by decide) hok35 hok36

def hc32 : HCert := HCert.splitP 4 237 hc33 hc34
theorem hok32 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨233, none, 1, none⟩, ⟨192, none, 1, none⟩] hc32 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨233, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 237 hc33 hc34 (by decide) hok33 hok34

def hc30 : HCert := HCert.splitP 4 232 hc31 hc32
theorem hok30 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨232, none, 1, none⟩, ⟨192, none, 1, none⟩] hc30 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨232, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 232 hc31 hc32 (by decide) hok31 hok32

def hc28 : HCert := HCert.splitP 4 231 hc29 hc30
theorem hok28 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨229, none, 1, none⟩, ⟨192, none, 1, none⟩] hc28 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨229, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 231 hc29 hc30 (by decide) hok29 hok30

def hc26 : HCert := HCert.splitP 4 228 hc27 hc28
theorem hok26 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨228, none, 1, none⟩, ⟨192, none, 1, none⟩] hc26 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨228, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 228 hc27 hc28 (by decide) hok27 hok28

def hc24 : HCert := HCert.splitP 4 227 hc25 hc26
theorem hok24 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨227, none, 1, none⟩, ⟨192, none, 1, none⟩] hc24 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨227, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 227 hc25 hc26 (by decide) hok25 hok26

def hc22 : HCert := HCert.splitP 4 226 hc23 hc24
theorem hok22 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨226, none, 1, none⟩, ⟨192, none, 1, none⟩] hc22 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨226, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 226 hc23 hc24 (by decide) hok23 hok24

def hc20 : HCert := HCert.splitP 4 225 hc21 hc22
theorem hok20 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨223, none, 1, none⟩, ⟨192, none, 1, none⟩] hc20 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨223, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 225 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 4 222 hc19 hc20
theorem hok18 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨222, none, 1, none⟩, ⟨192, none, 1, none⟩] hc18 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨222, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 222 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 4 221 hc17 hc18
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨211, none, 1, none⟩, ⟨192, none, 1, none⟩] hc16 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨211, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 221 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 4 210 hc15 hc16
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨210, none, 1, none⟩, ⟨192, none, 1, none⟩] hc14 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨210, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 210 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 4 209 hc13 hc14
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨199, none, 1, none⟩, ⟨192, none, 1, none⟩] hc12 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨199, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 209 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 4 198 hc11 hc12
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨198, none, 1, none⟩, ⟨192, none, 1, none⟩] hc10 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨198, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 198 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 4 197 hc9 hc10
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨197, none, 1, none⟩, ⟨192, none, 1, none⟩] hc8 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨197, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 197 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 4 196 hc7 hc8
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨196, none, 1, none⟩, ⟨192, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨196, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 196 hc7 hc8 (by decide) hok7 hok8

def hc4 : HCert := HCert.splitP 4 195 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨193, none, 1, none⟩, ⟨192, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨193, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 195 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 4 192 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, none, 1, none⟩, ⟨192, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨192, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 192 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 4 191 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨191, none, 1, none⟩, ⟨192, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨191, none, 1, none⟩, ⟨192, none, 1, none⟩] 4 191 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨191, none, 1, none⟩, ⟨192, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R37Box

#print axioms LibAOmega6Q5R37Box.cert_ok

#print axioms LibAOmega6Q5R37Box.hok1
#print axioms LibAOmega6Q5R37Box.hok3
#print axioms LibAOmega6Q5R37Box.hok5
#print axioms LibAOmega6Q5R37Box.hok7
#print axioms LibAOmega6Q5R37Box.hok9
#print axioms LibAOmega6Q5R37Box.hok11
#print axioms LibAOmega6Q5R37Box.hok13
#print axioms LibAOmega6Q5R37Box.hok15
#print axioms LibAOmega6Q5R37Box.hok17
#print axioms LibAOmega6Q5R37Box.hok19
#print axioms LibAOmega6Q5R37Box.hok21
#print axioms LibAOmega6Q5R37Box.hok23
#print axioms LibAOmega6Q5R37Box.hok25
#print axioms LibAOmega6Q5R37Box.hok27
#print axioms LibAOmega6Q5R37Box.hok29
#print axioms LibAOmega6Q5R37Box.hok31
#print axioms LibAOmega6Q5R37Box.hok33
#print axioms LibAOmega6Q5R37Box.hok35
#print axioms LibAOmega6Q5R37Box.hok37
#print axioms LibAOmega6Q5R37Box.hok39
#print axioms LibAOmega6Q5R37Box.hok41
#print axioms LibAOmega6Q5R37Box.hok43
#print axioms LibAOmega6Q5R37Box.hok45
#print axioms LibAOmega6Q5R37Box.hok47
#print axioms LibAOmega6Q5R37Box.hok49
#print axioms LibAOmega6Q5R37Box.hok51
#print axioms LibAOmega6Q5R37Box.hok53
#print axioms LibAOmega6Q5R37Box.hok55
#print axioms LibAOmega6Q5R37Box.hok57
#print axioms LibAOmega6Q5R37Box.hok59
#print axioms LibAOmega6Q5R37Box.hok61
#print axioms LibAOmega6Q5R37Box.hok63
#print axioms LibAOmega6Q5R37Box.hok65
#print axioms LibAOmega6Q5R37Box.hok67
#print axioms LibAOmega6Q5R37Box.hok69
#print axioms LibAOmega6Q5R37Box.hok71
#print axioms LibAOmega6Q5R37Box.hok73
#print axioms LibAOmega6Q5R37Box.hok75
#print axioms LibAOmega6Q5R37Box.hok77
#print axioms LibAOmega6Q5R37Box.hok79
#print axioms LibAOmega6Q5R37Box.hok81
#print axioms LibAOmega6Q5R37Box.hok83
#print axioms LibAOmega6Q5R37Box.hok85
#print axioms LibAOmega6Q5R37Box.hok87
#print axioms LibAOmega6Q5R37Box.hok89
#print axioms LibAOmega6Q5R37Box.hok91
#print axioms LibAOmega6Q5R37Box.hok93
#print axioms LibAOmega6Q5R37Box.hok95
#print axioms LibAOmega6Q5R37Box.hok97
#print axioms LibAOmega6Q5R37Box.hok99
#print axioms LibAOmega6Q5R37Box.hok101
#print axioms LibAOmega6Q5R37Box.hok103
#print axioms LibAOmega6Q5R37Box.hok105
#print axioms LibAOmega6Q5R37Box.hok107
#print axioms LibAOmega6Q5R37Box.hok109
#print axioms LibAOmega6Q5R37Box.hok111
#print axioms LibAOmega6Q5R37Box.hok113
#print axioms LibAOmega6Q5R37Box.hok115
#print axioms LibAOmega6Q5R37Box.hok117
#print axioms LibAOmega6Q5R37Box.hok119
#print axioms LibAOmega6Q5R37Box.hok121
#print axioms LibAOmega6Q5R37Box.hok123
#print axioms LibAOmega6Q5R37Box.hok125
#print axioms LibAOmega6Q5R37Box.hok127
#print axioms LibAOmega6Q5R37Box.hok129
#print axioms LibAOmega6Q5R37Box.hok131
#print axioms LibAOmega6Q5R37Box.hok133
#print axioms LibAOmega6Q5R37Box.hok135
#print axioms LibAOmega6Q5R37Box.hok137
#print axioms LibAOmega6Q5R37Box.hok139
#print axioms LibAOmega6Q5R37Box.hok141
#print axioms LibAOmega6Q5R37Box.hok143
#print axioms LibAOmega6Q5R37Box.hok145
#print axioms LibAOmega6Q5R37Box.hok147
#print axioms LibAOmega6Q5R37Box.hok149
#print axioms LibAOmega6Q5R37Box.hok151
#print axioms LibAOmega6Q5R37Box.hok153
#print axioms LibAOmega6Q5R37Box.hok155
#print axioms LibAOmega6Q5R37Box.hok157
#print axioms LibAOmega6Q5R37Box.hok159
#print axioms LibAOmega6Q5R37Box.hok161
#print axioms LibAOmega6Q5R37Box.hok163
#print axioms LibAOmega6Q5R37Box.hok165
#print axioms LibAOmega6Q5R37Box.hok167
#print axioms LibAOmega6Q5R37Box.hok169
#print axioms LibAOmega6Q5R37Box.hok171
#print axioms LibAOmega6Q5R37Box.hok173
#print axioms LibAOmega6Q5R37Box.hok175
#print axioms LibAOmega6Q5R37Box.hok177
#print axioms LibAOmega6Q5R37Box.hok179
#print axioms LibAOmega6Q5R37Box.hok181
#print axioms LibAOmega6Q5R37Box.hok186
#print axioms LibAOmega6Q5R37Box.hok191
#print axioms LibAOmega6Q5R37Box.hok196
#print axioms LibAOmega6Q5R37Box.hok200
#print axioms LibAOmega6Q5R37Box.hok202
#print axioms LibAOmega6Q5R37Box.hok204
#print axioms LibAOmega6Q5R37Box.hok206
#print axioms LibAOmega6Q5R37Box.hok208
#print axioms LibAOmega6Q5R37Box.hok211
#print axioms LibAOmega6Q5R37Box.hok213
#print axioms LibAOmega6Q5R37Box.hok215
#print axioms LibAOmega6Q5R37Box.hok217
#print axioms LibAOmega6Q5R37Box.hok219
#print axioms LibAOmega6Q5R37Box.hok221
#print axioms LibAOmega6Q5R37Box.hok223
#print axioms LibAOmega6Q5R37Box.hok225
#print axioms LibAOmega6Q5R37Box.hok227
#print axioms LibAOmega6Q5R37Box.hok229
#print axioms LibAOmega6Q5R37Box.hok231
#print axioms LibAOmega6Q5R37Box.hok233
#print axioms LibAOmega6Q5R37Box.hok235
#print axioms LibAOmega6Q5R37Box.hok238
#print axioms LibAOmega6Q5R37Box.hok240
#print axioms LibAOmega6Q5R37Box.hok242
#print axioms LibAOmega6Q5R37Box.hok244
#print axioms LibAOmega6Q5R37Box.hok246
#print axioms LibAOmega6Q5R37Box.hok248
#print axioms LibAOmega6Q5R37Box.hok250
#print axioms LibAOmega6Q5R37Box.hok252
#print axioms LibAOmega6Q5R37Box.hok254
#print axioms LibAOmega6Q5R37Box.hok256
#print axioms LibAOmega6Q5R37Box.hok258
#print axioms LibAOmega6Q5R37Box.hok260
#print axioms LibAOmega6Q5R37Box.hok262
#print axioms LibAOmega6Q5R37Box.hok264
#print axioms LibAOmega6Q5R37Box.hok266
#print axioms LibAOmega6Q5R37Box.hok272
#print axioms LibAOmega6Q5R37Box.hok273
#print axioms LibAOmega6Q5R37Box.hok274
#print axioms LibAOmega6Q5R37Box.hok275
#print axioms LibAOmega6Q5R37Box.hok276
#print axioms LibAOmega6Q5R37Box.hok277
#print axioms LibAOmega6Q5R37Box.hok279
#print axioms LibAOmega6Q5R37Box.hok281
#print axioms LibAOmega6Q5R37Box.hok283
#print axioms LibAOmega6Q5R37Box.hok285
#print axioms LibAOmega6Q5R37Box.hok287
#print axioms LibAOmega6Q5R37Box.hok289
#print axioms LibAOmega6Q5R37Box.hok291
#print axioms LibAOmega6Q5R37Box.hok293
#print axioms LibAOmega6Q5R37Box.hok295
#print axioms LibAOmega6Q5R37Box.hok297
#print axioms LibAOmega6Q5R37Box.hok299
#print axioms LibAOmega6Q5R37Box.hok301
#print axioms LibAOmega6Q5R37Box.hok303
#print axioms LibAOmega6Q5R37Box.hok305
#print axioms LibAOmega6Q5R37Box.hok307
#print axioms LibAOmega6Q5R37Box.hok309
#print axioms LibAOmega6Q5R37Box.hok311
#print axioms LibAOmega6Q5R37Box.hok313
#print axioms LibAOmega6Q5R37Box.hok319
#print axioms LibAOmega6Q5R37Box.hok320
#print axioms LibAOmega6Q5R37Box.hok321
#print axioms LibAOmega6Q5R37Box.hok322
#print axioms LibAOmega6Q5R37Box.hok323
#print axioms LibAOmega6Q5R37Box.hok324
#print axioms LibAOmega6Q5R37Box.hok325
#print axioms LibAOmega6Q5R37Box.hok327
#print axioms LibAOmega6Q5R37Box.hok329
#print axioms LibAOmega6Q5R37Box.hok331
#print axioms LibAOmega6Q5R37Box.hok333
#print axioms LibAOmega6Q5R37Box.hok335
#print axioms LibAOmega6Q5R37Box.hok337
#print axioms LibAOmega6Q5R37Box.hok339
#print axioms LibAOmega6Q5R37Box.hok341
#print axioms LibAOmega6Q5R37Box.hok343
#print axioms LibAOmega6Q5R37Box.hok345
#print axioms LibAOmega6Q5R37Box.hok347
#print axioms LibAOmega6Q5R37Box.hok349
#print axioms LibAOmega6Q5R37Box.hok351
#print axioms LibAOmega6Q5R37Box.hok353
#print axioms LibAOmega6Q5R37Box.hok355
#print axioms LibAOmega6Q5R37Box.hok357
#print axioms LibAOmega6Q5R37Box.hok359
#print axioms LibAOmega6Q5R37Box.hok361
#print axioms LibAOmega6Q5R37Box.hok363
#print axioms LibAOmega6Q5R37Box.hok365
#print axioms LibAOmega6Q5R37Box.hok367
#print axioms LibAOmega6Q5R37Box.hok369
#print axioms LibAOmega6Q5R37Box.hok371
#print axioms LibAOmega6Q5R37Box.hok373
#print axioms LibAOmega6Q5R37Box.hok375
#print axioms LibAOmega6Q5R37Box.hok377
#print axioms LibAOmega6Q5R37Box.hok379
#print axioms LibAOmega6Q5R37Box.hok381
#print axioms LibAOmega6Q5R37Box.hok383
#print axioms LibAOmega6Q5R37Box.hok385
#print axioms LibAOmega6Q5R37Box.hok387
#print axioms LibAOmega6Q5R37Box.hok389
#print axioms LibAOmega6Q5R37Box.hok391
#print axioms LibAOmega6Q5R37Box.hok393
#print axioms LibAOmega6Q5R37Box.hok395
#print axioms LibAOmega6Q5R37Box.hok397
#print axioms LibAOmega6Q5R37Box.hok399
#print axioms LibAOmega6Q5R37Box.hok401
#print axioms LibAOmega6Q5R37Box.hok403
#print axioms LibAOmega6Q5R37Box.hok405
#print axioms LibAOmega6Q5R37Box.hok407
#print axioms LibAOmega6Q5R37Box.hok409
#print axioms LibAOmega6Q5R37Box.hok411
#print axioms LibAOmega6Q5R37Box.hok413
#print axioms LibAOmega6Q5R37Box.hok415
#print axioms LibAOmega6Q5R37Box.hok417
#print axioms LibAOmega6Q5R37Box.hok418
#print axioms LibAOmega6Q5R37Box.hok184
#print axioms LibAOmega6Q5R37Box.hok189
#print axioms LibAOmega6Q5R37Box.hok194
#print axioms LibAOmega6Q5R37Box.hok183
#print axioms LibAOmega6Q5R37Box.hok188
#print axioms LibAOmega6Q5R37Box.hok193
#print axioms LibAOmega6Q5R37Box.hok271
#print axioms LibAOmega6Q5R37Box.hok270
#print axioms LibAOmega6Q5R37Box.hok269
#print axioms LibAOmega6Q5R37Box.hok268
#print axioms LibAOmega6Q5R37Box.hok267
#print axioms LibAOmega6Q5R37Box.hok265
#print axioms LibAOmega6Q5R37Box.hok263
#print axioms LibAOmega6Q5R37Box.hok261
#print axioms LibAOmega6Q5R37Box.hok259
#print axioms LibAOmega6Q5R37Box.hok257
#print axioms LibAOmega6Q5R37Box.hok255
#print axioms LibAOmega6Q5R37Box.hok253
#print axioms LibAOmega6Q5R37Box.hok251
#print axioms LibAOmega6Q5R37Box.hok249
#print axioms LibAOmega6Q5R37Box.hok247
#print axioms LibAOmega6Q5R37Box.hok245
#print axioms LibAOmega6Q5R37Box.hok243
#print axioms LibAOmega6Q5R37Box.hok241
#print axioms LibAOmega6Q5R37Box.hok239
#print axioms LibAOmega6Q5R37Box.hok237
#print axioms LibAOmega6Q5R37Box.hok318
#print axioms LibAOmega6Q5R37Box.hok317
#print axioms LibAOmega6Q5R37Box.hok316
#print axioms LibAOmega6Q5R37Box.hok315
#print axioms LibAOmega6Q5R37Box.hok314
#print axioms LibAOmega6Q5R37Box.hok312
#print axioms LibAOmega6Q5R37Box.hok310
#print axioms LibAOmega6Q5R37Box.hok308
#print axioms LibAOmega6Q5R37Box.hok306
#print axioms LibAOmega6Q5R37Box.hok304
#print axioms LibAOmega6Q5R37Box.hok302
#print axioms LibAOmega6Q5R37Box.hok300
#print axioms LibAOmega6Q5R37Box.hok298
#print axioms LibAOmega6Q5R37Box.hok296
#print axioms LibAOmega6Q5R37Box.hok294
#print axioms LibAOmega6Q5R37Box.hok292
#print axioms LibAOmega6Q5R37Box.hok290
#print axioms LibAOmega6Q5R37Box.hok288
#print axioms LibAOmega6Q5R37Box.hok286
#print axioms LibAOmega6Q5R37Box.hok284
#print axioms LibAOmega6Q5R37Box.hok282
#print axioms LibAOmega6Q5R37Box.hok280
#print axioms LibAOmega6Q5R37Box.hok278
#print axioms LibAOmega6Q5R37Box.hok236
#print axioms LibAOmega6Q5R37Box.hok234
#print axioms LibAOmega6Q5R37Box.hok232
#print axioms LibAOmega6Q5R37Box.hok230
#print axioms LibAOmega6Q5R37Box.hok228
#print axioms LibAOmega6Q5R37Box.hok226
#print axioms LibAOmega6Q5R37Box.hok224
#print axioms LibAOmega6Q5R37Box.hok222
#print axioms LibAOmega6Q5R37Box.hok220
#print axioms LibAOmega6Q5R37Box.hok218
#print axioms LibAOmega6Q5R37Box.hok216
#print axioms LibAOmega6Q5R37Box.hok214
#print axioms LibAOmega6Q5R37Box.hok212
#print axioms LibAOmega6Q5R37Box.hok210
#print axioms LibAOmega6Q5R37Box.hok209
#print axioms LibAOmega6Q5R37Box.hok207
#print axioms LibAOmega6Q5R37Box.hok205
#print axioms LibAOmega6Q5R37Box.hok203
#print axioms LibAOmega6Q5R37Box.hok201
#print axioms LibAOmega6Q5R37Box.hok199
#print axioms LibAOmega6Q5R37Box.hok198
#print axioms LibAOmega6Q5R37Box.hok416
#print axioms LibAOmega6Q5R37Box.hok414
#print axioms LibAOmega6Q5R37Box.hok412
#print axioms LibAOmega6Q5R37Box.hok410
#print axioms LibAOmega6Q5R37Box.hok408
#print axioms LibAOmega6Q5R37Box.hok406
#print axioms LibAOmega6Q5R37Box.hok404
#print axioms LibAOmega6Q5R37Box.hok402
#print axioms LibAOmega6Q5R37Box.hok400
#print axioms LibAOmega6Q5R37Box.hok398
#print axioms LibAOmega6Q5R37Box.hok396
#print axioms LibAOmega6Q5R37Box.hok394
#print axioms LibAOmega6Q5R37Box.hok392
#print axioms LibAOmega6Q5R37Box.hok390
#print axioms LibAOmega6Q5R37Box.hok388
#print axioms LibAOmega6Q5R37Box.hok386
#print axioms LibAOmega6Q5R37Box.hok384
#print axioms LibAOmega6Q5R37Box.hok382
#print axioms LibAOmega6Q5R37Box.hok380
#print axioms LibAOmega6Q5R37Box.hok378
#print axioms LibAOmega6Q5R37Box.hok376
#print axioms LibAOmega6Q5R37Box.hok374
#print axioms LibAOmega6Q5R37Box.hok372
#print axioms LibAOmega6Q5R37Box.hok370
#print axioms LibAOmega6Q5R37Box.hok368
#print axioms LibAOmega6Q5R37Box.hok366
#print axioms LibAOmega6Q5R37Box.hok364
#print axioms LibAOmega6Q5R37Box.hok362
#print axioms LibAOmega6Q5R37Box.hok360
#print axioms LibAOmega6Q5R37Box.hok358
#print axioms LibAOmega6Q5R37Box.hok356
#print axioms LibAOmega6Q5R37Box.hok354
#print axioms LibAOmega6Q5R37Box.hok352
#print axioms LibAOmega6Q5R37Box.hok350
#print axioms LibAOmega6Q5R37Box.hok348
#print axioms LibAOmega6Q5R37Box.hok346
#print axioms LibAOmega6Q5R37Box.hok344
#print axioms LibAOmega6Q5R37Box.hok342
#print axioms LibAOmega6Q5R37Box.hok340
#print axioms LibAOmega6Q5R37Box.hok338
#print axioms LibAOmega6Q5R37Box.hok336
#print axioms LibAOmega6Q5R37Box.hok334
#print axioms LibAOmega6Q5R37Box.hok332
#print axioms LibAOmega6Q5R37Box.hok330
#print axioms LibAOmega6Q5R37Box.hok328
#print axioms LibAOmega6Q5R37Box.hok326
#print axioms LibAOmega6Q5R37Box.hok197
#print axioms LibAOmega6Q5R37Box.hok195
#print axioms LibAOmega6Q5R37Box.hok192
#print axioms LibAOmega6Q5R37Box.hok190
#print axioms LibAOmega6Q5R37Box.hok187
#print axioms LibAOmega6Q5R37Box.hok185
#print axioms LibAOmega6Q5R37Box.hok182
#print axioms LibAOmega6Q5R37Box.hok180
#print axioms LibAOmega6Q5R37Box.hok178
#print axioms LibAOmega6Q5R37Box.hok176
#print axioms LibAOmega6Q5R37Box.hok174
#print axioms LibAOmega6Q5R37Box.hok172
#print axioms LibAOmega6Q5R37Box.hok170
#print axioms LibAOmega6Q5R37Box.hok168
#print axioms LibAOmega6Q5R37Box.hok166
#print axioms LibAOmega6Q5R37Box.hok164
#print axioms LibAOmega6Q5R37Box.hok162
#print axioms LibAOmega6Q5R37Box.hok160
#print axioms LibAOmega6Q5R37Box.hok158
#print axioms LibAOmega6Q5R37Box.hok156
#print axioms LibAOmega6Q5R37Box.hok154
#print axioms LibAOmega6Q5R37Box.hok152
#print axioms LibAOmega6Q5R37Box.hok150
#print axioms LibAOmega6Q5R37Box.hok148
#print axioms LibAOmega6Q5R37Box.hok146
#print axioms LibAOmega6Q5R37Box.hok144
#print axioms LibAOmega6Q5R37Box.hok142
#print axioms LibAOmega6Q5R37Box.hok140
#print axioms LibAOmega6Q5R37Box.hok138
#print axioms LibAOmega6Q5R37Box.hok136
#print axioms LibAOmega6Q5R37Box.hok134
#print axioms LibAOmega6Q5R37Box.hok132
#print axioms LibAOmega6Q5R37Box.hok130
#print axioms LibAOmega6Q5R37Box.hok128
#print axioms LibAOmega6Q5R37Box.hok126
#print axioms LibAOmega6Q5R37Box.hok124
#print axioms LibAOmega6Q5R37Box.hok122
#print axioms LibAOmega6Q5R37Box.hok120
#print axioms LibAOmega6Q5R37Box.hok118
#print axioms LibAOmega6Q5R37Box.hok116
#print axioms LibAOmega6Q5R37Box.hok114
#print axioms LibAOmega6Q5R37Box.hok112
#print axioms LibAOmega6Q5R37Box.hok110
#print axioms LibAOmega6Q5R37Box.hok108
#print axioms LibAOmega6Q5R37Box.hok106
#print axioms LibAOmega6Q5R37Box.hok104
#print axioms LibAOmega6Q5R37Box.hok102
#print axioms LibAOmega6Q5R37Box.hok100
#print axioms LibAOmega6Q5R37Box.hok98
#print axioms LibAOmega6Q5R37Box.hok96
#print axioms LibAOmega6Q5R37Box.hok94
#print axioms LibAOmega6Q5R37Box.hok92
#print axioms LibAOmega6Q5R37Box.hok90
#print axioms LibAOmega6Q5R37Box.hok88
#print axioms LibAOmega6Q5R37Box.hok86
#print axioms LibAOmega6Q5R37Box.hok84
#print axioms LibAOmega6Q5R37Box.hok82
#print axioms LibAOmega6Q5R37Box.hok80
#print axioms LibAOmega6Q5R37Box.hok78
#print axioms LibAOmega6Q5R37Box.hok76
#print axioms LibAOmega6Q5R37Box.hok74
#print axioms LibAOmega6Q5R37Box.hok72
#print axioms LibAOmega6Q5R37Box.hok70
#print axioms LibAOmega6Q5R37Box.hok68
#print axioms LibAOmega6Q5R37Box.hok66
#print axioms LibAOmega6Q5R37Box.hok64
#print axioms LibAOmega6Q5R37Box.hok62
#print axioms LibAOmega6Q5R37Box.hok60
#print axioms LibAOmega6Q5R37Box.hok58
#print axioms LibAOmega6Q5R37Box.hok56
#print axioms LibAOmega6Q5R37Box.hok54
#print axioms LibAOmega6Q5R37Box.hok52
#print axioms LibAOmega6Q5R37Box.hok50
#print axioms LibAOmega6Q5R37Box.hok48
#print axioms LibAOmega6Q5R37Box.hok46
#print axioms LibAOmega6Q5R37Box.hok44
#print axioms LibAOmega6Q5R37Box.hok42
#print axioms LibAOmega6Q5R37Box.hok40
#print axioms LibAOmega6Q5R37Box.hok38
#print axioms LibAOmega6Q5R37Box.hok36
#print axioms LibAOmega6Q5R37Box.hok34
#print axioms LibAOmega6Q5R37Box.hok32
#print axioms LibAOmega6Q5R37Box.hok30
#print axioms LibAOmega6Q5R37Box.hok28
#print axioms LibAOmega6Q5R37Box.hok26
#print axioms LibAOmega6Q5R37Box.hok24
#print axioms LibAOmega6Q5R37Box.hok22
#print axioms LibAOmega6Q5R37Box.hok20
#print axioms LibAOmega6Q5R37Box.hok18
#print axioms LibAOmega6Q5R37Box.hok16
#print axioms LibAOmega6Q5R37Box.hok14
#print axioms LibAOmega6Q5R37Box.hok12
#print axioms LibAOmega6Q5R37Box.hok10
#print axioms LibAOmega6Q5R37Box.hok8
#print axioms LibAOmega6Q5R37Box.hok6
#print axioms LibAOmega6Q5R37Box.hok4
#print axioms LibAOmega6Q5R37Box.hok2
#print axioms LibAOmega6Q5R37Box.hok0
