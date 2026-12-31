/-
  lib/AOmega6Q5R08Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R08 above the chunks (167 inner nodes, 1 holes, 165 chunks in 10 modules, 183392 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R08C00
import lib.AOmega6Q5R08C01
import lib.AOmega6Q5R08C02
import lib.AOmega6Q5R08C03
import lib.AOmega6Q5R08C04
import lib.AOmega6Q5R08C05
import lib.AOmega6Q5R08C06
import lib.AOmega6Q5R08C07
import lib.AOmega6Q5R08C08
import lib.AOmega6Q5R08C09

set_option maxRecDepth 100000

namespace LibAOmega6Q5R08Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R08C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨137, (some 137), 1, none⟩, ⟨138, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R08C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R08C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨138, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R08C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R08C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨139, (some 147), 1, none⟩, ⟨138, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R08C00.ok5

def hc7 : HCert := HCert.base LibAOmega6Q5R08C00.c7
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨138, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q5R08C00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q5R08C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨149, (some 149), 1, none⟩, ⟨138, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R08C00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q5R08C00.c11
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨138, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5R08C00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5R08C00.c13
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨151, (some 155), 1, none⟩, ⟨138, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5R08C00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q5R08C00.c15
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨138, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q5R08C00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q5R08C00.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨157, (some 161), 1, none⟩, ⟨138, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R08C00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q5R08C00.c19
theorem hok19 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨138, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q5R08C00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q5R08C00.c21
theorem hok21 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨163, (some 165), 1, none⟩, ⟨138, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q5R08C00.ok21

def hc23 : HCert := HCert.base LibAOmega6Q5R08C00.c23
theorem hok23 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨138, none, 1, none⟩] hc23 = true := base_okH LibAOmega6Q5R08C00.ok23

def hc25 : HCert := HCert.base LibAOmega6Q5R08C00.c25
theorem hok25 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨167, (some 171), 1, none⟩, ⟨138, none, 1, none⟩] hc25 = true := base_okH LibAOmega6Q5R08C00.ok25

def hc27 : HCert := HCert.base LibAOmega6Q5R08C00.c27
theorem hok27 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨138, none, 1, none⟩] hc27 = true := base_okH LibAOmega6Q5R08C00.ok27

def hc29 : HCert := HCert.base LibAOmega6Q5R08C00.c29
theorem hok29 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨173, (some 177), 1, none⟩, ⟨138, none, 1, none⟩] hc29 = true := base_okH LibAOmega6Q5R08C00.ok29

def hc31 : HCert := HCert.base LibAOmega6Q5R08C00.c31
theorem hok31 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨138, none, 1, none⟩] hc31 = true := base_okH LibAOmega6Q5R08C00.ok31

def hc33 : HCert := HCert.base LibAOmega6Q5R08C00.c33
theorem hok33 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨179, (some 179), 1, none⟩, ⟨138, none, 1, none⟩] hc33 = true := base_okH LibAOmega6Q5R08C00.ok33

def hc35 : HCert := HCert.base LibAOmega6Q5R08C00.c35
theorem hok35 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨138, none, 1, none⟩] hc35 = true := base_okH LibAOmega6Q5R08C00.ok35

def hc37 : HCert := HCert.base LibAOmega6Q5R08C00.c37
theorem hok37 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨181, (some 189), 1, none⟩, ⟨138, none, 1, none⟩] hc37 = true := base_okH LibAOmega6Q5R08C00.ok37

def hc39 : HCert := HCert.base LibAOmega6Q5R08C00.c39
theorem hok39 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨138, none, 1, none⟩] hc39 = true := base_okH LibAOmega6Q5R08C00.ok39

def hc41 : HCert := HCert.base LibAOmega6Q5R08C00.c41
theorem hok41 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨138, none, 1, none⟩] hc41 = true := base_okH LibAOmega6Q5R08C00.ok41

def hc43 : HCert := HCert.base LibAOmega6Q5R08C00.c43
theorem hok43 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨138, none, 1, none⟩] hc43 = true := base_okH LibAOmega6Q5R08C00.ok43

def hc45 : HCert := HCert.base LibAOmega6Q5R08C00.c45
theorem hok45 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨138, none, 1, none⟩] hc45 = true := base_okH LibAOmega6Q5R08C00.ok45

def hc47 : HCert := HCert.base LibAOmega6Q5R08C00.c47
theorem hok47 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨138, none, 1, none⟩] hc47 = true := base_okH LibAOmega6Q5R08C00.ok47

def hc49 : HCert := HCert.base LibAOmega6Q5R08C00.c49
theorem hok49 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨197, (some 197), 1, none⟩, ⟨138, none, 1, none⟩] hc49 = true := base_okH LibAOmega6Q5R08C00.ok49

def hc51 : HCert := HCert.base LibAOmega6Q5R08C00.c51
theorem hok51 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨138, none, 1, none⟩] hc51 = true := base_okH LibAOmega6Q5R08C00.ok51

def hc53 : HCert := HCert.base LibAOmega6Q5R08C00.c53
theorem hok53 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨199, (some 209), 1, none⟩, ⟨138, none, 1, none⟩] hc53 = true := base_okH LibAOmega6Q5R08C00.ok53

def hc55 : HCert := HCert.base LibAOmega6Q5R08C00.c55
theorem hok55 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨210, (some 210), 1, none⟩, ⟨138, none, 1, none⟩] hc55 = true := base_okH LibAOmega6Q5R08C00.ok55

def hc57 : HCert := HCert.base LibAOmega6Q5R08C00.c57
theorem hok57 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨211, (some 221), 1, none⟩, ⟨138, none, 1, none⟩] hc57 = true := base_okH LibAOmega6Q5R08C00.ok57

def hc59 : HCert := HCert.base LibAOmega6Q5R08C00.c59
theorem hok59 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨222, (some 222), 1, none⟩, ⟨138, none, 1, none⟩] hc59 = true := base_okH LibAOmega6Q5R08C00.ok59

def hc61 : HCert := HCert.base LibAOmega6Q5R08C00.c61
theorem hok61 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨223, (some 225), 1, none⟩, ⟨138, none, 1, none⟩] hc61 = true := base_okH LibAOmega6Q5R08C00.ok61

def hc63 : HCert := HCert.base LibAOmega6Q5R08C00.c63
theorem hok63 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨138, none, 1, none⟩] hc63 = true := base_okH LibAOmega6Q5R08C00.ok63

def hc65 : HCert := HCert.base LibAOmega6Q5R08C00.c65
theorem hok65 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨227, (some 227), 1, none⟩, ⟨138, none, 1, none⟩] hc65 = true := base_okH LibAOmega6Q5R08C00.ok65

def hc67 : HCert := HCert.base LibAOmega6Q5R08C00.c67
theorem hok67 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨228, (some 228), 1, none⟩, ⟨138, none, 1, none⟩] hc67 = true := base_okH LibAOmega6Q5R08C00.ok67

def hc69 : HCert := HCert.base LibAOmega6Q5R08C00.c69
theorem hok69 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨229, (some 231), 1, none⟩, ⟨138, none, 1, none⟩] hc69 = true := base_okH LibAOmega6Q5R08C00.ok69

def hc71 : HCert := HCert.base LibAOmega6Q5R08C00.c71
theorem hok71 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨138, none, 1, none⟩] hc71 = true := base_okH LibAOmega6Q5R08C00.ok71

def hc73 : HCert := HCert.base LibAOmega6Q5R08C00.c73
theorem hok73 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨233, (some 237), 1, none⟩, ⟨138, none, 1, none⟩] hc73 = true := base_okH LibAOmega6Q5R08C00.ok73

def hc75 : HCert := HCert.base LibAOmega6Q5R08C00.c75
theorem hok75 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨138, none, 1, none⟩] hc75 = true := base_okH LibAOmega6Q5R08C00.ok75

def hc77 : HCert := HCert.base LibAOmega6Q5R08C00.c77
theorem hok77 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨239, (some 239), 1, none⟩, ⟨138, none, 1, none⟩] hc77 = true := base_okH LibAOmega6Q5R08C00.ok77

def hc79 : HCert := HCert.base LibAOmega6Q5R08C00.c79
theorem hok79 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨138, none, 1, none⟩] hc79 = true := base_okH LibAOmega6Q5R08C00.ok79

def hc81 : HCert := HCert.base LibAOmega6Q5R08C00.c81
theorem hok81 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨241, (some 249), 1, none⟩, ⟨138, none, 1, none⟩] hc81 = true := base_okH LibAOmega6Q5R08C00.ok81

def hc83 : HCert := HCert.base LibAOmega6Q5R08C00.c83
theorem hok83 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨138, none, 1, none⟩] hc83 = true := base_okH LibAOmega6Q5R08C00.ok83

def hc85 : HCert := HCert.base LibAOmega6Q5R08C00.c85
theorem hok85 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨251, (some 255), 1, none⟩, ⟨138, none, 1, none⟩] hc85 = true := base_okH LibAOmega6Q5R08C00.ok85

def hc87 : HCert := HCert.base LibAOmega6Q5R08C00.c87
theorem hok87 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨256, (some 256), 1, none⟩, ⟨138, none, 1, none⟩] hc87 = true := base_okH LibAOmega6Q5R08C00.ok87

def hc89 : HCert := HCert.base LibAOmega6Q5R08C00.c89
theorem hok89 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨257, (some 261), 1, none⟩, ⟨138, none, 1, none⟩] hc89 = true := base_okH LibAOmega6Q5R08C00.ok89

def hc91 : HCert := HCert.base LibAOmega6Q5R08C00.c91
theorem hok91 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨138, none, 1, none⟩] hc91 = true := base_okH LibAOmega6Q5R08C00.ok91

def hc93 : HCert := HCert.base LibAOmega6Q5R08C00.c93
theorem hok93 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨263, (some 267), 1, none⟩, ⟨138, none, 1, none⟩] hc93 = true := base_okH LibAOmega6Q5R08C00.ok93

def hc95 : HCert := HCert.base LibAOmega6Q5R08C00.c95
theorem hok95 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨138, none, 1, none⟩] hc95 = true := base_okH LibAOmega6Q5R08C00.ok95

def hc97 : HCert := HCert.base LibAOmega6Q5R08C00.c97
theorem hok97 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨269, (some 269), 1, none⟩, ⟨138, none, 1, none⟩] hc97 = true := base_okH LibAOmega6Q5R08C00.ok97

def hc99 : HCert := HCert.base LibAOmega6Q5R08C00.c99
theorem hok99 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨270, (some 270), 1, none⟩, ⟨138, none, 1, none⟩] hc99 = true := base_okH LibAOmega6Q5R08C00.ok99

def hc101 : HCert := HCert.base LibAOmega6Q5R08C00.c101
theorem hok101 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨271, (some 275), 1, none⟩, ⟨138, none, 1, none⟩] hc101 = true := base_okH LibAOmega6Q5R08C00.ok101

def hc103 : HCert := HCert.base LibAOmega6Q5R08C00.c103
theorem hok103 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨276, (some 276), 1, none⟩, ⟨138, none, 1, none⟩] hc103 = true := base_okH LibAOmega6Q5R08C00.ok103

def hc105 : HCert := HCert.base LibAOmega6Q5R08C00.c105
theorem hok105 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨277, (some 279), 1, none⟩, ⟨138, none, 1, none⟩] hc105 = true := base_okH LibAOmega6Q5R08C00.ok105

def hc107 : HCert := HCert.base LibAOmega6Q5R08C00.c107
theorem hok107 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨280, (some 280), 1, none⟩, ⟨138, none, 1, none⟩] hc107 = true := base_okH LibAOmega6Q5R08C00.ok107

def hc109 : HCert := HCert.base LibAOmega6Q5R08C00.c109
theorem hok109 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨281, (some 281), 1, none⟩, ⟨138, none, 1, none⟩] hc109 = true := base_okH LibAOmega6Q5R08C00.ok109

def hc111 : HCert := HCert.base LibAOmega6Q5R08C00.c111
theorem hok111 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨282, (some 282), 1, none⟩, ⟨138, none, 1, none⟩] hc111 = true := base_okH LibAOmega6Q5R08C00.ok111

def hc113 : HCert := HCert.base LibAOmega6Q5R08C00.c113
theorem hok113 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨283, (some 291), 1, none⟩, ⟨138, none, 1, none⟩] hc113 = true := base_okH LibAOmega6Q5R08C00.ok113

def hc115 : HCert := HCert.base LibAOmega6Q5R08C00.c115
theorem hok115 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨292, (some 292), 1, none⟩, ⟨138, none, 1, none⟩] hc115 = true := base_okH LibAOmega6Q5R08C00.ok115

def hc117 : HCert := HCert.base LibAOmega6Q5R08C00.c117
theorem hok117 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨293, (some 305), 1, none⟩, ⟨138, none, 1, none⟩] hc117 = true := base_okH LibAOmega6Q5R08C00.ok117

def hc119 : HCert := HCert.base LibAOmega6Q5R08C00.c119
theorem hok119 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨306, (some 306), 1, none⟩, ⟨138, none, 1, none⟩] hc119 = true := base_okH LibAOmega6Q5R08C00.ok119

def hc121 : HCert := HCert.base LibAOmega6Q5R08C00.c121
theorem hok121 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨307, (some 309), 1, none⟩, ⟨138, none, 1, none⟩] hc121 = true := base_okH LibAOmega6Q5R08C00.ok121

def hc123 : HCert := HCert.base LibAOmega6Q5R08C00.c123
theorem hok123 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨138, none, 1, none⟩] hc123 = true := base_okH LibAOmega6Q5R08C00.ok123

def hc125 : HCert := HCert.base LibAOmega6Q5R08C00.c125
theorem hok125 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨311, (some 311), 1, none⟩, ⟨138, none, 1, none⟩] hc125 = true := base_okH LibAOmega6Q5R08C00.ok125

def hc127 : HCert := HCert.base LibAOmega6Q5R08C00.c127
theorem hok127 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨138, none, 1, none⟩] hc127 = true := base_okH LibAOmega6Q5R08C00.ok127

def hc129 : HCert := HCert.base LibAOmega6Q5R08C00.c129
theorem hok129 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨313, (some 315), 1, none⟩, ⟨138, none, 1, none⟩] hc129 = true := base_okH LibAOmega6Q5R08C00.ok129

def hc131 : HCert := HCert.base LibAOmega6Q5R08C00.c131
theorem hok131 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨316, (some 316), 1, none⟩, ⟨138, none, 1, none⟩] hc131 = true := base_okH LibAOmega6Q5R08C00.ok131

def hc133 : HCert := HCert.base LibAOmega6Q5R08C00.c133
theorem hok133 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨317, (some 329), 1, none⟩, ⟨138, none, 1, none⟩] hc133 = true := base_okH LibAOmega6Q5R08C00.ok133

def hc135 : HCert := HCert.base LibAOmega6Q5R08C00.c135
theorem hok135 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨138, none, 1, none⟩] hc135 = true := base_okH LibAOmega6Q5R08C00.ok135

def hc137 : HCert := HCert.base LibAOmega6Q5R08C00.c137
theorem hok137 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨331, (some 335), 1, none⟩, ⟨138, none, 1, none⟩] hc137 = true := base_okH LibAOmega6Q5R08C00.ok137

def hc139 : HCert := HCert.base LibAOmega6Q5R08C00.c139
theorem hok139 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨336, (some 336), 1, none⟩, ⟨138, none, 1, none⟩] hc139 = true := base_okH LibAOmega6Q5R08C00.ok139

def hc141 : HCert := HCert.base LibAOmega6Q5R08C00.c141
theorem hok141 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨337, (some 345), 1, none⟩, ⟨138, none, 1, none⟩] hc141 = true := base_okH LibAOmega6Q5R08C00.ok141

def hc143 : HCert := HCert.base LibAOmega6Q5R08C00.c143
theorem hok143 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨346, (some 346), 1, none⟩, ⟨138, none, 1, none⟩] hc143 = true := base_okH LibAOmega6Q5R08C00.ok143

def hc145 : HCert := HCert.base LibAOmega6Q5R08C00.c145
theorem hok145 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨347, (some 347), 1, none⟩, ⟨138, none, 1, none⟩] hc145 = true := base_okH LibAOmega6Q5R08C00.ok145

def hc147 : HCert := HCert.base LibAOmega6Q5R08C00.c147
theorem hok147 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨348, (some 348), 1, none⟩, ⟨138, none, 1, none⟩] hc147 = true := base_okH LibAOmega6Q5R08C00.ok147

def hc149 : HCert := HCert.base LibAOmega6Q5R08C00.c149
theorem hok149 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨349, (some 351), 1, none⟩, ⟨138, none, 1, none⟩] hc149 = true := base_okH LibAOmega6Q5R08C00.ok149

def hc151 : HCert := HCert.base LibAOmega6Q5R08C00.c151
theorem hok151 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨352, (some 352), 1, none⟩, ⟨138, none, 1, none⟩] hc151 = true := base_okH LibAOmega6Q5R08C00.ok151

def hc153 : HCert := HCert.base LibAOmega6Q5R08C00.c153
theorem hok153 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨353, (some 357), 1, none⟩, ⟨138, none, 1, none⟩] hc153 = true := base_okH LibAOmega6Q5R08C00.ok153

def hc155 : HCert := HCert.base LibAOmega6Q5R08C00.c155
theorem hok155 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨358, (some 358), 1, none⟩, ⟨138, none, 1, none⟩] hc155 = true := base_okH LibAOmega6Q5R08C00.ok155

def hc157 : HCert := HCert.base LibAOmega6Q5R08C00.c157
theorem hok157 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨359, (some 365), 1, none⟩, ⟨138, none, 1, none⟩] hc157 = true := base_okH LibAOmega6Q5R08C00.ok157

def hc162 : HCert := HCert.base LibAOmega6Q5R08C00.c162
theorem hok162 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨367, (some 371), 1, none⟩, ⟨138, none, 1, none⟩] hc162 = true := base_okH LibAOmega6Q5R08C00.ok162

def hc166 : HCert := HCert.base LibAOmega6Q5R08C00.c166
theorem hok166 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨373, (some 377), 1, none⟩] hc166 = true := base_okH LibAOmega6Q5R08C00.ok166

def hc168 : HCert := HCert.base LibAOmega6Q5R08C00.c168
theorem hok168 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨378, none, 1, none⟩] hc168 = true := base_okH LibAOmega6Q5R08C00.ok168

def hc170 : HCert := HCert.base LibAOmega6Q5R08C00.c170
theorem hok170 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, (some 1)⟩, ⟨136, (some 136), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨378, none, 1, none⟩] hc170 = true := base_okH LibAOmega6Q5R08C00.ok170

def hc173 : HCert := HCert.base LibAOmega6Q5R08C00.c173
theorem hok173 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨136, (some 136), 1, (some 1)⟩, ⟨372, (some 372), 1, none⟩, ⟨378, none, 1, none⟩] hc173 = true := base_okH LibAOmega6Q5R08C00.ok173

def hc175 : HCert := HCert.base LibAOmega6Q5R08C00.c175
theorem hok175 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨136, (some 136), 2, none⟩, ⟨372, (some 372), 1, (some 1)⟩, ⟨378, none, 1, none⟩] hc175 = true := base_okH LibAOmega6Q5R08C00.ok175

def hc177 : HCert := HCert.base LibAOmega6Q5R08C00.c177
theorem hok177 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨136, (some 136), 2, none⟩, ⟨372, (some 372), 2, none⟩, ⟨378, none, 1, none⟩] hc177 = true := base_okH LibAOmega6Q5R08C00.ok177

def hc179 : HCert := HCert.base LibAOmega6Q5R08C00.c179
theorem hok179 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨136, (some 136), 2, none⟩, ⟨372, (some 372), 2, none⟩, ⟨378, none, 1, none⟩] hc179 = true := base_okH LibAOmega6Q5R08C00.ok179

def hc181 : HCert := HCert.base LibAOmega6Q5R08C00.c181
theorem hok181 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, (some 2)⟩, ⟨136, (some 136), 2, none⟩, ⟨372, (some 372), 2, none⟩, ⟨378, none, 1, none⟩] hc181 = true := base_okH LibAOmega6Q5R08C00.ok181

def hc183 : HCert := HCert.base LibAOmega6Q5R08C00.c183
theorem hok183 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, (some 3)⟩, ⟨136, (some 136), 2, none⟩, ⟨372, (some 372), 2, none⟩, ⟨378, none, 1, none⟩] hc183 = true := base_okH LibAOmega6Q5R08C00.ok183

def hc185 : HCert := HCert.base LibAOmega6Q5R08C00.c185
theorem hok185 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨136, (some 136), 2, (some 2)⟩, ⟨372, (some 372), 2, none⟩, ⟨378, none, 1, none⟩] hc185 = true := base_okH LibAOmega6Q5R08C00.ok185

def hc187 : HCert := HCert.base LibAOmega6Q5R08C00.c187
theorem hok187 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨136, (some 136), 3, (some 3)⟩, ⟨372, (some 372), 2, none⟩, ⟨378, none, 1, none⟩] hc187 = true := base_okH LibAOmega6Q5R08C00.ok187

def hc189 : HCert := HCert.base LibAOmega6Q5R08C00.c189
theorem hok189 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨136, (some 136), 4, none⟩, ⟨372, (some 372), 2, (some 2)⟩, ⟨378, none, 1, none⟩] hc189 = true := base_okH LibAOmega6Q5R08C00.ok189

def hc191 : HCert := HCert.base LibAOmega6Q5R08C00.c191
theorem hok191 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨136, (some 136), 4, none⟩, ⟨372, (some 372), 3, (some 3)⟩, ⟨378, none, 1, none⟩] hc191 = true := base_okH LibAOmega6Q5R08C00.ok191

def hc193 : HCert := HCert.base LibAOmega6Q5R08C00.c193
theorem hok193 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨136, (some 136), 4, none⟩, ⟨372, (some 372), 4, none⟩, ⟨378, none, 1, none⟩] hc193 = true := base_okH LibAOmega6Q5R08C00.ok193

def hc195 : HCert := HCert.base LibAOmega6Q5R08C00.c195
theorem hok195 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨136, (some 136), 4, none⟩, ⟨372, (some 372), 4, none⟩, ⟨378, none, 1, none⟩] hc195 = true := base_okH LibAOmega6Q5R08C00.ok195

def hc197 : HCert := HCert.base LibAOmega6Q5R08C00.c197
theorem hok197 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, (some 4)⟩, ⟨136, (some 136), 4, none⟩, ⟨372, (some 372), 4, none⟩, ⟨378, none, 1, none⟩] hc197 = true := base_okH LibAOmega6Q5R08C00.ok197

def hc199 : HCert := HCert.base LibAOmega6Q5R08C00.c199
theorem hok199 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, (some 5)⟩, ⟨136, (some 136), 4, none⟩, ⟨372, (some 372), 4, none⟩, ⟨378, none, 1, none⟩] hc199 = true := base_okH LibAOmega6Q5R08C00.ok199

def hc201 : HCert := HCert.base LibAOmega6Q5R08C00.c201
theorem hok201 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 4, (some 4)⟩, ⟨372, (some 372), 4, none⟩, ⟨378, none, 1, none⟩] hc201 = true := base_okH LibAOmega6Q5R08C00.ok201

def hc204 : HCert := HCert.base LibAOmega6Q5R08C00.c204
theorem hok204 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 5, (some 5)⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] hc204 = true := base_okH LibAOmega6Q5R08C00.ok204

def hc206 : HCert := HCert.base LibAOmega6Q5R08C00.c206
theorem hok206 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] hc206 = true := base_okH LibAOmega6Q5R08C00.ok206

def hc208 : HCert := HCert.base LibAOmega6Q5R08C00.c208
theorem hok208 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] hc208 = true := base_okH LibAOmega6Q5R08C00.ok208

def hc210 : HCert := HCert.base LibAOmega6Q5R08C00.c210
theorem hok210 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, (some 6)⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] hc210 = true := base_okH LibAOmega6Q5R08C00.ok210

def hc212 : HCert := HCert.base LibAOmega6Q5R08C00.c212
theorem hok212 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, (some 7)⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] hc212 = true := base_okH LibAOmega6Q5R08C00.ok212

def hc214 : HCert := HCert.base LibAOmega6Q5R08C00.c214
theorem hok214 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 6, (some 6)⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] hc214 = true := base_okH LibAOmega6Q5R08C00.ok214

def hc216 : HCert := HCert.base LibAOmega6Q5R08C00.c216
theorem hok216 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 7, (some 7)⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] hc216 = true := base_okH LibAOmega6Q5R08C00.ok216

def hc218 : HCert := HCert.base LibAOmega6Q5R08C00.c218
theorem hok218 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, (some 757), 1, none⟩] hc218 = true := base_okH LibAOmega6Q5R08C00.ok218

def hc220 : HCert := HCert.base LibAOmega6Q5R08C00.c220
theorem hok220 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨758, (some 759), 1, none⟩] hc220 = true := base_okH LibAOmega6Q5R08C00.ok220

def hc222 : HCert := HCert.base LibAOmega6Q5R08C00.c222
theorem hok222 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨760, (some 1521), 1, none⟩] hc222 = true := base_okH LibAOmega6Q5R08C00.ok222

def hc224 : HCert := HCert.base LibAOmega6Q5R08C00.c224
theorem hok224 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨1522, (some 3045), 1, none⟩] hc224 = true := base_okH LibAOmega6Q5R08C00.ok224

def hc226 : HCert := HCert.base LibAOmega6Q5R08C00.c226
theorem hok226 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨3046, (some 3047), 1, none⟩] hc226 = true := base_okH LibAOmega6Q5R08C00.ok226

def hc228 : HCert := HCert.base LibAOmega6Q5R08C00.c228
theorem hok228 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨3048, (some 6097), 1, none⟩] hc228 = true := base_okH LibAOmega6Q5R08C00.ok228

def hc230 : HCert := HCert.base LibAOmega6Q5R08C00.c230
theorem hok230 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨6098, (some 6099), 1, none⟩] hc230 = true := base_okH LibAOmega6Q5R08C00.ok230

def hc232 : HCert := HCert.base LibAOmega6Q5R08C00.c232
theorem hok232 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨6100, (some 12201), 1, none⟩] hc232 = true := base_okH LibAOmega6Q5R08C00.ok232

def hc236 : HCert := HCert.base LibAOmega6Q5R08C01.c236
theorem hok236 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨12202, (some 18296), 1, none⟩] hc236 = true := base_okH LibAOmega6Q5R08C01.ok236

def hc237 : HCert := HCert.base LibAOmega6Q5R08C02.c237
theorem hok237 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨18297, (some 24390), 1, none⟩] hc237 = true := base_okH LibAOmega6Q5R08C02.ok237

def hc238 : HCert := HCert.base LibAOmega6Q5R08C02.c238
theorem hok238 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨24391, (some 24405), 1, none⟩] hc238 = true := base_okH LibAOmega6Q5R08C02.ok238

def hc239 : HCert := HCert.base LibAOmega6Q5R08C03.c239
theorem hok239 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨24406, none, 1, none⟩] hc239 = true := base_okH LibAOmega6Q5R08C03.ok239

def hc241 : HCert := HCert.base LibAOmega6Q5R08C03.c241
theorem hok241 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 5, (some 5)⟩, ⟨372, (some 372), 5, none⟩, ⟨378, none, 1, none⟩] hc241 = true := base_okH LibAOmega6Q5R08C03.ok241

def hc243 : HCert := HCert.base LibAOmega6Q5R08C03.c243
theorem hok243 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 5, (some 5)⟩, ⟨378, none, 1, none⟩] hc243 = true := base_okH LibAOmega6Q5R08C03.ok243

def hc245 : HCert := HCert.base LibAOmega6Q5R08C03.c245
theorem hok245 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 6, none⟩, ⟨378, none, 1, none⟩] hc245 = true := base_okH LibAOmega6Q5R08C03.ok245

def hc247 : HCert := HCert.base LibAOmega6Q5R08C03.c247
theorem hok247 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 6, none⟩, ⟨378, none, 1, none⟩] hc247 = true := base_okH LibAOmega6Q5R08C03.ok247

def hc249 : HCert := HCert.base LibAOmega6Q5R08C03.c249
theorem hok249 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, (some 6)⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 6, none⟩, ⟨378, none, 1, none⟩] hc249 = true := base_okH LibAOmega6Q5R08C03.ok249

def hc251 : HCert := HCert.base LibAOmega6Q5R08C03.c251
theorem hok251 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, (some 7)⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 6, none⟩, ⟨378, none, 1, none⟩] hc251 = true := base_okH LibAOmega6Q5R08C03.ok251

def hc253 : HCert := HCert.base LibAOmega6Q5R08C03.c253
theorem hok253 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 6, (some 6)⟩, ⟨372, (some 372), 6, none⟩, ⟨378, none, 1, none⟩] hc253 = true := base_okH LibAOmega6Q5R08C03.ok253

def hc255 : HCert := HCert.base LibAOmega6Q5R08C03.c255
theorem hok255 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 7, (some 7)⟩, ⟨372, (some 372), 6, none⟩, ⟨378, none, 1, none⟩] hc255 = true := base_okH LibAOmega6Q5R08C03.ok255

def hc257 : HCert := HCert.base LibAOmega6Q5R08C03.c257
theorem hok257 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 6, (some 6)⟩, ⟨378, none, 1, none⟩] hc257 = true := base_okH LibAOmega6Q5R08C03.ok257

def hc259 : HCert := HCert.base LibAOmega6Q5R08C03.c259
theorem hok259 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 7, (some 7)⟩, ⟨378, none, 1, none⟩] hc259 = true := base_okH LibAOmega6Q5R08C03.ok259

def hc261 : HCert := HCert.base LibAOmega6Q5R08C03.c261
theorem hok261 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨378, (some 757), 1, none⟩] hc261 = true := base_okH LibAOmega6Q5R08C03.ok261

def hc263 : HCert := HCert.base LibAOmega6Q5R08C03.c263
theorem hok263 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨758, (some 759), 1, none⟩] hc263 = true := base_okH LibAOmega6Q5R08C03.ok263

def hc265 : HCert := HCert.base LibAOmega6Q5R08C03.c265
theorem hok265 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨760, (some 1521), 1, none⟩] hc265 = true := base_okH LibAOmega6Q5R08C03.ok265

def hc267 : HCert := HCert.base LibAOmega6Q5R08C03.c267
theorem hok267 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨1522, (some 3045), 1, none⟩] hc267 = true := base_okH LibAOmega6Q5R08C03.ok267

def hc269 : HCert := HCert.base LibAOmega6Q5R08C03.c269
theorem hok269 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨3046, (some 3047), 1, none⟩] hc269 = true := base_okH LibAOmega6Q5R08C03.ok269

def hc271 : HCert := HCert.base LibAOmega6Q5R08C03.c271
theorem hok271 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨3048, (some 6097), 1, none⟩] hc271 = true := base_okH LibAOmega6Q5R08C03.ok271

def hc273 : HCert := HCert.base LibAOmega6Q5R08C03.c273
theorem hok273 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨6098, (some 6099), 1, none⟩] hc273 = true := base_okH LibAOmega6Q5R08C03.ok273

def hc275 : HCert := HCert.base LibAOmega6Q5R08C03.c275
theorem hok275 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨6100, (some 12201), 1, none⟩] hc275 = true := base_okH LibAOmega6Q5R08C03.ok275

def hc279 : HCert := HCert.base LibAOmega6Q5R08C04.c279
theorem hok279 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨12202, (some 18296), 1, none⟩] hc279 = true := base_okH LibAOmega6Q5R08C04.ok279

def hc280 : HCert := HCert.base LibAOmega6Q5R08C05.c280
theorem hok280 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨18297, (some 24390), 1, none⟩] hc280 = true := base_okH LibAOmega6Q5R08C05.ok280

def hc281 : HCert := HCert.base LibAOmega6Q5R08C05.c281
theorem hok281 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨24391, (some 24405), 1, none⟩] hc281 = true := base_okH LibAOmega6Q5R08C05.ok281

def hc282 : HCert := HCert.base LibAOmega6Q5R08C06.c282
theorem hok282 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨24406, none, 1, none⟩] hc282 = true := base_okH LibAOmega6Q5R08C06.ok282

def hc283 : HCert := HCert.base LibAOmega6Q5R08C06.c283
theorem hok283 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨136, (some 136), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨378, none, 1, none⟩] hc283 = true := base_okH LibAOmega6Q5R08C06.ok283

def hc285 : HCert := HCert.base LibAOmega6Q5R08C06.c285
theorem hok285 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨373, (some 377), 1, none⟩, ⟨138, none, 1, none⟩] hc285 = true := base_okH LibAOmega6Q5R08C06.ok285

def hc287 : HCert := HCert.base LibAOmega6Q5R08C06.c287
theorem hok287 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨378, (some 378), 1, none⟩, ⟨138, none, 1, none⟩] hc287 = true := base_okH LibAOmega6Q5R08C06.ok287

def hc289 : HCert := HCert.base LibAOmega6Q5R08C06.c289
theorem hok289 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨379, (some 381), 1, none⟩, ⟨138, none, 1, none⟩] hc289 = true := base_okH LibAOmega6Q5R08C06.ok289

def hc291 : HCert := HCert.base LibAOmega6Q5R08C07.c291
theorem hok291 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨382, (some 382), 1, none⟩, ⟨138, none, 1, none⟩] hc291 = true := base_okH LibAOmega6Q5R08C07.ok291

def hc293 : HCert := HCert.base LibAOmega6Q5R08C07.c293
theorem hok293 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨383, (some 387), 1, none⟩, ⟨138, none, 1, none⟩] hc293 = true := base_okH LibAOmega6Q5R08C07.ok293

def hc295 : HCert := HCert.base LibAOmega6Q5R08C07.c295
theorem hok295 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨388, (some 388), 1, none⟩, ⟨138, none, 1, none⟩] hc295 = true := base_okH LibAOmega6Q5R08C07.ok295

def hc297 : HCert := HCert.base LibAOmega6Q5R08C07.c297
theorem hok297 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨389, (some 395), 1, none⟩, ⟨138, none, 1, none⟩] hc297 = true := base_okH LibAOmega6Q5R08C07.ok297

def hc299 : HCert := HCert.base LibAOmega6Q5R08C07.c299
theorem hok299 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨396, (some 396), 1, none⟩, ⟨138, none, 1, none⟩] hc299 = true := base_okH LibAOmega6Q5R08C07.ok299

def hc301 : HCert := HCert.base LibAOmega6Q5R08C07.c301
theorem hok301 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨397, (some 399), 1, none⟩, ⟨138, none, 1, none⟩] hc301 = true := base_okH LibAOmega6Q5R08C07.ok301

def hc303 : HCert := HCert.base LibAOmega6Q5R08C08.c303
theorem hok303 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨400, (some 400), 1, none⟩, ⟨138, none, 1, none⟩] hc303 = true := base_okH LibAOmega6Q5R08C08.ok303

def hc305 : HCert := HCert.base LibAOmega6Q5R08C08.c305
theorem hok305 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨401, (some 407), 1, none⟩, ⟨138, none, 1, none⟩] hc305 = true := base_okH LibAOmega6Q5R08C08.ok305

def hc307 : HCert := HCert.base LibAOmega6Q5R08C08.c307
theorem hok307 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨408, (some 408), 1, none⟩, ⟨138, none, 1, none⟩] hc307 = true := base_okH LibAOmega6Q5R08C08.ok307

def hc309 : HCert := HCert.base LibAOmega6Q5R08C08.c309
theorem hok309 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨409, (some 417), 1, none⟩, ⟨138, none, 1, none⟩] hc309 = true := base_okH LibAOmega6Q5R08C08.ok309

def hc311 : HCert := HCert.base LibAOmega6Q5R08C08.c311
theorem hok311 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨418, (some 418), 1, none⟩, ⟨138, none, 1, none⟩] hc311 = true := base_okH LibAOmega6Q5R08C08.ok311

def hc313 : HCert := HCert.base LibAOmega6Q5R08C08.c313
theorem hok313 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨419, (some 419), 1, none⟩, ⟨138, none, 1, none⟩] hc313 = true := base_okH LibAOmega6Q5R08C08.ok313

def hc315 : HCert := HCert.base LibAOmega6Q5R08C08.c315
theorem hok315 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨420, (some 420), 1, none⟩, ⟨138, none, 1, none⟩] hc315 = true := base_okH LibAOmega6Q5R08C08.ok315

def hc317 : HCert := HCert.base LibAOmega6Q5R08C08.c317
theorem hok317 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨421, (some 429), 1, none⟩, ⟨138, none, 1, none⟩] hc317 = true := base_okH LibAOmega6Q5R08C08.ok317

def hc319 : HCert := HCert.base LibAOmega6Q5R08C08.c319
theorem hok319 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨430, (some 430), 1, none⟩, ⟨138, none, 1, none⟩] hc319 = true := base_okH LibAOmega6Q5R08C08.ok319

def hc321 : HCert := HCert.base LibAOmega6Q5R08C08.c321
theorem hok321 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨431, (some 431), 1, none⟩, ⟨138, none, 1, none⟩] hc321 = true := base_okH LibAOmega6Q5R08C08.ok321

def hc323 : HCert := HCert.base LibAOmega6Q5R08C08.c323
theorem hok323 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨138, none, 1, none⟩] hc323 = true := base_okH LibAOmega6Q5R08C08.ok323

def hc325 : HCert := HCert.base LibAOmega6Q5R08C08.c325
theorem hok325 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨433, (some 437), 1, none⟩, ⟨138, none, 1, none⟩] hc325 = true := base_okH LibAOmega6Q5R08C08.ok325

def hc327 : HCert := HCert.base LibAOmega6Q5R08C08.c327
theorem hok327 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨138, none, 1, none⟩] hc327 = true := base_okH LibAOmega6Q5R08C08.ok327

def hc329 : HCert := HCert.base LibAOmega6Q5R08C08.c329
theorem hok329 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨439, (some 441), 1, none⟩, ⟨138, none, 1, none⟩] hc329 = true := base_okH LibAOmega6Q5R08C08.ok329

def hc331 : HCert := HCert.base LibAOmega6Q5R08C08.c331
theorem hok331 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨138, none, 1, none⟩] hc331 = true := base_okH LibAOmega6Q5R08C08.ok331

def hc332 : HCert := HCert.base LibAOmega6Q5R08C09.c332
theorem hok332 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨443, none, 1, none⟩, ⟨138, none, 1, none⟩] hc332 = true := base_okH LibAOmega6Q5R08C09.ok332

def hc160 : HCert := HCert.hole
theorem hok160 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨366, (some 366), 1, none⟩, ⟨367, none, 1, none⟩] hc160 = true := hole_okH (by decide)

def hc159 : HCert := HCert.tight 4 hc160
theorem hok159 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨366, (some 366), 1, none⟩, ⟨138, none, 1, none⟩] hc159 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨366, (some 366), 1, none⟩, ⟨138, none, 1, none⟩] 4 hc160 (by decide) hok160

def hc235 : HCert := HCert.splitP 5 18296 hc236 hc237
theorem hok235 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨12202, (some 24390), 1, none⟩] hc235 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨12202, (some 24390), 1, none⟩] 5 18296 hc236 hc237 (by decide) hok236 hok237

def hc234 : HCert := HCert.splitP 5 24390 hc235 hc238
theorem hok234 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨12202, (some 24405), 1, none⟩] hc234 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨12202, (some 24405), 1, none⟩] 5 24390 hc235 hc238 (by decide) hok235 hok238

def hc233 : HCert := HCert.splitP 5 24405 hc234 hc239
theorem hok233 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨12202, none, 1, none⟩] hc233 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨12202, none, 1, none⟩] 5 24405 hc234 hc239 (by decide) hok234 hok239

def hc231 : HCert := HCert.splitP 5 12201 hc232 hc233
theorem hok231 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨6100, none, 1, none⟩] hc231 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨6100, none, 1, none⟩] 5 12201 hc232 hc233 (by decide) hok232 hok233

def hc229 : HCert := HCert.splitP 5 6099 hc230 hc231
theorem hok229 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨6098, none, 1, none⟩] hc229 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨6098, none, 1, none⟩] 5 6099 hc230 hc231 (by decide) hok230 hok231

def hc227 : HCert := HCert.splitP 5 6097 hc228 hc229
theorem hok227 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨3048, none, 1, none⟩] hc227 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨3048, none, 1, none⟩] 5 6097 hc228 hc229 (by decide) hok228 hok229

def hc225 : HCert := HCert.splitP 5 3047 hc226 hc227
theorem hok225 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨3046, none, 1, none⟩] hc225 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨3046, none, 1, none⟩] 5 3047 hc226 hc227 (by decide) hok226 hok227

def hc223 : HCert := HCert.splitP 5 3045 hc224 hc225
theorem hok223 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨1522, none, 1, none⟩] hc223 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨1522, none, 1, none⟩] 5 3045 hc224 hc225 (by decide) hok224 hok225

def hc221 : HCert := HCert.splitP 5 1521 hc222 hc223
theorem hok221 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨760, none, 1, none⟩] hc221 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨760, none, 1, none⟩] 5 1521 hc222 hc223 (by decide) hok222 hok223

def hc219 : HCert := HCert.splitP 5 759 hc220 hc221
theorem hok219 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨758, none, 1, none⟩] hc219 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨758, none, 1, none⟩] 5 759 hc220 hc221 (by decide) hok220 hok221

def hc217 : HCert := HCert.splitP 5 757 hc218 hc219
theorem hok217 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] hc217 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] 5 757 hc218 hc219 (by decide) hok218 hok219

def hc215 : HCert := HCert.splitE 3 7 hc216 hc217
theorem hok215 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 7, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] hc215 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 7, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] 3 7 hc216 hc217 (by decide) hok216 hok217

def hc213 : HCert := HCert.splitE 3 6 hc214 hc215
theorem hok213 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] hc213 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] 3 6 hc214 hc215 (by decide) hok214 hok215

def hc211 : HCert := HCert.splitE 2 7 hc212 hc213
theorem hok211 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] hc211 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] 2 7 hc212 hc213 (by decide) hok212 hok213

def hc209 : HCert := HCert.splitE 2 6 hc210 hc211
theorem hok209 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] hc209 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] 2 6 hc210 hc211 (by decide) hok210 hok211

def hc207 : HCert := HCert.splitE 0 7 hc208 hc209
theorem hok207 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] hc207 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] 0 7 hc208 hc209 (by decide) hok208 hok209

def hc205 : HCert := HCert.splitE 0 6 hc206 hc207
theorem hok205 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] hc205 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] 0 6 hc206 hc207 (by decide) hok206 hok207

def hc203 : HCert := HCert.splitE 3 5 hc204 hc205
theorem hok203 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 5, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] hc203 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 5, none⟩, ⟨372, (some 372), 4, (some 4)⟩, ⟨378, none, 1, none⟩] 3 5 hc204 hc205 (by decide) hok204 hok205

def hc278 : HCert := HCert.splitP 5 18296 hc279 hc280
theorem hok278 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨12202, (some 24390), 1, none⟩] hc278 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨12202, (some 24390), 1, none⟩] 5 18296 hc279 hc280 (by decide) hok279 hok280

def hc277 : HCert := HCert.splitP 5 24390 hc278 hc281
theorem hok277 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨12202, (some 24405), 1, none⟩] hc277 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨12202, (some 24405), 1, none⟩] 5 24390 hc278 hc281 (by decide) hok278 hok281

def hc276 : HCert := HCert.splitP 5 24405 hc277 hc282
theorem hok276 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨12202, none, 1, none⟩] hc276 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨12202, none, 1, none⟩] 5 24405 hc277 hc282 (by decide) hok277 hok282

def hc274 : HCert := HCert.splitP 5 12201 hc275 hc276
theorem hok274 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨6100, none, 1, none⟩] hc274 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨6100, none, 1, none⟩] 5 12201 hc275 hc276 (by decide) hok275 hok276

def hc272 : HCert := HCert.splitP 5 6099 hc273 hc274
theorem hok272 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨6098, none, 1, none⟩] hc272 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨6098, none, 1, none⟩] 5 6099 hc273 hc274 (by decide) hok273 hok274

def hc270 : HCert := HCert.splitP 5 6097 hc271 hc272
theorem hok270 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨3048, none, 1, none⟩] hc270 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨3048, none, 1, none⟩] 5 6097 hc271 hc272 (by decide) hok271 hok272

def hc268 : HCert := HCert.splitP 5 3047 hc269 hc270
theorem hok268 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨3046, none, 1, none⟩] hc268 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨3046, none, 1, none⟩] 5 3047 hc269 hc270 (by decide) hok269 hok270

def hc266 : HCert := HCert.splitP 5 3045 hc267 hc268
theorem hok266 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨1522, none, 1, none⟩] hc266 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨1522, none, 1, none⟩] 5 3045 hc267 hc268 (by decide) hok267 hok268

def hc264 : HCert := HCert.splitP 5 1521 hc265 hc266
theorem hok264 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨760, none, 1, none⟩] hc264 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨760, none, 1, none⟩] 5 1521 hc265 hc266 (by decide) hok265 hok266

def hc262 : HCert := HCert.splitP 5 759 hc263 hc264
theorem hok262 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨758, none, 1, none⟩] hc262 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨758, none, 1, none⟩] 5 759 hc263 hc264 (by decide) hok263 hok264

def hc260 : HCert := HCert.splitP 5 757 hc261 hc262
theorem hok260 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨378, none, 1, none⟩] hc260 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 8, none⟩, ⟨378, none, 1, none⟩] 5 757 hc261 hc262 (by decide) hok261 hok262

def hc258 : HCert := HCert.splitE 4 7 hc259 hc260
theorem hok258 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 7, none⟩, ⟨378, none, 1, none⟩] hc258 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 7, none⟩, ⟨378, none, 1, none⟩] 4 7 hc259 hc260 (by decide) hok259 hok260

def hc256 : HCert := HCert.splitE 4 6 hc257 hc258
theorem hok256 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 6, none⟩, ⟨378, none, 1, none⟩] hc256 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 8, none⟩, ⟨372, (some 372), 6, none⟩, ⟨378, none, 1, none⟩] 4 6 hc257 hc258 (by decide) hok257 hok258

def hc254 : HCert := HCert.splitE 3 7 hc255 hc256
theorem hok254 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 7, none⟩, ⟨372, (some 372), 6, none⟩, ⟨378, none, 1, none⟩] hc254 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 7, none⟩, ⟨372, (some 372), 6, none⟩, ⟨378, none, 1, none⟩] 3 7 hc255 hc256 (by decide) hok255 hok256

def hc252 : HCert := HCert.splitE 3 6 hc253 hc254
theorem hok252 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 6, none⟩, ⟨378, none, 1, none⟩] hc252 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 6, none⟩, ⟨378, none, 1, none⟩] 3 6 hc253 hc254 (by decide) hok253 hok254

def hc250 : HCert := HCert.splitE 2 7 hc251 hc252
theorem hok250 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 6, none⟩, ⟨378, none, 1, none⟩] hc250 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 6, none⟩, ⟨378, none, 1, none⟩] 2 7 hc251 hc252 (by decide) hok251 hok252

def hc248 : HCert := HCert.splitE 2 6 hc249 hc250
theorem hok248 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 6, none⟩, ⟨378, none, 1, none⟩] hc248 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 6, none⟩, ⟨378, none, 1, none⟩] 2 6 hc249 hc250 (by decide) hok249 hok250

def hc246 : HCert := HCert.splitE 0 7 hc247 hc248
theorem hok246 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 6, none⟩, ⟨378, none, 1, none⟩] hc246 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 6, none⟩, ⟨378, none, 1, none⟩] 0 7 hc247 hc248 (by decide) hok247 hok248

def hc244 : HCert := HCert.splitE 0 6 hc245 hc246
theorem hok244 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 6, none⟩, ⟨378, none, 1, none⟩] hc244 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 6, none⟩, ⟨378, none, 1, none⟩] 0 6 hc245 hc246 (by decide) hok245 hok246

def hc242 : HCert := HCert.splitE 4 5 hc243 hc244
theorem hok242 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 5, none⟩, ⟨378, none, 1, none⟩] hc242 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 6, none⟩, ⟨372, (some 372), 5, none⟩, ⟨378, none, 1, none⟩] 4 5 hc243 hc244 (by decide) hok243 hok244

def hc240 : HCert := HCert.splitE 3 5 hc241 hc242
theorem hok240 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 5, none⟩, ⟨372, (some 372), 5, none⟩, ⟨378, none, 1, none⟩] hc240 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 5, none⟩, ⟨372, (some 372), 5, none⟩, ⟨378, none, 1, none⟩] 3 5 hc241 hc242 (by decide) hok241 hok242

def hc202 : HCert := HCert.splitE 4 4 hc203 hc240
theorem hok202 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 5, none⟩, ⟨372, (some 372), 4, none⟩, ⟨378, none, 1, none⟩] hc202 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 5, none⟩, ⟨372, (some 372), 4, none⟩, ⟨378, none, 1, none⟩] 4 4 hc203 hc240 (by decide) hok203 hok240

def hc200 : HCert := HCert.splitE 3 4 hc201 hc202
theorem hok200 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 4, none⟩, ⟨372, (some 372), 4, none⟩, ⟨378, none, 1, none⟩] hc200 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨136, (some 136), 4, none⟩, ⟨372, (some 372), 4, none⟩, ⟨378, none, 1, none⟩] 3 4 hc201 hc202 (by decide) hok201 hok202

def hc198 : HCert := HCert.splitE 2 5 hc199 hc200
theorem hok198 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨136, (some 136), 4, none⟩, ⟨372, (some 372), 4, none⟩, ⟨378, none, 1, none⟩] hc198 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨136, (some 136), 4, none⟩, ⟨372, (some 372), 4, none⟩, ⟨378, none, 1, none⟩] 2 5 hc199 hc200 (by decide) hok199 hok200

def hc196 : HCert := HCert.splitE 2 4 hc197 hc198
theorem hok196 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨136, (some 136), 4, none⟩, ⟨372, (some 372), 4, none⟩, ⟨378, none, 1, none⟩] hc196 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨136, (some 136), 4, none⟩, ⟨372, (some 372), 4, none⟩, ⟨378, none, 1, none⟩] 2 4 hc197 hc198 (by decide) hok197 hok198

def hc194 : HCert := HCert.splitE 0 5 hc195 hc196
theorem hok194 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨136, (some 136), 4, none⟩, ⟨372, (some 372), 4, none⟩, ⟨378, none, 1, none⟩] hc194 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨136, (some 136), 4, none⟩, ⟨372, (some 372), 4, none⟩, ⟨378, none, 1, none⟩] 0 5 hc195 hc196 (by decide) hok195 hok196

def hc192 : HCert := HCert.splitE 0 4 hc193 hc194
theorem hok192 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨136, (some 136), 4, none⟩, ⟨372, (some 372), 4, none⟩, ⟨378, none, 1, none⟩] hc192 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨136, (some 136), 4, none⟩, ⟨372, (some 372), 4, none⟩, ⟨378, none, 1, none⟩] 0 4 hc193 hc194 (by decide) hok193 hok194

def hc190 : HCert := HCert.splitE 4 3 hc191 hc192
theorem hok190 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨136, (some 136), 4, none⟩, ⟨372, (some 372), 3, none⟩, ⟨378, none, 1, none⟩] hc190 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨136, (some 136), 4, none⟩, ⟨372, (some 372), 3, none⟩, ⟨378, none, 1, none⟩] 4 3 hc191 hc192 (by decide) hok191 hok192

def hc188 : HCert := HCert.splitE 4 2 hc189 hc190
theorem hok188 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨136, (some 136), 4, none⟩, ⟨372, (some 372), 2, none⟩, ⟨378, none, 1, none⟩] hc188 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨136, (some 136), 4, none⟩, ⟨372, (some 372), 2, none⟩, ⟨378, none, 1, none⟩] 4 2 hc189 hc190 (by decide) hok189 hok190

def hc186 : HCert := HCert.splitE 3 3 hc187 hc188
theorem hok186 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨136, (some 136), 3, none⟩, ⟨372, (some 372), 2, none⟩, ⟨378, none, 1, none⟩] hc186 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨136, (some 136), 3, none⟩, ⟨372, (some 372), 2, none⟩, ⟨378, none, 1, none⟩] 3 3 hc187 hc188 (by decide) hok187 hok188

def hc184 : HCert := HCert.splitE 3 2 hc185 hc186
theorem hok184 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨136, (some 136), 2, none⟩, ⟨372, (some 372), 2, none⟩, ⟨378, none, 1, none⟩] hc184 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨136, (some 136), 2, none⟩, ⟨372, (some 372), 2, none⟩, ⟨378, none, 1, none⟩] 3 2 hc185 hc186 (by decide) hok185 hok186

def hc182 : HCert := HCert.splitE 2 3 hc183 hc184
theorem hok182 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨136, (some 136), 2, none⟩, ⟨372, (some 372), 2, none⟩, ⟨378, none, 1, none⟩] hc182 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨136, (some 136), 2, none⟩, ⟨372, (some 372), 2, none⟩, ⟨378, none, 1, none⟩] 2 3 hc183 hc184 (by decide) hok183 hok184

def hc180 : HCert := HCert.splitE 2 2 hc181 hc182
theorem hok180 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨136, (some 136), 2, none⟩, ⟨372, (some 372), 2, none⟩, ⟨378, none, 1, none⟩] hc180 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨136, (some 136), 2, none⟩, ⟨372, (some 372), 2, none⟩, ⟨378, none, 1, none⟩] 2 2 hc181 hc182 (by decide) hok181 hok182

def hc178 : HCert := HCert.splitE 0 3 hc179 hc180
theorem hok178 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨136, (some 136), 2, none⟩, ⟨372, (some 372), 2, none⟩, ⟨378, none, 1, none⟩] hc178 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨136, (some 136), 2, none⟩, ⟨372, (some 372), 2, none⟩, ⟨378, none, 1, none⟩] 0 3 hc179 hc180 (by decide) hok179 hok180

def hc176 : HCert := HCert.splitE 0 2 hc177 hc178
theorem hok176 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨136, (some 136), 2, none⟩, ⟨372, (some 372), 2, none⟩, ⟨378, none, 1, none⟩] hc176 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨136, (some 136), 2, none⟩, ⟨372, (some 372), 2, none⟩, ⟨378, none, 1, none⟩] 0 2 hc177 hc178 (by decide) hok177 hok178

def hc174 : HCert := HCert.splitE 4 1 hc175 hc176
theorem hok174 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨136, (some 136), 2, none⟩, ⟨372, (some 372), 1, none⟩, ⟨378, none, 1, none⟩] hc174 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨136, (some 136), 2, none⟩, ⟨372, (some 372), 1, none⟩, ⟨378, none, 1, none⟩] 4 1 hc175 hc176 (by decide) hok175 hok176

def hc172 : HCert := HCert.splitE 3 1 hc173 hc174
theorem hok172 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨136, (some 136), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨378, none, 1, none⟩] hc172 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨136, (some 136), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨378, none, 1, none⟩] 3 1 hc173 hc174 (by decide) hok173 hok174

def hc171 : HCert := HCert.splitE 1 1 hc172 hc283
theorem hok171 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨136, (some 136), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨378, none, 1, none⟩] hc171 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨136, (some 136), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨378, none, 1, none⟩] 1 1 hc172 hc283 (by decide) hok172 hok283

def hc169 : HCert := HCert.splitE 2 1 hc170 hc171
theorem hok169 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨378, none, 1, none⟩] hc169 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨378, none, 1, none⟩] 2 1 hc170 hc171 (by decide) hok170 hok171

def hc167 : HCert := HCert.splitE 0 1 hc168 hc169
theorem hok167 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨378, none, 1, none⟩] hc167 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨378, none, 1, none⟩] 0 1 hc168 hc169 (by decide) hok168 hok169

def hc165 : HCert := HCert.splitP 5 377 hc166 hc167
theorem hok165 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨373, none, 1, none⟩] hc165 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨373, none, 1, none⟩] 5 377 hc166 hc167 (by decide) hok166 hok167

def hc164 : HCert := HCert.tight 4 hc165
theorem hok164 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨138, none, 1, none⟩] hc164 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨138, none, 1, none⟩] 4 hc165 (by decide) hok165

def hc330 : HCert := HCert.splitP 4 442 hc331 hc332
theorem hok330 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨442, none, 1, none⟩, ⟨138, none, 1, none⟩] hc330 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨442, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 442 hc331 hc332 (by decide) hok331 hok332

def hc328 : HCert := HCert.splitP 4 441 hc329 hc330
theorem hok328 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨439, none, 1, none⟩, ⟨138, none, 1, none⟩] hc328 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨439, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 441 hc329 hc330 (by decide) hok329 hok330

def hc326 : HCert := HCert.splitP 4 438 hc327 hc328
theorem hok326 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨438, none, 1, none⟩, ⟨138, none, 1, none⟩] hc326 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨438, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 438 hc327 hc328 (by decide) hok327 hok328

def hc324 : HCert := HCert.splitP 4 437 hc325 hc326
theorem hok324 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨433, none, 1, none⟩, ⟨138, none, 1, none⟩] hc324 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨433, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 437 hc325 hc326 (by decide) hok325 hok326

def hc322 : HCert := HCert.splitP 4 432 hc323 hc324
theorem hok322 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨432, none, 1, none⟩, ⟨138, none, 1, none⟩] hc322 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨432, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 432 hc323 hc324 (by decide) hok323 hok324

def hc320 : HCert := HCert.splitP 4 431 hc321 hc322
theorem hok320 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨431, none, 1, none⟩, ⟨138, none, 1, none⟩] hc320 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨431, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 431 hc321 hc322 (by decide) hok321 hok322

def hc318 : HCert := HCert.splitP 4 430 hc319 hc320
theorem hok318 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨430, none, 1, none⟩, ⟨138, none, 1, none⟩] hc318 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨430, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 430 hc319 hc320 (by decide) hok319 hok320

def hc316 : HCert := HCert.splitP 4 429 hc317 hc318
theorem hok316 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨421, none, 1, none⟩, ⟨138, none, 1, none⟩] hc316 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨421, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 429 hc317 hc318 (by decide) hok317 hok318

def hc314 : HCert := HCert.splitP 4 420 hc315 hc316
theorem hok314 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨420, none, 1, none⟩, ⟨138, none, 1, none⟩] hc314 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨420, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 420 hc315 hc316 (by decide) hok315 hok316

def hc312 : HCert := HCert.splitP 4 419 hc313 hc314
theorem hok312 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨419, none, 1, none⟩, ⟨138, none, 1, none⟩] hc312 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨419, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 419 hc313 hc314 (by decide) hok313 hok314

def hc310 : HCert := HCert.splitP 4 418 hc311 hc312
theorem hok310 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨418, none, 1, none⟩, ⟨138, none, 1, none⟩] hc310 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨418, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 418 hc311 hc312 (by decide) hok311 hok312

def hc308 : HCert := HCert.splitP 4 417 hc309 hc310
theorem hok308 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨409, none, 1, none⟩, ⟨138, none, 1, none⟩] hc308 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨409, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 417 hc309 hc310 (by decide) hok309 hok310

def hc306 : HCert := HCert.splitP 4 408 hc307 hc308
theorem hok306 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨408, none, 1, none⟩, ⟨138, none, 1, none⟩] hc306 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨408, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 408 hc307 hc308 (by decide) hok307 hok308

def hc304 : HCert := HCert.splitP 4 407 hc305 hc306
theorem hok304 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨401, none, 1, none⟩, ⟨138, none, 1, none⟩] hc304 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨401, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 407 hc305 hc306 (by decide) hok305 hok306

def hc302 : HCert := HCert.splitP 4 400 hc303 hc304
theorem hok302 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨400, none, 1, none⟩, ⟨138, none, 1, none⟩] hc302 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨400, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 400 hc303 hc304 (by decide) hok303 hok304

def hc300 : HCert := HCert.splitP 4 399 hc301 hc302
theorem hok300 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨397, none, 1, none⟩, ⟨138, none, 1, none⟩] hc300 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨397, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 399 hc301 hc302 (by decide) hok301 hok302

def hc298 : HCert := HCert.splitP 4 396 hc299 hc300
theorem hok298 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨396, none, 1, none⟩, ⟨138, none, 1, none⟩] hc298 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨396, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 396 hc299 hc300 (by decide) hok299 hok300

def hc296 : HCert := HCert.splitP 4 395 hc297 hc298
theorem hok296 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨389, none, 1, none⟩, ⟨138, none, 1, none⟩] hc296 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨389, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 395 hc297 hc298 (by decide) hok297 hok298

def hc294 : HCert := HCert.splitP 4 388 hc295 hc296
theorem hok294 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨388, none, 1, none⟩, ⟨138, none, 1, none⟩] hc294 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨388, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 388 hc295 hc296 (by decide) hok295 hok296

def hc292 : HCert := HCert.splitP 4 387 hc293 hc294
theorem hok292 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨383, none, 1, none⟩, ⟨138, none, 1, none⟩] hc292 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨383, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 387 hc293 hc294 (by decide) hok293 hok294

def hc290 : HCert := HCert.splitP 4 382 hc291 hc292
theorem hok290 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨382, none, 1, none⟩, ⟨138, none, 1, none⟩] hc290 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨382, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 382 hc291 hc292 (by decide) hok291 hok292

def hc288 : HCert := HCert.splitP 4 381 hc289 hc290
theorem hok288 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨379, none, 1, none⟩, ⟨138, none, 1, none⟩] hc288 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨379, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 381 hc289 hc290 (by decide) hok289 hok290

def hc286 : HCert := HCert.splitP 4 378 hc287 hc288
theorem hok286 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨378, none, 1, none⟩, ⟨138, none, 1, none⟩] hc286 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨378, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 378 hc287 hc288 (by decide) hok287 hok288

def hc284 : HCert := HCert.splitP 4 377 hc285 hc286
theorem hok284 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨373, none, 1, none⟩, ⟨138, none, 1, none⟩] hc284 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨373, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 377 hc285 hc286 (by decide) hok285 hok286

def hc163 : HCert := HCert.splitP 4 372 hc164 hc284
theorem hok163 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨372, none, 1, none⟩, ⟨138, none, 1, none⟩] hc163 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨372, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 372 hc164 hc284 (by decide) hok164 hok284

def hc161 : HCert := HCert.splitP 4 371 hc162 hc163
theorem hok161 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨367, none, 1, none⟩, ⟨138, none, 1, none⟩] hc161 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨367, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 371 hc162 hc163 (by decide) hok162 hok163

def hc158 : HCert := HCert.splitP 4 366 hc159 hc161
theorem hok158 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨366, none, 1, none⟩, ⟨138, none, 1, none⟩] hc158 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨366, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 366 hc159 hc161 (by decide) hok159 hok161

def hc156 : HCert := HCert.splitP 4 365 hc157 hc158
theorem hok156 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨359, none, 1, none⟩, ⟨138, none, 1, none⟩] hc156 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨359, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 365 hc157 hc158 (by decide) hok157 hok158

def hc154 : HCert := HCert.splitP 4 358 hc155 hc156
theorem hok154 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨358, none, 1, none⟩, ⟨138, none, 1, none⟩] hc154 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨358, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 358 hc155 hc156 (by decide) hok155 hok156

def hc152 : HCert := HCert.splitP 4 357 hc153 hc154
theorem hok152 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨353, none, 1, none⟩, ⟨138, none, 1, none⟩] hc152 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨353, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 357 hc153 hc154 (by decide) hok153 hok154

def hc150 : HCert := HCert.splitP 4 352 hc151 hc152
theorem hok150 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨352, none, 1, none⟩, ⟨138, none, 1, none⟩] hc150 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨352, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 352 hc151 hc152 (by decide) hok151 hok152

def hc148 : HCert := HCert.splitP 4 351 hc149 hc150
theorem hok148 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨349, none, 1, none⟩, ⟨138, none, 1, none⟩] hc148 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨349, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 351 hc149 hc150 (by decide) hok149 hok150

def hc146 : HCert := HCert.splitP 4 348 hc147 hc148
theorem hok146 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨348, none, 1, none⟩, ⟨138, none, 1, none⟩] hc146 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨348, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 348 hc147 hc148 (by decide) hok147 hok148

def hc144 : HCert := HCert.splitP 4 347 hc145 hc146
theorem hok144 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨347, none, 1, none⟩, ⟨138, none, 1, none⟩] hc144 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨347, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 347 hc145 hc146 (by decide) hok145 hok146

def hc142 : HCert := HCert.splitP 4 346 hc143 hc144
theorem hok142 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨346, none, 1, none⟩, ⟨138, none, 1, none⟩] hc142 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨346, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 346 hc143 hc144 (by decide) hok143 hok144

def hc140 : HCert := HCert.splitP 4 345 hc141 hc142
theorem hok140 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨337, none, 1, none⟩, ⟨138, none, 1, none⟩] hc140 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨337, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 345 hc141 hc142 (by decide) hok141 hok142

def hc138 : HCert := HCert.splitP 4 336 hc139 hc140
theorem hok138 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨336, none, 1, none⟩, ⟨138, none, 1, none⟩] hc138 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨336, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 336 hc139 hc140 (by decide) hok139 hok140

def hc136 : HCert := HCert.splitP 4 335 hc137 hc138
theorem hok136 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨331, none, 1, none⟩, ⟨138, none, 1, none⟩] hc136 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨331, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 335 hc137 hc138 (by decide) hok137 hok138

def hc134 : HCert := HCert.splitP 4 330 hc135 hc136
theorem hok134 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨330, none, 1, none⟩, ⟨138, none, 1, none⟩] hc134 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨330, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 330 hc135 hc136 (by decide) hok135 hok136

def hc132 : HCert := HCert.splitP 4 329 hc133 hc134
theorem hok132 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨317, none, 1, none⟩, ⟨138, none, 1, none⟩] hc132 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨317, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 329 hc133 hc134 (by decide) hok133 hok134

def hc130 : HCert := HCert.splitP 4 316 hc131 hc132
theorem hok130 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨316, none, 1, none⟩, ⟨138, none, 1, none⟩] hc130 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨316, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 316 hc131 hc132 (by decide) hok131 hok132

def hc128 : HCert := HCert.splitP 4 315 hc129 hc130
theorem hok128 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨313, none, 1, none⟩, ⟨138, none, 1, none⟩] hc128 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨313, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 315 hc129 hc130 (by decide) hok129 hok130

def hc126 : HCert := HCert.splitP 4 312 hc127 hc128
theorem hok126 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨312, none, 1, none⟩, ⟨138, none, 1, none⟩] hc126 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨312, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 312 hc127 hc128 (by decide) hok127 hok128

def hc124 : HCert := HCert.splitP 4 311 hc125 hc126
theorem hok124 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨311, none, 1, none⟩, ⟨138, none, 1, none⟩] hc124 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨311, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 311 hc125 hc126 (by decide) hok125 hok126

def hc122 : HCert := HCert.splitP 4 310 hc123 hc124
theorem hok122 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨310, none, 1, none⟩, ⟨138, none, 1, none⟩] hc122 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨310, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 310 hc123 hc124 (by decide) hok123 hok124

def hc120 : HCert := HCert.splitP 4 309 hc121 hc122
theorem hok120 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨307, none, 1, none⟩, ⟨138, none, 1, none⟩] hc120 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨307, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 309 hc121 hc122 (by decide) hok121 hok122

def hc118 : HCert := HCert.splitP 4 306 hc119 hc120
theorem hok118 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨306, none, 1, none⟩, ⟨138, none, 1, none⟩] hc118 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨306, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 306 hc119 hc120 (by decide) hok119 hok120

def hc116 : HCert := HCert.splitP 4 305 hc117 hc118
theorem hok116 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨293, none, 1, none⟩, ⟨138, none, 1, none⟩] hc116 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨293, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 305 hc117 hc118 (by decide) hok117 hok118

def hc114 : HCert := HCert.splitP 4 292 hc115 hc116
theorem hok114 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨292, none, 1, none⟩, ⟨138, none, 1, none⟩] hc114 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨292, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 292 hc115 hc116 (by decide) hok115 hok116

def hc112 : HCert := HCert.splitP 4 291 hc113 hc114
theorem hok112 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨283, none, 1, none⟩, ⟨138, none, 1, none⟩] hc112 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨283, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 291 hc113 hc114 (by decide) hok113 hok114

def hc110 : HCert := HCert.splitP 4 282 hc111 hc112
theorem hok110 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨282, none, 1, none⟩, ⟨138, none, 1, none⟩] hc110 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨282, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 282 hc111 hc112 (by decide) hok111 hok112

def hc108 : HCert := HCert.splitP 4 281 hc109 hc110
theorem hok108 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨281, none, 1, none⟩, ⟨138, none, 1, none⟩] hc108 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨281, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 281 hc109 hc110 (by decide) hok109 hok110

def hc106 : HCert := HCert.splitP 4 280 hc107 hc108
theorem hok106 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨280, none, 1, none⟩, ⟨138, none, 1, none⟩] hc106 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨280, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 280 hc107 hc108 (by decide) hok107 hok108

def hc104 : HCert := HCert.splitP 4 279 hc105 hc106
theorem hok104 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨277, none, 1, none⟩, ⟨138, none, 1, none⟩] hc104 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨277, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 279 hc105 hc106 (by decide) hok105 hok106

def hc102 : HCert := HCert.splitP 4 276 hc103 hc104
theorem hok102 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨276, none, 1, none⟩, ⟨138, none, 1, none⟩] hc102 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨276, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 276 hc103 hc104 (by decide) hok103 hok104

def hc100 : HCert := HCert.splitP 4 275 hc101 hc102
theorem hok100 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨271, none, 1, none⟩, ⟨138, none, 1, none⟩] hc100 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨271, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 275 hc101 hc102 (by decide) hok101 hok102

def hc98 : HCert := HCert.splitP 4 270 hc99 hc100
theorem hok98 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨270, none, 1, none⟩, ⟨138, none, 1, none⟩] hc98 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨270, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 270 hc99 hc100 (by decide) hok99 hok100

def hc96 : HCert := HCert.splitP 4 269 hc97 hc98
theorem hok96 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨269, none, 1, none⟩, ⟨138, none, 1, none⟩] hc96 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨269, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 269 hc97 hc98 (by decide) hok97 hok98

def hc94 : HCert := HCert.splitP 4 268 hc95 hc96
theorem hok94 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨268, none, 1, none⟩, ⟨138, none, 1, none⟩] hc94 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨268, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 268 hc95 hc96 (by decide) hok95 hok96

def hc92 : HCert := HCert.splitP 4 267 hc93 hc94
theorem hok92 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨263, none, 1, none⟩, ⟨138, none, 1, none⟩] hc92 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨263, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 267 hc93 hc94 (by decide) hok93 hok94

def hc90 : HCert := HCert.splitP 4 262 hc91 hc92
theorem hok90 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨262, none, 1, none⟩, ⟨138, none, 1, none⟩] hc90 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨262, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 262 hc91 hc92 (by decide) hok91 hok92

def hc88 : HCert := HCert.splitP 4 261 hc89 hc90
theorem hok88 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨257, none, 1, none⟩, ⟨138, none, 1, none⟩] hc88 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨257, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 261 hc89 hc90 (by decide) hok89 hok90

def hc86 : HCert := HCert.splitP 4 256 hc87 hc88
theorem hok86 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨256, none, 1, none⟩, ⟨138, none, 1, none⟩] hc86 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨256, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 256 hc87 hc88 (by decide) hok87 hok88

def hc84 : HCert := HCert.splitP 4 255 hc85 hc86
theorem hok84 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨251, none, 1, none⟩, ⟨138, none, 1, none⟩] hc84 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨251, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 255 hc85 hc86 (by decide) hok85 hok86

def hc82 : HCert := HCert.splitP 4 250 hc83 hc84
theorem hok82 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨250, none, 1, none⟩, ⟨138, none, 1, none⟩] hc82 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨250, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 250 hc83 hc84 (by decide) hok83 hok84

def hc80 : HCert := HCert.splitP 4 249 hc81 hc82
theorem hok80 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨241, none, 1, none⟩, ⟨138, none, 1, none⟩] hc80 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨241, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 249 hc81 hc82 (by decide) hok81 hok82

def hc78 : HCert := HCert.splitP 4 240 hc79 hc80
theorem hok78 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨240, none, 1, none⟩, ⟨138, none, 1, none⟩] hc78 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨240, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 240 hc79 hc80 (by decide) hok79 hok80

def hc76 : HCert := HCert.splitP 4 239 hc77 hc78
theorem hok76 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨239, none, 1, none⟩, ⟨138, none, 1, none⟩] hc76 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨239, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 239 hc77 hc78 (by decide) hok77 hok78

def hc74 : HCert := HCert.splitP 4 238 hc75 hc76
theorem hok74 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨238, none, 1, none⟩, ⟨138, none, 1, none⟩] hc74 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨238, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 238 hc75 hc76 (by decide) hok75 hok76

def hc72 : HCert := HCert.splitP 4 237 hc73 hc74
theorem hok72 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨233, none, 1, none⟩, ⟨138, none, 1, none⟩] hc72 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨233, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 237 hc73 hc74 (by decide) hok73 hok74

def hc70 : HCert := HCert.splitP 4 232 hc71 hc72
theorem hok70 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨232, none, 1, none⟩, ⟨138, none, 1, none⟩] hc70 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨232, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 232 hc71 hc72 (by decide) hok71 hok72

def hc68 : HCert := HCert.splitP 4 231 hc69 hc70
theorem hok68 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨229, none, 1, none⟩, ⟨138, none, 1, none⟩] hc68 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨229, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 231 hc69 hc70 (by decide) hok69 hok70

def hc66 : HCert := HCert.splitP 4 228 hc67 hc68
theorem hok66 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨228, none, 1, none⟩, ⟨138, none, 1, none⟩] hc66 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨228, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 228 hc67 hc68 (by decide) hok67 hok68

def hc64 : HCert := HCert.splitP 4 227 hc65 hc66
theorem hok64 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨227, none, 1, none⟩, ⟨138, none, 1, none⟩] hc64 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨227, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 227 hc65 hc66 (by decide) hok65 hok66

def hc62 : HCert := HCert.splitP 4 226 hc63 hc64
theorem hok62 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨226, none, 1, none⟩, ⟨138, none, 1, none⟩] hc62 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨226, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 226 hc63 hc64 (by decide) hok63 hok64

def hc60 : HCert := HCert.splitP 4 225 hc61 hc62
theorem hok60 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨223, none, 1, none⟩, ⟨138, none, 1, none⟩] hc60 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨223, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 225 hc61 hc62 (by decide) hok61 hok62

def hc58 : HCert := HCert.splitP 4 222 hc59 hc60
theorem hok58 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨222, none, 1, none⟩, ⟨138, none, 1, none⟩] hc58 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨222, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 222 hc59 hc60 (by decide) hok59 hok60

def hc56 : HCert := HCert.splitP 4 221 hc57 hc58
theorem hok56 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨211, none, 1, none⟩, ⟨138, none, 1, none⟩] hc56 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨211, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 221 hc57 hc58 (by decide) hok57 hok58

def hc54 : HCert := HCert.splitP 4 210 hc55 hc56
theorem hok54 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨210, none, 1, none⟩, ⟨138, none, 1, none⟩] hc54 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨210, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 210 hc55 hc56 (by decide) hok55 hok56

def hc52 : HCert := HCert.splitP 4 209 hc53 hc54
theorem hok52 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨199, none, 1, none⟩, ⟨138, none, 1, none⟩] hc52 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨199, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 209 hc53 hc54 (by decide) hok53 hok54

def hc50 : HCert := HCert.splitP 4 198 hc51 hc52
theorem hok50 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨198, none, 1, none⟩, ⟨138, none, 1, none⟩] hc50 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨198, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 198 hc51 hc52 (by decide) hok51 hok52

def hc48 : HCert := HCert.splitP 4 197 hc49 hc50
theorem hok48 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨197, none, 1, none⟩, ⟨138, none, 1, none⟩] hc48 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨197, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 197 hc49 hc50 (by decide) hok49 hok50

def hc46 : HCert := HCert.splitP 4 196 hc47 hc48
theorem hok46 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨196, none, 1, none⟩, ⟨138, none, 1, none⟩] hc46 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨196, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 196 hc47 hc48 (by decide) hok47 hok48

def hc44 : HCert := HCert.splitP 4 195 hc45 hc46
theorem hok44 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨193, none, 1, none⟩, ⟨138, none, 1, none⟩] hc44 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨193, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 195 hc45 hc46 (by decide) hok45 hok46

def hc42 : HCert := HCert.splitP 4 192 hc43 hc44
theorem hok42 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨192, none, 1, none⟩, ⟨138, none, 1, none⟩] hc42 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨192, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 192 hc43 hc44 (by decide) hok43 hok44

def hc40 : HCert := HCert.splitP 4 191 hc41 hc42
theorem hok40 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨191, none, 1, none⟩, ⟨138, none, 1, none⟩] hc40 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨191, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 191 hc41 hc42 (by decide) hok41 hok42

def hc38 : HCert := HCert.splitP 4 190 hc39 hc40
theorem hok38 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨190, none, 1, none⟩, ⟨138, none, 1, none⟩] hc38 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨190, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 190 hc39 hc40 (by decide) hok39 hok40

def hc36 : HCert := HCert.splitP 4 189 hc37 hc38
theorem hok36 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨181, none, 1, none⟩, ⟨138, none, 1, none⟩] hc36 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨181, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 189 hc37 hc38 (by decide) hok37 hok38

def hc34 : HCert := HCert.splitP 4 180 hc35 hc36
theorem hok34 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨180, none, 1, none⟩, ⟨138, none, 1, none⟩] hc34 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨180, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 180 hc35 hc36 (by decide) hok35 hok36

def hc32 : HCert := HCert.splitP 4 179 hc33 hc34
theorem hok32 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨179, none, 1, none⟩, ⟨138, none, 1, none⟩] hc32 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨179, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 179 hc33 hc34 (by decide) hok33 hok34

def hc30 : HCert := HCert.splitP 4 178 hc31 hc32
theorem hok30 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨178, none, 1, none⟩, ⟨138, none, 1, none⟩] hc30 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨178, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 178 hc31 hc32 (by decide) hok31 hok32

def hc28 : HCert := HCert.splitP 4 177 hc29 hc30
theorem hok28 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨173, none, 1, none⟩, ⟨138, none, 1, none⟩] hc28 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨173, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 177 hc29 hc30 (by decide) hok29 hok30

def hc26 : HCert := HCert.splitP 4 172 hc27 hc28
theorem hok26 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨172, none, 1, none⟩, ⟨138, none, 1, none⟩] hc26 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨172, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 172 hc27 hc28 (by decide) hok27 hok28

def hc24 : HCert := HCert.splitP 4 171 hc25 hc26
theorem hok24 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨167, none, 1, none⟩, ⟨138, none, 1, none⟩] hc24 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨167, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 171 hc25 hc26 (by decide) hok25 hok26

def hc22 : HCert := HCert.splitP 4 166 hc23 hc24
theorem hok22 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨166, none, 1, none⟩, ⟨138, none, 1, none⟩] hc22 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨166, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 166 hc23 hc24 (by decide) hok23 hok24

def hc20 : HCert := HCert.splitP 4 165 hc21 hc22
theorem hok20 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨163, none, 1, none⟩, ⟨138, none, 1, none⟩] hc20 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨163, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 165 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 4 162 hc19 hc20
theorem hok18 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨162, none, 1, none⟩, ⟨138, none, 1, none⟩] hc18 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨162, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 162 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 4 161 hc17 hc18
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨157, none, 1, none⟩, ⟨138, none, 1, none⟩] hc16 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨157, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 161 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 4 156 hc15 hc16
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨156, none, 1, none⟩, ⟨138, none, 1, none⟩] hc14 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨156, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 156 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 4 155 hc13 hc14
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨151, none, 1, none⟩, ⟨138, none, 1, none⟩] hc12 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨151, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 155 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 4 150 hc11 hc12
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨150, none, 1, none⟩, ⟨138, none, 1, none⟩] hc10 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨150, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 150 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 4 149 hc9 hc10
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨149, none, 1, none⟩, ⟨138, none, 1, none⟩] hc8 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨149, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 149 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 4 148 hc7 hc8
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨148, none, 1, none⟩, ⟨138, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨148, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 148 hc7 hc8 (by decide) hok7 hok8

def hc4 : HCert := HCert.splitP 4 147 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨139, none, 1, none⟩, ⟨138, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨139, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 147 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 4 138 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨138, none, 1, none⟩, ⟨138, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨138, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 138 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 4 137 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨137, none, 1, none⟩, ⟨138, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨137, none, 1, none⟩, ⟨138, none, 1, none⟩] 4 137 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨137, none, 1, none⟩, ⟨138, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R08Box

#print axioms LibAOmega6Q5R08Box.cert_ok

#print axioms LibAOmega6Q5R08Box.hok1
#print axioms LibAOmega6Q5R08Box.hok3
#print axioms LibAOmega6Q5R08Box.hok5
#print axioms LibAOmega6Q5R08Box.hok7
#print axioms LibAOmega6Q5R08Box.hok9
#print axioms LibAOmega6Q5R08Box.hok11
#print axioms LibAOmega6Q5R08Box.hok13
#print axioms LibAOmega6Q5R08Box.hok15
#print axioms LibAOmega6Q5R08Box.hok17
#print axioms LibAOmega6Q5R08Box.hok19
#print axioms LibAOmega6Q5R08Box.hok21
#print axioms LibAOmega6Q5R08Box.hok23
#print axioms LibAOmega6Q5R08Box.hok25
#print axioms LibAOmega6Q5R08Box.hok27
#print axioms LibAOmega6Q5R08Box.hok29
#print axioms LibAOmega6Q5R08Box.hok31
#print axioms LibAOmega6Q5R08Box.hok33
#print axioms LibAOmega6Q5R08Box.hok35
#print axioms LibAOmega6Q5R08Box.hok37
#print axioms LibAOmega6Q5R08Box.hok39
#print axioms LibAOmega6Q5R08Box.hok41
#print axioms LibAOmega6Q5R08Box.hok43
#print axioms LibAOmega6Q5R08Box.hok45
#print axioms LibAOmega6Q5R08Box.hok47
#print axioms LibAOmega6Q5R08Box.hok49
#print axioms LibAOmega6Q5R08Box.hok51
#print axioms LibAOmega6Q5R08Box.hok53
#print axioms LibAOmega6Q5R08Box.hok55
#print axioms LibAOmega6Q5R08Box.hok57
#print axioms LibAOmega6Q5R08Box.hok59
#print axioms LibAOmega6Q5R08Box.hok61
#print axioms LibAOmega6Q5R08Box.hok63
#print axioms LibAOmega6Q5R08Box.hok65
#print axioms LibAOmega6Q5R08Box.hok67
#print axioms LibAOmega6Q5R08Box.hok69
#print axioms LibAOmega6Q5R08Box.hok71
#print axioms LibAOmega6Q5R08Box.hok73
#print axioms LibAOmega6Q5R08Box.hok75
#print axioms LibAOmega6Q5R08Box.hok77
#print axioms LibAOmega6Q5R08Box.hok79
#print axioms LibAOmega6Q5R08Box.hok81
#print axioms LibAOmega6Q5R08Box.hok83
#print axioms LibAOmega6Q5R08Box.hok85
#print axioms LibAOmega6Q5R08Box.hok87
#print axioms LibAOmega6Q5R08Box.hok89
#print axioms LibAOmega6Q5R08Box.hok91
#print axioms LibAOmega6Q5R08Box.hok93
#print axioms LibAOmega6Q5R08Box.hok95
#print axioms LibAOmega6Q5R08Box.hok97
#print axioms LibAOmega6Q5R08Box.hok99
#print axioms LibAOmega6Q5R08Box.hok101
#print axioms LibAOmega6Q5R08Box.hok103
#print axioms LibAOmega6Q5R08Box.hok105
#print axioms LibAOmega6Q5R08Box.hok107
#print axioms LibAOmega6Q5R08Box.hok109
#print axioms LibAOmega6Q5R08Box.hok111
#print axioms LibAOmega6Q5R08Box.hok113
#print axioms LibAOmega6Q5R08Box.hok115
#print axioms LibAOmega6Q5R08Box.hok117
#print axioms LibAOmega6Q5R08Box.hok119
#print axioms LibAOmega6Q5R08Box.hok121
#print axioms LibAOmega6Q5R08Box.hok123
#print axioms LibAOmega6Q5R08Box.hok125
#print axioms LibAOmega6Q5R08Box.hok127
#print axioms LibAOmega6Q5R08Box.hok129
#print axioms LibAOmega6Q5R08Box.hok131
#print axioms LibAOmega6Q5R08Box.hok133
#print axioms LibAOmega6Q5R08Box.hok135
#print axioms LibAOmega6Q5R08Box.hok137
#print axioms LibAOmega6Q5R08Box.hok139
#print axioms LibAOmega6Q5R08Box.hok141
#print axioms LibAOmega6Q5R08Box.hok143
#print axioms LibAOmega6Q5R08Box.hok145
#print axioms LibAOmega6Q5R08Box.hok147
#print axioms LibAOmega6Q5R08Box.hok149
#print axioms LibAOmega6Q5R08Box.hok151
#print axioms LibAOmega6Q5R08Box.hok153
#print axioms LibAOmega6Q5R08Box.hok155
#print axioms LibAOmega6Q5R08Box.hok157
#print axioms LibAOmega6Q5R08Box.hok162
#print axioms LibAOmega6Q5R08Box.hok166
#print axioms LibAOmega6Q5R08Box.hok168
#print axioms LibAOmega6Q5R08Box.hok170
#print axioms LibAOmega6Q5R08Box.hok173
#print axioms LibAOmega6Q5R08Box.hok175
#print axioms LibAOmega6Q5R08Box.hok177
#print axioms LibAOmega6Q5R08Box.hok179
#print axioms LibAOmega6Q5R08Box.hok181
#print axioms LibAOmega6Q5R08Box.hok183
#print axioms LibAOmega6Q5R08Box.hok185
#print axioms LibAOmega6Q5R08Box.hok187
#print axioms LibAOmega6Q5R08Box.hok189
#print axioms LibAOmega6Q5R08Box.hok191
#print axioms LibAOmega6Q5R08Box.hok193
#print axioms LibAOmega6Q5R08Box.hok195
#print axioms LibAOmega6Q5R08Box.hok197
#print axioms LibAOmega6Q5R08Box.hok199
#print axioms LibAOmega6Q5R08Box.hok201
#print axioms LibAOmega6Q5R08Box.hok204
#print axioms LibAOmega6Q5R08Box.hok206
#print axioms LibAOmega6Q5R08Box.hok208
#print axioms LibAOmega6Q5R08Box.hok210
#print axioms LibAOmega6Q5R08Box.hok212
#print axioms LibAOmega6Q5R08Box.hok214
#print axioms LibAOmega6Q5R08Box.hok216
#print axioms LibAOmega6Q5R08Box.hok218
#print axioms LibAOmega6Q5R08Box.hok220
#print axioms LibAOmega6Q5R08Box.hok222
#print axioms LibAOmega6Q5R08Box.hok224
#print axioms LibAOmega6Q5R08Box.hok226
#print axioms LibAOmega6Q5R08Box.hok228
#print axioms LibAOmega6Q5R08Box.hok230
#print axioms LibAOmega6Q5R08Box.hok232
#print axioms LibAOmega6Q5R08Box.hok236
#print axioms LibAOmega6Q5R08Box.hok237
#print axioms LibAOmega6Q5R08Box.hok238
#print axioms LibAOmega6Q5R08Box.hok239
#print axioms LibAOmega6Q5R08Box.hok241
#print axioms LibAOmega6Q5R08Box.hok243
#print axioms LibAOmega6Q5R08Box.hok245
#print axioms LibAOmega6Q5R08Box.hok247
#print axioms LibAOmega6Q5R08Box.hok249
#print axioms LibAOmega6Q5R08Box.hok251
#print axioms LibAOmega6Q5R08Box.hok253
#print axioms LibAOmega6Q5R08Box.hok255
#print axioms LibAOmega6Q5R08Box.hok257
#print axioms LibAOmega6Q5R08Box.hok259
#print axioms LibAOmega6Q5R08Box.hok261
#print axioms LibAOmega6Q5R08Box.hok263
#print axioms LibAOmega6Q5R08Box.hok265
#print axioms LibAOmega6Q5R08Box.hok267
#print axioms LibAOmega6Q5R08Box.hok269
#print axioms LibAOmega6Q5R08Box.hok271
#print axioms LibAOmega6Q5R08Box.hok273
#print axioms LibAOmega6Q5R08Box.hok275
#print axioms LibAOmega6Q5R08Box.hok279
#print axioms LibAOmega6Q5R08Box.hok280
#print axioms LibAOmega6Q5R08Box.hok281
#print axioms LibAOmega6Q5R08Box.hok282
#print axioms LibAOmega6Q5R08Box.hok283
#print axioms LibAOmega6Q5R08Box.hok285
#print axioms LibAOmega6Q5R08Box.hok287
#print axioms LibAOmega6Q5R08Box.hok289
#print axioms LibAOmega6Q5R08Box.hok291
#print axioms LibAOmega6Q5R08Box.hok293
#print axioms LibAOmega6Q5R08Box.hok295
#print axioms LibAOmega6Q5R08Box.hok297
#print axioms LibAOmega6Q5R08Box.hok299
#print axioms LibAOmega6Q5R08Box.hok301
#print axioms LibAOmega6Q5R08Box.hok303
#print axioms LibAOmega6Q5R08Box.hok305
#print axioms LibAOmega6Q5R08Box.hok307
#print axioms LibAOmega6Q5R08Box.hok309
#print axioms LibAOmega6Q5R08Box.hok311
#print axioms LibAOmega6Q5R08Box.hok313
#print axioms LibAOmega6Q5R08Box.hok315
#print axioms LibAOmega6Q5R08Box.hok317
#print axioms LibAOmega6Q5R08Box.hok319
#print axioms LibAOmega6Q5R08Box.hok321
#print axioms LibAOmega6Q5R08Box.hok323
#print axioms LibAOmega6Q5R08Box.hok325
#print axioms LibAOmega6Q5R08Box.hok327
#print axioms LibAOmega6Q5R08Box.hok329
#print axioms LibAOmega6Q5R08Box.hok331
#print axioms LibAOmega6Q5R08Box.hok332
#print axioms LibAOmega6Q5R08Box.hok160
#print axioms LibAOmega6Q5R08Box.hok159
#print axioms LibAOmega6Q5R08Box.hok235
#print axioms LibAOmega6Q5R08Box.hok234
#print axioms LibAOmega6Q5R08Box.hok233
#print axioms LibAOmega6Q5R08Box.hok231
#print axioms LibAOmega6Q5R08Box.hok229
#print axioms LibAOmega6Q5R08Box.hok227
#print axioms LibAOmega6Q5R08Box.hok225
#print axioms LibAOmega6Q5R08Box.hok223
#print axioms LibAOmega6Q5R08Box.hok221
#print axioms LibAOmega6Q5R08Box.hok219
#print axioms LibAOmega6Q5R08Box.hok217
#print axioms LibAOmega6Q5R08Box.hok215
#print axioms LibAOmega6Q5R08Box.hok213
#print axioms LibAOmega6Q5R08Box.hok211
#print axioms LibAOmega6Q5R08Box.hok209
#print axioms LibAOmega6Q5R08Box.hok207
#print axioms LibAOmega6Q5R08Box.hok205
#print axioms LibAOmega6Q5R08Box.hok203
#print axioms LibAOmega6Q5R08Box.hok278
#print axioms LibAOmega6Q5R08Box.hok277
#print axioms LibAOmega6Q5R08Box.hok276
#print axioms LibAOmega6Q5R08Box.hok274
#print axioms LibAOmega6Q5R08Box.hok272
#print axioms LibAOmega6Q5R08Box.hok270
#print axioms LibAOmega6Q5R08Box.hok268
#print axioms LibAOmega6Q5R08Box.hok266
#print axioms LibAOmega6Q5R08Box.hok264
#print axioms LibAOmega6Q5R08Box.hok262
#print axioms LibAOmega6Q5R08Box.hok260
#print axioms LibAOmega6Q5R08Box.hok258
#print axioms LibAOmega6Q5R08Box.hok256
#print axioms LibAOmega6Q5R08Box.hok254
#print axioms LibAOmega6Q5R08Box.hok252
#print axioms LibAOmega6Q5R08Box.hok250
#print axioms LibAOmega6Q5R08Box.hok248
#print axioms LibAOmega6Q5R08Box.hok246
#print axioms LibAOmega6Q5R08Box.hok244
#print axioms LibAOmega6Q5R08Box.hok242
#print axioms LibAOmega6Q5R08Box.hok240
#print axioms LibAOmega6Q5R08Box.hok202
#print axioms LibAOmega6Q5R08Box.hok200
#print axioms LibAOmega6Q5R08Box.hok198
#print axioms LibAOmega6Q5R08Box.hok196
#print axioms LibAOmega6Q5R08Box.hok194
#print axioms LibAOmega6Q5R08Box.hok192
#print axioms LibAOmega6Q5R08Box.hok190
#print axioms LibAOmega6Q5R08Box.hok188
#print axioms LibAOmega6Q5R08Box.hok186
#print axioms LibAOmega6Q5R08Box.hok184
#print axioms LibAOmega6Q5R08Box.hok182
#print axioms LibAOmega6Q5R08Box.hok180
#print axioms LibAOmega6Q5R08Box.hok178
#print axioms LibAOmega6Q5R08Box.hok176
#print axioms LibAOmega6Q5R08Box.hok174
#print axioms LibAOmega6Q5R08Box.hok172
#print axioms LibAOmega6Q5R08Box.hok171
#print axioms LibAOmega6Q5R08Box.hok169
#print axioms LibAOmega6Q5R08Box.hok167
#print axioms LibAOmega6Q5R08Box.hok165
#print axioms LibAOmega6Q5R08Box.hok164
#print axioms LibAOmega6Q5R08Box.hok330
#print axioms LibAOmega6Q5R08Box.hok328
#print axioms LibAOmega6Q5R08Box.hok326
#print axioms LibAOmega6Q5R08Box.hok324
#print axioms LibAOmega6Q5R08Box.hok322
#print axioms LibAOmega6Q5R08Box.hok320
#print axioms LibAOmega6Q5R08Box.hok318
#print axioms LibAOmega6Q5R08Box.hok316
#print axioms LibAOmega6Q5R08Box.hok314
#print axioms LibAOmega6Q5R08Box.hok312
#print axioms LibAOmega6Q5R08Box.hok310
#print axioms LibAOmega6Q5R08Box.hok308
#print axioms LibAOmega6Q5R08Box.hok306
#print axioms LibAOmega6Q5R08Box.hok304
#print axioms LibAOmega6Q5R08Box.hok302
#print axioms LibAOmega6Q5R08Box.hok300
#print axioms LibAOmega6Q5R08Box.hok298
#print axioms LibAOmega6Q5R08Box.hok296
#print axioms LibAOmega6Q5R08Box.hok294
#print axioms LibAOmega6Q5R08Box.hok292
#print axioms LibAOmega6Q5R08Box.hok290
#print axioms LibAOmega6Q5R08Box.hok288
#print axioms LibAOmega6Q5R08Box.hok286
#print axioms LibAOmega6Q5R08Box.hok284
#print axioms LibAOmega6Q5R08Box.hok163
#print axioms LibAOmega6Q5R08Box.hok161
#print axioms LibAOmega6Q5R08Box.hok158
#print axioms LibAOmega6Q5R08Box.hok156
#print axioms LibAOmega6Q5R08Box.hok154
#print axioms LibAOmega6Q5R08Box.hok152
#print axioms LibAOmega6Q5R08Box.hok150
#print axioms LibAOmega6Q5R08Box.hok148
#print axioms LibAOmega6Q5R08Box.hok146
#print axioms LibAOmega6Q5R08Box.hok144
#print axioms LibAOmega6Q5R08Box.hok142
#print axioms LibAOmega6Q5R08Box.hok140
#print axioms LibAOmega6Q5R08Box.hok138
#print axioms LibAOmega6Q5R08Box.hok136
#print axioms LibAOmega6Q5R08Box.hok134
#print axioms LibAOmega6Q5R08Box.hok132
#print axioms LibAOmega6Q5R08Box.hok130
#print axioms LibAOmega6Q5R08Box.hok128
#print axioms LibAOmega6Q5R08Box.hok126
#print axioms LibAOmega6Q5R08Box.hok124
#print axioms LibAOmega6Q5R08Box.hok122
#print axioms LibAOmega6Q5R08Box.hok120
#print axioms LibAOmega6Q5R08Box.hok118
#print axioms LibAOmega6Q5R08Box.hok116
#print axioms LibAOmega6Q5R08Box.hok114
#print axioms LibAOmega6Q5R08Box.hok112
#print axioms LibAOmega6Q5R08Box.hok110
#print axioms LibAOmega6Q5R08Box.hok108
#print axioms LibAOmega6Q5R08Box.hok106
#print axioms LibAOmega6Q5R08Box.hok104
#print axioms LibAOmega6Q5R08Box.hok102
#print axioms LibAOmega6Q5R08Box.hok100
#print axioms LibAOmega6Q5R08Box.hok98
#print axioms LibAOmega6Q5R08Box.hok96
#print axioms LibAOmega6Q5R08Box.hok94
#print axioms LibAOmega6Q5R08Box.hok92
#print axioms LibAOmega6Q5R08Box.hok90
#print axioms LibAOmega6Q5R08Box.hok88
#print axioms LibAOmega6Q5R08Box.hok86
#print axioms LibAOmega6Q5R08Box.hok84
#print axioms LibAOmega6Q5R08Box.hok82
#print axioms LibAOmega6Q5R08Box.hok80
#print axioms LibAOmega6Q5R08Box.hok78
#print axioms LibAOmega6Q5R08Box.hok76
#print axioms LibAOmega6Q5R08Box.hok74
#print axioms LibAOmega6Q5R08Box.hok72
#print axioms LibAOmega6Q5R08Box.hok70
#print axioms LibAOmega6Q5R08Box.hok68
#print axioms LibAOmega6Q5R08Box.hok66
#print axioms LibAOmega6Q5R08Box.hok64
#print axioms LibAOmega6Q5R08Box.hok62
#print axioms LibAOmega6Q5R08Box.hok60
#print axioms LibAOmega6Q5R08Box.hok58
#print axioms LibAOmega6Q5R08Box.hok56
#print axioms LibAOmega6Q5R08Box.hok54
#print axioms LibAOmega6Q5R08Box.hok52
#print axioms LibAOmega6Q5R08Box.hok50
#print axioms LibAOmega6Q5R08Box.hok48
#print axioms LibAOmega6Q5R08Box.hok46
#print axioms LibAOmega6Q5R08Box.hok44
#print axioms LibAOmega6Q5R08Box.hok42
#print axioms LibAOmega6Q5R08Box.hok40
#print axioms LibAOmega6Q5R08Box.hok38
#print axioms LibAOmega6Q5R08Box.hok36
#print axioms LibAOmega6Q5R08Box.hok34
#print axioms LibAOmega6Q5R08Box.hok32
#print axioms LibAOmega6Q5R08Box.hok30
#print axioms LibAOmega6Q5R08Box.hok28
#print axioms LibAOmega6Q5R08Box.hok26
#print axioms LibAOmega6Q5R08Box.hok24
#print axioms LibAOmega6Q5R08Box.hok22
#print axioms LibAOmega6Q5R08Box.hok20
#print axioms LibAOmega6Q5R08Box.hok18
#print axioms LibAOmega6Q5R08Box.hok16
#print axioms LibAOmega6Q5R08Box.hok14
#print axioms LibAOmega6Q5R08Box.hok12
#print axioms LibAOmega6Q5R08Box.hok10
#print axioms LibAOmega6Q5R08Box.hok8
#print axioms LibAOmega6Q5R08Box.hok6
#print axioms LibAOmega6Q5R08Box.hok4
#print axioms LibAOmega6Q5R08Box.hok2
#print axioms LibAOmega6Q5R08Box.hok0
