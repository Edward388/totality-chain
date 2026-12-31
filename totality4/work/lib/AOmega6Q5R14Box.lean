/-
  lib/AOmega6Q5R14Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R14 above the chunks (85 inner nodes, 0 holes, 85 chunks in 6 modules, 109098 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R14C00
import lib.AOmega6Q5R14C01
import lib.AOmega6Q5R14C02
import lib.AOmega6Q5R14C03
import lib.AOmega6Q5R14C04
import lib.AOmega6Q5R14C05

set_option maxRecDepth 100000

namespace LibAOmega6Q5R14Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R14C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨167, (some 171), 1, none⟩, ⟨168, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R14C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R14C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨168, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R14C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R14C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨173, (some 177), 1, none⟩, ⟨168, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R14C00.ok5

def hc7 : HCert := HCert.base LibAOmega6Q5R14C00.c7
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨168, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q5R14C00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q5R14C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨179, (some 179), 1, none⟩, ⟨168, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R14C00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q5R14C00.c11
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨168, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5R14C00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5R14C00.c13
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨181, (some 189), 1, none⟩, ⟨168, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5R14C00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q5R14C00.c15
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨168, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q5R14C00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q5R14C00.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨168, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R14C00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q5R14C00.c19
theorem hok19 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨168, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q5R14C00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q5R14C00.c21
theorem hok21 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨168, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q5R14C00.ok21

def hc23 : HCert := HCert.base LibAOmega6Q5R14C00.c23
theorem hok23 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨168, none, 1, none⟩] hc23 = true := base_okH LibAOmega6Q5R14C00.ok23

def hc25 : HCert := HCert.base LibAOmega6Q5R14C00.c25
theorem hok25 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨197, (some 197), 1, none⟩, ⟨168, none, 1, none⟩] hc25 = true := base_okH LibAOmega6Q5R14C00.ok25

def hc27 : HCert := HCert.base LibAOmega6Q5R14C00.c27
theorem hok27 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨168, none, 1, none⟩] hc27 = true := base_okH LibAOmega6Q5R14C00.ok27

def hc29 : HCert := HCert.base LibAOmega6Q5R14C00.c29
theorem hok29 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨199, (some 209), 1, none⟩, ⟨168, none, 1, none⟩] hc29 = true := base_okH LibAOmega6Q5R14C00.ok29

def hc31 : HCert := HCert.base LibAOmega6Q5R14C00.c31
theorem hok31 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨210, (some 210), 1, none⟩, ⟨168, none, 1, none⟩] hc31 = true := base_okH LibAOmega6Q5R14C00.ok31

def hc33 : HCert := HCert.base LibAOmega6Q5R14C00.c33
theorem hok33 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨211, (some 221), 1, none⟩, ⟨168, none, 1, none⟩] hc33 = true := base_okH LibAOmega6Q5R14C00.ok33

def hc35 : HCert := HCert.base LibAOmega6Q5R14C00.c35
theorem hok35 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨222, (some 222), 1, none⟩, ⟨168, none, 1, none⟩] hc35 = true := base_okH LibAOmega6Q5R14C00.ok35

def hc37 : HCert := HCert.base LibAOmega6Q5R14C00.c37
theorem hok37 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨223, (some 225), 1, none⟩, ⟨168, none, 1, none⟩] hc37 = true := base_okH LibAOmega6Q5R14C00.ok37

def hc39 : HCert := HCert.base LibAOmega6Q5R14C00.c39
theorem hok39 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨168, none, 1, none⟩] hc39 = true := base_okH LibAOmega6Q5R14C00.ok39

def hc41 : HCert := HCert.base LibAOmega6Q5R14C00.c41
theorem hok41 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨227, (some 227), 1, none⟩, ⟨168, none, 1, none⟩] hc41 = true := base_okH LibAOmega6Q5R14C00.ok41

def hc43 : HCert := HCert.base LibAOmega6Q5R14C00.c43
theorem hok43 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨228, (some 228), 1, none⟩, ⟨168, none, 1, none⟩] hc43 = true := base_okH LibAOmega6Q5R14C00.ok43

def hc45 : HCert := HCert.base LibAOmega6Q5R14C00.c45
theorem hok45 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨229, (some 231), 1, none⟩, ⟨168, none, 1, none⟩] hc45 = true := base_okH LibAOmega6Q5R14C00.ok45

def hc47 : HCert := HCert.base LibAOmega6Q5R14C00.c47
theorem hok47 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨168, none, 1, none⟩] hc47 = true := base_okH LibAOmega6Q5R14C00.ok47

def hc49 : HCert := HCert.base LibAOmega6Q5R14C00.c49
theorem hok49 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨233, (some 237), 1, none⟩, ⟨168, none, 1, none⟩] hc49 = true := base_okH LibAOmega6Q5R14C00.ok49

def hc51 : HCert := HCert.base LibAOmega6Q5R14C00.c51
theorem hok51 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨168, none, 1, none⟩] hc51 = true := base_okH LibAOmega6Q5R14C00.ok51

def hc53 : HCert := HCert.base LibAOmega6Q5R14C00.c53
theorem hok53 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨239, (some 239), 1, none⟩, ⟨168, none, 1, none⟩] hc53 = true := base_okH LibAOmega6Q5R14C00.ok53

def hc55 : HCert := HCert.base LibAOmega6Q5R14C00.c55
theorem hok55 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨168, none, 1, none⟩] hc55 = true := base_okH LibAOmega6Q5R14C00.ok55

def hc57 : HCert := HCert.base LibAOmega6Q5R14C00.c57
theorem hok57 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨241, (some 249), 1, none⟩, ⟨168, none, 1, none⟩] hc57 = true := base_okH LibAOmega6Q5R14C00.ok57

def hc61 : HCert := HCert.base LibAOmega6Q5R14C00.c61
theorem hok61 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨251, (some 255), 1, none⟩] hc61 = true := base_okH LibAOmega6Q5R14C00.ok61

def hc63 : HCert := HCert.base LibAOmega6Q5R14C00.c63
theorem hok63 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨256, none, 1, none⟩] hc63 = true := base_okH LibAOmega6Q5R14C00.ok63

def hc65 : HCert := HCert.base LibAOmega6Q5R14C00.c65
theorem hok65 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, (some 1)⟩, ⟨166, (some 166), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨256, none, 1, none⟩] hc65 = true := base_okH LibAOmega6Q5R14C00.ok65

def hc67 : HCert := HCert.base LibAOmega6Q5R14C00.c67
theorem hok67 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨166, (some 166), 1, (some 1)⟩, ⟨250, (some 250), 1, none⟩, ⟨256, none, 1, none⟩] hc67 = true := base_okH LibAOmega6Q5R14C00.ok67

def hc69 : HCert := HCert.base LibAOmega6Q5R14C00.c69
theorem hok69 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨250, (some 250), 1, (some 1)⟩, ⟨256, none, 1, none⟩] hc69 = true := base_okH LibAOmega6Q5R14C00.ok69

def hc72 : HCert := HCert.base LibAOmega6Q5R14C00.c72
theorem hok72 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] hc72 = true := base_okH LibAOmega6Q5R14C00.ok72

def hc74 : HCert := HCert.base LibAOmega6Q5R14C00.c74
theorem hok74 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] hc74 = true := base_okH LibAOmega6Q5R14C00.ok74

def hc76 : HCert := HCert.base LibAOmega6Q5R14C00.c76
theorem hok76 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, (some 2)⟩, ⟨166, (some 166), 2, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] hc76 = true := base_okH LibAOmega6Q5R14C00.ok76

def hc78 : HCert := HCert.base LibAOmega6Q5R14C00.c78
theorem hok78 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, (some 3)⟩, ⟨166, (some 166), 2, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] hc78 = true := base_okH LibAOmega6Q5R14C00.ok78

def hc80 : HCert := HCert.base LibAOmega6Q5R14C00.c80
theorem hok80 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨166, (some 166), 2, (some 2)⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] hc80 = true := base_okH LibAOmega6Q5R14C00.ok80

def hc82 : HCert := HCert.base LibAOmega6Q5R14C00.c82
theorem hok82 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨166, (some 166), 3, (some 3)⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] hc82 = true := base_okH LibAOmega6Q5R14C00.ok82

def hc84 : HCert := HCert.base LibAOmega6Q5R14C00.c84
theorem hok84 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨250, (some 250), 2, (some 2)⟩, ⟨256, none, 1, none⟩] hc84 = true := base_okH LibAOmega6Q5R14C00.ok84

def hc86 : HCert := HCert.base LibAOmega6Q5R14C00.c86
theorem hok86 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨250, (some 250), 3, (some 3)⟩, ⟨256, none, 1, none⟩] hc86 = true := base_okH LibAOmega6Q5R14C00.ok86

def hc88 : HCert := HCert.base LibAOmega6Q5R14C00.c88
theorem hok88 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] hc88 = true := base_okH LibAOmega6Q5R14C00.ok88

def hc90 : HCert := HCert.base LibAOmega6Q5R14C00.c90
theorem hok90 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] hc90 = true := base_okH LibAOmega6Q5R14C00.ok90

def hc92 : HCert := HCert.base LibAOmega6Q5R14C00.c92
theorem hok92 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, (some 4)⟩, ⟨166, (some 166), 4, none⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] hc92 = true := base_okH LibAOmega6Q5R14C00.ok92

def hc94 : HCert := HCert.base LibAOmega6Q5R14C00.c94
theorem hok94 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, (some 5)⟩, ⟨166, (some 166), 4, none⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] hc94 = true := base_okH LibAOmega6Q5R14C00.ok94

def hc96 : HCert := HCert.base LibAOmega6Q5R14C00.c96
theorem hok96 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨166, (some 166), 4, (some 4)⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] hc96 = true := base_okH LibAOmega6Q5R14C00.ok96

def hc98 : HCert := HCert.base LibAOmega6Q5R14C00.c98
theorem hok98 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨166, (some 166), 5, (some 5)⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] hc98 = true := base_okH LibAOmega6Q5R14C00.ok98

def hc100 : HCert := HCert.base LibAOmega6Q5R14C00.c100
theorem hok100 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨250, (some 250), 4, (some 4)⟩, ⟨256, none, 1, none⟩] hc100 = true := base_okH LibAOmega6Q5R14C00.ok100

def hc102 : HCert := HCert.base LibAOmega6Q5R14C00.c102
theorem hok102 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨250, (some 250), 5, (some 5)⟩, ⟨256, none, 1, none⟩] hc102 = true := base_okH LibAOmega6Q5R14C00.ok102

def hc104 : HCert := HCert.base LibAOmega6Q5R14C00.c104
theorem hok104 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] hc104 = true := base_okH LibAOmega6Q5R14C00.ok104

def hc106 : HCert := HCert.base LibAOmega6Q5R14C00.c106
theorem hok106 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] hc106 = true := base_okH LibAOmega6Q5R14C00.ok106

def hc108 : HCert := HCert.base LibAOmega6Q5R14C00.c108
theorem hok108 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, (some 6)⟩, ⟨166, (some 166), 6, none⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] hc108 = true := base_okH LibAOmega6Q5R14C00.ok108

def hc110 : HCert := HCert.base LibAOmega6Q5R14C00.c110
theorem hok110 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, (some 7)⟩, ⟨166, (some 166), 6, none⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] hc110 = true := base_okH LibAOmega6Q5R14C00.ok110

def hc112 : HCert := HCert.base LibAOmega6Q5R14C00.c112
theorem hok112 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 6, (some 6)⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] hc112 = true := base_okH LibAOmega6Q5R14C00.ok112

def hc114 : HCert := HCert.base LibAOmega6Q5R14C00.c114
theorem hok114 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 7, (some 7)⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] hc114 = true := base_okH LibAOmega6Q5R14C00.ok114

def hc117 : HCert := HCert.base LibAOmega6Q5R14C00.c117
theorem hok117 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨256, (some 513), 1, none⟩] hc117 = true := base_okH LibAOmega6Q5R14C00.ok117

def hc119 : HCert := HCert.base LibAOmega6Q5R14C00.c119
theorem hok119 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨514, (some 519), 1, none⟩] hc119 = true := base_okH LibAOmega6Q5R14C00.ok119

def hc121 : HCert := HCert.base LibAOmega6Q5R14C00.c121
theorem hok121 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨520, (some 1041), 1, none⟩] hc121 = true := base_okH LibAOmega6Q5R14C00.ok121

def hc123 : HCert := HCert.base LibAOmega6Q5R14C00.c123
theorem hok123 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨1042, (some 1047), 1, none⟩] hc123 = true := base_okH LibAOmega6Q5R14C00.ok123

def hc125 : HCert := HCert.base LibAOmega6Q5R14C00.c125
theorem hok125 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨1048, (some 2097), 1, none⟩] hc125 = true := base_okH LibAOmega6Q5R14C00.ok125

def hc127 : HCert := HCert.base LibAOmega6Q5R14C00.c127
theorem hok127 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨2098, (some 4197), 1, none⟩] hc127 = true := base_okH LibAOmega6Q5R14C00.ok127

def hc129 : HCert := HCert.base LibAOmega6Q5R14C00.c129
theorem hok129 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨4198, (some 4199), 1, none⟩] hc129 = true := base_okH LibAOmega6Q5R14C00.ok129

def hc131 : HCert := HCert.base LibAOmega6Q5R14C00.c131
theorem hok131 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨4200, (some 8401), 1, none⟩] hc131 = true := base_okH LibAOmega6Q5R14C00.ok131

def hc133 : HCert := HCert.base LibAOmega6Q5R14C00.c133
theorem hok133 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨8402, (some 8417), 1, none⟩] hc133 = true := base_okH LibAOmega6Q5R14C00.ok133

def hc135 : HCert := HCert.base LibAOmega6Q5R14C00.c135
theorem hok135 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨8418, (some 16837), 1, none⟩] hc135 = true := base_okH LibAOmega6Q5R14C00.ok135

def hc136 : HCert := HCert.base LibAOmega6Q5R14C01.c136
theorem hok136 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨16838, none, 1, none⟩] hc136 = true := base_okH LibAOmega6Q5R14C01.ok136

def hc138 : HCert := HCert.base LibAOmega6Q5R14C01.c138
theorem hok138 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 7, (some 7)⟩, ⟨256, none, 1, none⟩] hc138 = true := base_okH LibAOmega6Q5R14C01.ok138

def hc140 : HCert := HCert.base LibAOmega6Q5R14C01.c140
theorem hok140 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨256, (some 513), 1, none⟩] hc140 = true := base_okH LibAOmega6Q5R14C01.ok140

def hc142 : HCert := HCert.base LibAOmega6Q5R14C01.c142
theorem hok142 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨514, (some 519), 1, none⟩] hc142 = true := base_okH LibAOmega6Q5R14C01.ok142

def hc144 : HCert := HCert.base LibAOmega6Q5R14C01.c144
theorem hok144 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨520, (some 1041), 1, none⟩] hc144 = true := base_okH LibAOmega6Q5R14C01.ok144

def hc146 : HCert := HCert.base LibAOmega6Q5R14C01.c146
theorem hok146 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨1042, (some 1047), 1, none⟩] hc146 = true := base_okH LibAOmega6Q5R14C01.ok146

def hc148 : HCert := HCert.base LibAOmega6Q5R14C01.c148
theorem hok148 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨1048, (some 2097), 1, none⟩] hc148 = true := base_okH LibAOmega6Q5R14C01.ok148

def hc150 : HCert := HCert.base LibAOmega6Q5R14C01.c150
theorem hok150 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨2098, (some 4197), 1, none⟩] hc150 = true := base_okH LibAOmega6Q5R14C01.ok150

def hc152 : HCert := HCert.base LibAOmega6Q5R14C01.c152
theorem hok152 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨4198, (some 4199), 1, none⟩] hc152 = true := base_okH LibAOmega6Q5R14C01.ok152

def hc154 : HCert := HCert.base LibAOmega6Q5R14C01.c154
theorem hok154 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨4200, (some 8401), 1, none⟩] hc154 = true := base_okH LibAOmega6Q5R14C01.ok154

def hc156 : HCert := HCert.base LibAOmega6Q5R14C01.c156
theorem hok156 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨8402, (some 8417), 1, none⟩] hc156 = true := base_okH LibAOmega6Q5R14C01.ok156

def hc158 : HCert := HCert.base LibAOmega6Q5R14C02.c158
theorem hok158 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨8418, (some 16837), 1, none⟩] hc158 = true := base_okH LibAOmega6Q5R14C02.ok158

def hc159 : HCert := HCert.base LibAOmega6Q5R14C03.c159
theorem hok159 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨16838, none, 1, none⟩] hc159 = true := base_okH LibAOmega6Q5R14C03.ok159

def hc160 : HCert := HCert.base LibAOmega6Q5R14C03.c160
theorem hok160 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] hc160 = true := base_okH LibAOmega6Q5R14C03.ok160

def hc162 : HCert := HCert.base LibAOmega6Q5R14C03.c162
theorem hok162 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨251, (some 255), 1, none⟩, ⟨168, none, 1, none⟩] hc162 = true := base_okH LibAOmega6Q5R14C03.ok162

def hc164 : HCert := HCert.base LibAOmega6Q5R14C04.c164
theorem hok164 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨256, (some 256), 1, none⟩, ⟨168, none, 1, none⟩] hc164 = true := base_okH LibAOmega6Q5R14C04.ok164

def hc166 : HCert := HCert.base LibAOmega6Q5R14C04.c166
theorem hok166 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨257, (some 261), 1, none⟩, ⟨168, none, 1, none⟩] hc166 = true := base_okH LibAOmega6Q5R14C04.ok166

def hc168 : HCert := HCert.base LibAOmega6Q5R14C04.c168
theorem hok168 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨168, none, 1, none⟩] hc168 = true := base_okH LibAOmega6Q5R14C04.ok168

def hc169 : HCert := HCert.base LibAOmega6Q5R14C05.c169
theorem hok169 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨263, none, 1, none⟩, ⟨168, none, 1, none⟩] hc169 = true := base_okH LibAOmega6Q5R14C05.ok169

def hc134 : HCert := HCert.splitP 5 16837 hc135 hc136
theorem hok134 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨8418, none, 1, none⟩] hc134 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨8418, none, 1, none⟩] 5 16837 hc135 hc136 (by decide) hok135 hok136

def hc132 : HCert := HCert.splitP 5 8417 hc133 hc134
theorem hok132 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨8402, none, 1, none⟩] hc132 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨8402, none, 1, none⟩] 5 8417 hc133 hc134 (by decide) hok133 hok134

def hc130 : HCert := HCert.splitP 5 8401 hc131 hc132
theorem hok130 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨4200, none, 1, none⟩] hc130 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨4200, none, 1, none⟩] 5 8401 hc131 hc132 (by decide) hok131 hok132

def hc128 : HCert := HCert.splitP 5 4199 hc129 hc130
theorem hok128 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨4198, none, 1, none⟩] hc128 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨4198, none, 1, none⟩] 5 4199 hc129 hc130 (by decide) hok129 hok130

def hc126 : HCert := HCert.splitP 5 4197 hc127 hc128
theorem hok126 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨2098, none, 1, none⟩] hc126 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨2098, none, 1, none⟩] 5 4197 hc127 hc128 (by decide) hok127 hok128

def hc124 : HCert := HCert.splitP 5 2097 hc125 hc126
theorem hok124 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨1048, none, 1, none⟩] hc124 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨1048, none, 1, none⟩] 5 2097 hc125 hc126 (by decide) hok125 hok126

def hc122 : HCert := HCert.splitP 5 1047 hc123 hc124
theorem hok122 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨1042, none, 1, none⟩] hc122 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨1042, none, 1, none⟩] 5 1047 hc123 hc124 (by decide) hok123 hok124

def hc120 : HCert := HCert.splitP 5 1041 hc121 hc122
theorem hok120 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨520, none, 1, none⟩] hc120 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨520, none, 1, none⟩] 5 1041 hc121 hc122 (by decide) hok121 hok122

def hc118 : HCert := HCert.splitP 5 519 hc119 hc120
theorem hok118 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨514, none, 1, none⟩] hc118 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨514, none, 1, none⟩] 5 519 hc119 hc120 (by decide) hok119 hok120

def hc116 : HCert := HCert.splitP 5 513 hc117 hc118
theorem hok116 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨256, none, 1, none⟩] hc116 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, (some 6)⟩, ⟨256, none, 1, none⟩] 5 513 hc117 hc118 (by decide) hok117 hok118

def hc157 : HCert := HCert.splitP 5 16837 hc158 hc159
theorem hok157 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨8418, none, 1, none⟩] hc157 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨8418, none, 1, none⟩] 5 16837 hc158 hc159 (by decide) hok158 hok159

def hc155 : HCert := HCert.splitP 5 8417 hc156 hc157
theorem hok155 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨8402, none, 1, none⟩] hc155 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨8402, none, 1, none⟩] 5 8417 hc156 hc157 (by decide) hok156 hok157

def hc153 : HCert := HCert.splitP 5 8401 hc154 hc155
theorem hok153 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨4200, none, 1, none⟩] hc153 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨4200, none, 1, none⟩] 5 8401 hc154 hc155 (by decide) hok154 hok155

def hc151 : HCert := HCert.splitP 5 4199 hc152 hc153
theorem hok151 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨4198, none, 1, none⟩] hc151 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨4198, none, 1, none⟩] 5 4199 hc152 hc153 (by decide) hok152 hok153

def hc149 : HCert := HCert.splitP 5 4197 hc150 hc151
theorem hok149 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨2098, none, 1, none⟩] hc149 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨2098, none, 1, none⟩] 5 4197 hc150 hc151 (by decide) hok150 hok151

def hc147 : HCert := HCert.splitP 5 2097 hc148 hc149
theorem hok147 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨1048, none, 1, none⟩] hc147 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨1048, none, 1, none⟩] 5 2097 hc148 hc149 (by decide) hok148 hok149

def hc145 : HCert := HCert.splitP 5 1047 hc146 hc147
theorem hok145 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨1042, none, 1, none⟩] hc145 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨1042, none, 1, none⟩] 5 1047 hc146 hc147 (by decide) hok146 hok147

def hc143 : HCert := HCert.splitP 5 1041 hc144 hc145
theorem hok143 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨520, none, 1, none⟩] hc143 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨520, none, 1, none⟩] 5 1041 hc144 hc145 (by decide) hok144 hok145

def hc141 : HCert := HCert.splitP 5 519 hc142 hc143
theorem hok141 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨514, none, 1, none⟩] hc141 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨514, none, 1, none⟩] 5 519 hc142 hc143 (by decide) hok142 hok143

def hc139 : HCert := HCert.splitP 5 513 hc140 hc141
theorem hok139 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨256, none, 1, none⟩] hc139 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 8, none⟩, ⟨256, none, 1, none⟩] 5 513 hc140 hc141 (by decide) hok140 hok141

def hc137 : HCert := HCert.splitE 4 7 hc138 hc139
theorem hok137 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 7, none⟩, ⟨256, none, 1, none⟩] hc137 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 7, none⟩, ⟨256, none, 1, none⟩] 4 7 hc138 hc139 (by decide) hok138 hok139

def hc115 : HCert := HCert.splitE 4 6 hc116 hc137
theorem hok115 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] hc115 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 8, none⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] 4 6 hc116 hc137 (by decide) hok116 hok137

def hc113 : HCert := HCert.splitE 3 7 hc114 hc115
theorem hok113 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 7, none⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] hc113 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 7, none⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] 3 7 hc114 hc115 (by decide) hok114 hok115

def hc111 : HCert := HCert.splitE 3 6 hc112 hc113
theorem hok111 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 6, none⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] hc111 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨166, (some 166), 6, none⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] 3 6 hc112 hc113 (by decide) hok112 hok113

def hc109 : HCert := HCert.splitE 2 7 hc110 hc111
theorem hok109 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨166, (some 166), 6, none⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] hc109 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨166, (some 166), 6, none⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] 2 7 hc110 hc111 (by decide) hok110 hok111

def hc107 : HCert := HCert.splitE 2 6 hc108 hc109
theorem hok107 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] hc107 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] 2 6 hc108 hc109 (by decide) hok108 hok109

def hc105 : HCert := HCert.splitE 0 7 hc106 hc107
theorem hok105 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] hc105 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] 0 7 hc106 hc107 (by decide) hok106 hok107

def hc103 : HCert := HCert.splitE 0 6 hc104 hc105
theorem hok103 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] hc103 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨250, (some 250), 6, none⟩, ⟨256, none, 1, none⟩] 0 6 hc104 hc105 (by decide) hok104 hok105

def hc101 : HCert := HCert.splitE 4 5 hc102 hc103
theorem hok101 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨250, (some 250), 5, none⟩, ⟨256, none, 1, none⟩] hc101 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨250, (some 250), 5, none⟩, ⟨256, none, 1, none⟩] 4 5 hc102 hc103 (by decide) hok102 hok103

def hc99 : HCert := HCert.splitE 4 4 hc100 hc101
theorem hok99 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] hc99 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨166, (some 166), 6, none⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] 4 4 hc100 hc101 (by decide) hok100 hok101

def hc97 : HCert := HCert.splitE 3 5 hc98 hc99
theorem hok97 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨166, (some 166), 5, none⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] hc97 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨166, (some 166), 5, none⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] 3 5 hc98 hc99 (by decide) hok98 hok99

def hc95 : HCert := HCert.splitE 3 4 hc96 hc97
theorem hok95 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨166, (some 166), 4, none⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] hc95 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨166, (some 166), 4, none⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] 3 4 hc96 hc97 (by decide) hok96 hok97

def hc93 : HCert := HCert.splitE 2 5 hc94 hc95
theorem hok93 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨166, (some 166), 4, none⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] hc93 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨166, (some 166), 4, none⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] 2 5 hc94 hc95 (by decide) hok94 hok95

def hc91 : HCert := HCert.splitE 2 4 hc92 hc93
theorem hok91 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] hc91 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] 2 4 hc92 hc93 (by decide) hok92 hok93

def hc89 : HCert := HCert.splitE 0 5 hc90 hc91
theorem hok89 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] hc89 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] 0 5 hc90 hc91 (by decide) hok90 hok91

def hc87 : HCert := HCert.splitE 0 4 hc88 hc89
theorem hok87 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] hc87 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨250, (some 250), 4, none⟩, ⟨256, none, 1, none⟩] 0 4 hc88 hc89 (by decide) hok88 hok89

def hc85 : HCert := HCert.splitE 4 3 hc86 hc87
theorem hok85 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨250, (some 250), 3, none⟩, ⟨256, none, 1, none⟩] hc85 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨250, (some 250), 3, none⟩, ⟨256, none, 1, none⟩] 4 3 hc86 hc87 (by decide) hok86 hok87

def hc83 : HCert := HCert.splitE 4 2 hc84 hc85
theorem hok83 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] hc83 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨166, (some 166), 4, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] 4 2 hc84 hc85 (by decide) hok84 hok85

def hc81 : HCert := HCert.splitE 3 3 hc82 hc83
theorem hok81 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨166, (some 166), 3, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] hc81 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨166, (some 166), 3, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] 3 3 hc82 hc83 (by decide) hok82 hok83

def hc79 : HCert := HCert.splitE 3 2 hc80 hc81
theorem hok79 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨166, (some 166), 2, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] hc79 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨166, (some 166), 2, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] 3 2 hc80 hc81 (by decide) hok80 hok81

def hc77 : HCert := HCert.splitE 2 3 hc78 hc79
theorem hok77 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨166, (some 166), 2, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] hc77 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨166, (some 166), 2, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] 2 3 hc78 hc79 (by decide) hok78 hok79

def hc75 : HCert := HCert.splitE 2 2 hc76 hc77
theorem hok75 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] hc75 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] 2 2 hc76 hc77 (by decide) hok76 hok77

def hc73 : HCert := HCert.splitE 0 3 hc74 hc75
theorem hok73 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] hc73 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] 0 3 hc74 hc75 (by decide) hok74 hok75

def hc71 : HCert := HCert.splitE 0 2 hc72 hc73
theorem hok71 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] hc71 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] 0 2 hc72 hc73 (by decide) hok72 hok73

def hc70 : HCert := HCert.splitE 1 1 hc71 hc160
theorem hok70 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] hc70 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨250, (some 250), 2, none⟩, ⟨256, none, 1, none⟩] 1 1 hc71 hc160 (by decide) hok71 hok160

def hc68 : HCert := HCert.splitE 4 1 hc69 hc70
theorem hok68 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨250, (some 250), 1, none⟩, ⟨256, none, 1, none⟩] hc68 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨166, (some 166), 2, none⟩, ⟨250, (some 250), 1, none⟩, ⟨256, none, 1, none⟩] 4 1 hc69 hc70 (by decide) hok69 hok70

def hc66 : HCert := HCert.splitE 3 1 hc67 hc68
theorem hok66 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨166, (some 166), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨256, none, 1, none⟩] hc66 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨166, (some 166), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨256, none, 1, none⟩] 3 1 hc67 hc68 (by decide) hok67 hok68

def hc64 : HCert := HCert.splitE 2 1 hc65 hc66
theorem hok64 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨256, none, 1, none⟩] hc64 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨256, none, 1, none⟩] 2 1 hc65 hc66 (by decide) hok65 hok66

def hc62 : HCert := HCert.splitE 0 1 hc63 hc64
theorem hok62 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨256, none, 1, none⟩] hc62 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨256, none, 1, none⟩] 0 1 hc63 hc64 (by decide) hok63 hok64

def hc60 : HCert := HCert.splitP 5 255 hc61 hc62
theorem hok60 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨251, none, 1, none⟩] hc60 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨251, none, 1, none⟩] 5 255 hc61 hc62 (by decide) hok61 hok62

def hc59 : HCert := HCert.tight 4 hc60
theorem hok59 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨168, none, 1, none⟩] hc59 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨168, none, 1, none⟩] 4 hc60 (by decide) hok60

def hc167 : HCert := HCert.splitP 4 262 hc168 hc169
theorem hok167 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨262, none, 1, none⟩, ⟨168, none, 1, none⟩] hc167 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨262, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 262 hc168 hc169 (by decide) hok168 hok169

def hc165 : HCert := HCert.splitP 4 261 hc166 hc167
theorem hok165 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨257, none, 1, none⟩, ⟨168, none, 1, none⟩] hc165 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨257, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 261 hc166 hc167 (by decide) hok166 hok167

def hc163 : HCert := HCert.splitP 4 256 hc164 hc165
theorem hok163 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨256, none, 1, none⟩, ⟨168, none, 1, none⟩] hc163 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨256, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 256 hc164 hc165 (by decide) hok164 hok165

def hc161 : HCert := HCert.splitP 4 255 hc162 hc163
theorem hok161 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨251, none, 1, none⟩, ⟨168, none, 1, none⟩] hc161 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨251, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 255 hc162 hc163 (by decide) hok162 hok163

def hc58 : HCert := HCert.splitP 4 250 hc59 hc161
theorem hok58 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨250, none, 1, none⟩, ⟨168, none, 1, none⟩] hc58 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨250, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 250 hc59 hc161 (by decide) hok59 hok161

def hc56 : HCert := HCert.splitP 4 249 hc57 hc58
theorem hok56 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨241, none, 1, none⟩, ⟨168, none, 1, none⟩] hc56 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨241, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 249 hc57 hc58 (by decide) hok57 hok58

def hc54 : HCert := HCert.splitP 4 240 hc55 hc56
theorem hok54 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨240, none, 1, none⟩, ⟨168, none, 1, none⟩] hc54 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨240, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 240 hc55 hc56 (by decide) hok55 hok56

def hc52 : HCert := HCert.splitP 4 239 hc53 hc54
theorem hok52 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨239, none, 1, none⟩, ⟨168, none, 1, none⟩] hc52 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨239, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 239 hc53 hc54 (by decide) hok53 hok54

def hc50 : HCert := HCert.splitP 4 238 hc51 hc52
theorem hok50 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨238, none, 1, none⟩, ⟨168, none, 1, none⟩] hc50 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨238, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 238 hc51 hc52 (by decide) hok51 hok52

def hc48 : HCert := HCert.splitP 4 237 hc49 hc50
theorem hok48 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨233, none, 1, none⟩, ⟨168, none, 1, none⟩] hc48 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨233, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 237 hc49 hc50 (by decide) hok49 hok50

def hc46 : HCert := HCert.splitP 4 232 hc47 hc48
theorem hok46 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨232, none, 1, none⟩, ⟨168, none, 1, none⟩] hc46 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨232, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 232 hc47 hc48 (by decide) hok47 hok48

def hc44 : HCert := HCert.splitP 4 231 hc45 hc46
theorem hok44 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨229, none, 1, none⟩, ⟨168, none, 1, none⟩] hc44 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨229, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 231 hc45 hc46 (by decide) hok45 hok46

def hc42 : HCert := HCert.splitP 4 228 hc43 hc44
theorem hok42 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨228, none, 1, none⟩, ⟨168, none, 1, none⟩] hc42 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨228, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 228 hc43 hc44 (by decide) hok43 hok44

def hc40 : HCert := HCert.splitP 4 227 hc41 hc42
theorem hok40 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨227, none, 1, none⟩, ⟨168, none, 1, none⟩] hc40 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨227, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 227 hc41 hc42 (by decide) hok41 hok42

def hc38 : HCert := HCert.splitP 4 226 hc39 hc40
theorem hok38 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨226, none, 1, none⟩, ⟨168, none, 1, none⟩] hc38 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨226, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 226 hc39 hc40 (by decide) hok39 hok40

def hc36 : HCert := HCert.splitP 4 225 hc37 hc38
theorem hok36 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨223, none, 1, none⟩, ⟨168, none, 1, none⟩] hc36 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨223, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 225 hc37 hc38 (by decide) hok37 hok38

def hc34 : HCert := HCert.splitP 4 222 hc35 hc36
theorem hok34 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨222, none, 1, none⟩, ⟨168, none, 1, none⟩] hc34 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨222, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 222 hc35 hc36 (by decide) hok35 hok36

def hc32 : HCert := HCert.splitP 4 221 hc33 hc34
theorem hok32 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨211, none, 1, none⟩, ⟨168, none, 1, none⟩] hc32 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨211, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 221 hc33 hc34 (by decide) hok33 hok34

def hc30 : HCert := HCert.splitP 4 210 hc31 hc32
theorem hok30 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨210, none, 1, none⟩, ⟨168, none, 1, none⟩] hc30 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨210, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 210 hc31 hc32 (by decide) hok31 hok32

def hc28 : HCert := HCert.splitP 4 209 hc29 hc30
theorem hok28 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨199, none, 1, none⟩, ⟨168, none, 1, none⟩] hc28 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨199, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 209 hc29 hc30 (by decide) hok29 hok30

def hc26 : HCert := HCert.splitP 4 198 hc27 hc28
theorem hok26 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨198, none, 1, none⟩, ⟨168, none, 1, none⟩] hc26 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨198, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 198 hc27 hc28 (by decide) hok27 hok28

def hc24 : HCert := HCert.splitP 4 197 hc25 hc26
theorem hok24 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨197, none, 1, none⟩, ⟨168, none, 1, none⟩] hc24 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨197, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 197 hc25 hc26 (by decide) hok25 hok26

def hc22 : HCert := HCert.splitP 4 196 hc23 hc24
theorem hok22 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨196, none, 1, none⟩, ⟨168, none, 1, none⟩] hc22 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨196, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 196 hc23 hc24 (by decide) hok23 hok24

def hc20 : HCert := HCert.splitP 4 195 hc21 hc22
theorem hok20 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨193, none, 1, none⟩, ⟨168, none, 1, none⟩] hc20 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨193, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 195 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 4 192 hc19 hc20
theorem hok18 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨192, none, 1, none⟩, ⟨168, none, 1, none⟩] hc18 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨192, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 192 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 4 191 hc17 hc18
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨191, none, 1, none⟩, ⟨168, none, 1, none⟩] hc16 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨191, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 191 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 4 190 hc15 hc16
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨190, none, 1, none⟩, ⟨168, none, 1, none⟩] hc14 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨190, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 190 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 4 189 hc13 hc14
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨181, none, 1, none⟩, ⟨168, none, 1, none⟩] hc12 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨181, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 189 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 4 180 hc11 hc12
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨180, none, 1, none⟩, ⟨168, none, 1, none⟩] hc10 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨180, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 180 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 4 179 hc9 hc10
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨179, none, 1, none⟩, ⟨168, none, 1, none⟩] hc8 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨179, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 179 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 4 178 hc7 hc8
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨178, none, 1, none⟩, ⟨168, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨178, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 178 hc7 hc8 (by decide) hok7 hok8

def hc4 : HCert := HCert.splitP 4 177 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨173, none, 1, none⟩, ⟨168, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨173, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 177 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 4 172 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨172, none, 1, none⟩, ⟨168, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨172, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 172 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 4 171 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨167, none, 1, none⟩, ⟨168, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨167, none, 1, none⟩, ⟨168, none, 1, none⟩] 4 171 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨167, none, 1, none⟩, ⟨168, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R14Box

#print axioms LibAOmega6Q5R14Box.cert_ok

#print axioms LibAOmega6Q5R14Box.hok1
#print axioms LibAOmega6Q5R14Box.hok3
#print axioms LibAOmega6Q5R14Box.hok5
#print axioms LibAOmega6Q5R14Box.hok7
#print axioms LibAOmega6Q5R14Box.hok9
#print axioms LibAOmega6Q5R14Box.hok11
#print axioms LibAOmega6Q5R14Box.hok13
#print axioms LibAOmega6Q5R14Box.hok15
#print axioms LibAOmega6Q5R14Box.hok17
#print axioms LibAOmega6Q5R14Box.hok19
#print axioms LibAOmega6Q5R14Box.hok21
#print axioms LibAOmega6Q5R14Box.hok23
#print axioms LibAOmega6Q5R14Box.hok25
#print axioms LibAOmega6Q5R14Box.hok27
#print axioms LibAOmega6Q5R14Box.hok29
#print axioms LibAOmega6Q5R14Box.hok31
#print axioms LibAOmega6Q5R14Box.hok33
#print axioms LibAOmega6Q5R14Box.hok35
#print axioms LibAOmega6Q5R14Box.hok37
#print axioms LibAOmega6Q5R14Box.hok39
#print axioms LibAOmega6Q5R14Box.hok41
#print axioms LibAOmega6Q5R14Box.hok43
#print axioms LibAOmega6Q5R14Box.hok45
#print axioms LibAOmega6Q5R14Box.hok47
#print axioms LibAOmega6Q5R14Box.hok49
#print axioms LibAOmega6Q5R14Box.hok51
#print axioms LibAOmega6Q5R14Box.hok53
#print axioms LibAOmega6Q5R14Box.hok55
#print axioms LibAOmega6Q5R14Box.hok57
#print axioms LibAOmega6Q5R14Box.hok61
#print axioms LibAOmega6Q5R14Box.hok63
#print axioms LibAOmega6Q5R14Box.hok65
#print axioms LibAOmega6Q5R14Box.hok67
#print axioms LibAOmega6Q5R14Box.hok69
#print axioms LibAOmega6Q5R14Box.hok72
#print axioms LibAOmega6Q5R14Box.hok74
#print axioms LibAOmega6Q5R14Box.hok76
#print axioms LibAOmega6Q5R14Box.hok78
#print axioms LibAOmega6Q5R14Box.hok80
#print axioms LibAOmega6Q5R14Box.hok82
#print axioms LibAOmega6Q5R14Box.hok84
#print axioms LibAOmega6Q5R14Box.hok86
#print axioms LibAOmega6Q5R14Box.hok88
#print axioms LibAOmega6Q5R14Box.hok90
#print axioms LibAOmega6Q5R14Box.hok92
#print axioms LibAOmega6Q5R14Box.hok94
#print axioms LibAOmega6Q5R14Box.hok96
#print axioms LibAOmega6Q5R14Box.hok98
#print axioms LibAOmega6Q5R14Box.hok100
#print axioms LibAOmega6Q5R14Box.hok102
#print axioms LibAOmega6Q5R14Box.hok104
#print axioms LibAOmega6Q5R14Box.hok106
#print axioms LibAOmega6Q5R14Box.hok108
#print axioms LibAOmega6Q5R14Box.hok110
#print axioms LibAOmega6Q5R14Box.hok112
#print axioms LibAOmega6Q5R14Box.hok114
#print axioms LibAOmega6Q5R14Box.hok117
#print axioms LibAOmega6Q5R14Box.hok119
#print axioms LibAOmega6Q5R14Box.hok121
#print axioms LibAOmega6Q5R14Box.hok123
#print axioms LibAOmega6Q5R14Box.hok125
#print axioms LibAOmega6Q5R14Box.hok127
#print axioms LibAOmega6Q5R14Box.hok129
#print axioms LibAOmega6Q5R14Box.hok131
#print axioms LibAOmega6Q5R14Box.hok133
#print axioms LibAOmega6Q5R14Box.hok135
#print axioms LibAOmega6Q5R14Box.hok136
#print axioms LibAOmega6Q5R14Box.hok138
#print axioms LibAOmega6Q5R14Box.hok140
#print axioms LibAOmega6Q5R14Box.hok142
#print axioms LibAOmega6Q5R14Box.hok144
#print axioms LibAOmega6Q5R14Box.hok146
#print axioms LibAOmega6Q5R14Box.hok148
#print axioms LibAOmega6Q5R14Box.hok150
#print axioms LibAOmega6Q5R14Box.hok152
#print axioms LibAOmega6Q5R14Box.hok154
#print axioms LibAOmega6Q5R14Box.hok156
#print axioms LibAOmega6Q5R14Box.hok158
#print axioms LibAOmega6Q5R14Box.hok159
#print axioms LibAOmega6Q5R14Box.hok160
#print axioms LibAOmega6Q5R14Box.hok162
#print axioms LibAOmega6Q5R14Box.hok164
#print axioms LibAOmega6Q5R14Box.hok166
#print axioms LibAOmega6Q5R14Box.hok168
#print axioms LibAOmega6Q5R14Box.hok169
#print axioms LibAOmega6Q5R14Box.hok134
#print axioms LibAOmega6Q5R14Box.hok132
#print axioms LibAOmega6Q5R14Box.hok130
#print axioms LibAOmega6Q5R14Box.hok128
#print axioms LibAOmega6Q5R14Box.hok126
#print axioms LibAOmega6Q5R14Box.hok124
#print axioms LibAOmega6Q5R14Box.hok122
#print axioms LibAOmega6Q5R14Box.hok120
#print axioms LibAOmega6Q5R14Box.hok118
#print axioms LibAOmega6Q5R14Box.hok116
#print axioms LibAOmega6Q5R14Box.hok157
#print axioms LibAOmega6Q5R14Box.hok155
#print axioms LibAOmega6Q5R14Box.hok153
#print axioms LibAOmega6Q5R14Box.hok151
#print axioms LibAOmega6Q5R14Box.hok149
#print axioms LibAOmega6Q5R14Box.hok147
#print axioms LibAOmega6Q5R14Box.hok145
#print axioms LibAOmega6Q5R14Box.hok143
#print axioms LibAOmega6Q5R14Box.hok141
#print axioms LibAOmega6Q5R14Box.hok139
#print axioms LibAOmega6Q5R14Box.hok137
#print axioms LibAOmega6Q5R14Box.hok115
#print axioms LibAOmega6Q5R14Box.hok113
#print axioms LibAOmega6Q5R14Box.hok111
#print axioms LibAOmega6Q5R14Box.hok109
#print axioms LibAOmega6Q5R14Box.hok107
#print axioms LibAOmega6Q5R14Box.hok105
#print axioms LibAOmega6Q5R14Box.hok103
#print axioms LibAOmega6Q5R14Box.hok101
#print axioms LibAOmega6Q5R14Box.hok99
#print axioms LibAOmega6Q5R14Box.hok97
#print axioms LibAOmega6Q5R14Box.hok95
#print axioms LibAOmega6Q5R14Box.hok93
#print axioms LibAOmega6Q5R14Box.hok91
#print axioms LibAOmega6Q5R14Box.hok89
#print axioms LibAOmega6Q5R14Box.hok87
#print axioms LibAOmega6Q5R14Box.hok85
#print axioms LibAOmega6Q5R14Box.hok83
#print axioms LibAOmega6Q5R14Box.hok81
#print axioms LibAOmega6Q5R14Box.hok79
#print axioms LibAOmega6Q5R14Box.hok77
#print axioms LibAOmega6Q5R14Box.hok75
#print axioms LibAOmega6Q5R14Box.hok73
#print axioms LibAOmega6Q5R14Box.hok71
#print axioms LibAOmega6Q5R14Box.hok70
#print axioms LibAOmega6Q5R14Box.hok68
#print axioms LibAOmega6Q5R14Box.hok66
#print axioms LibAOmega6Q5R14Box.hok64
#print axioms LibAOmega6Q5R14Box.hok62
#print axioms LibAOmega6Q5R14Box.hok60
#print axioms LibAOmega6Q5R14Box.hok59
#print axioms LibAOmega6Q5R14Box.hok167
#print axioms LibAOmega6Q5R14Box.hok165
#print axioms LibAOmega6Q5R14Box.hok163
#print axioms LibAOmega6Q5R14Box.hok161
#print axioms LibAOmega6Q5R14Box.hok58
#print axioms LibAOmega6Q5R14Box.hok56
#print axioms LibAOmega6Q5R14Box.hok54
#print axioms LibAOmega6Q5R14Box.hok52
#print axioms LibAOmega6Q5R14Box.hok50
#print axioms LibAOmega6Q5R14Box.hok48
#print axioms LibAOmega6Q5R14Box.hok46
#print axioms LibAOmega6Q5R14Box.hok44
#print axioms LibAOmega6Q5R14Box.hok42
#print axioms LibAOmega6Q5R14Box.hok40
#print axioms LibAOmega6Q5R14Box.hok38
#print axioms LibAOmega6Q5R14Box.hok36
#print axioms LibAOmega6Q5R14Box.hok34
#print axioms LibAOmega6Q5R14Box.hok32
#print axioms LibAOmega6Q5R14Box.hok30
#print axioms LibAOmega6Q5R14Box.hok28
#print axioms LibAOmega6Q5R14Box.hok26
#print axioms LibAOmega6Q5R14Box.hok24
#print axioms LibAOmega6Q5R14Box.hok22
#print axioms LibAOmega6Q5R14Box.hok20
#print axioms LibAOmega6Q5R14Box.hok18
#print axioms LibAOmega6Q5R14Box.hok16
#print axioms LibAOmega6Q5R14Box.hok14
#print axioms LibAOmega6Q5R14Box.hok12
#print axioms LibAOmega6Q5R14Box.hok10
#print axioms LibAOmega6Q5R14Box.hok8
#print axioms LibAOmega6Q5R14Box.hok6
#print axioms LibAOmega6Q5R14Box.hok4
#print axioms LibAOmega6Q5R14Box.hok2
#print axioms LibAOmega6Q5R14Box.hok0
