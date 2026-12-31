/-
  lib/AOmega6Q5R00Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R00 above the chunks (344 inner nodes, 0 holes, 337 chunks in 9 modules, 129316 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R00C00
import lib.AOmega6Q5R00C01
import lib.AOmega6Q5R00C02
import lib.AOmega6Q5R00C03
import lib.AOmega6Q5R00C04
import lib.AOmega6Q5R00C05
import lib.AOmega6Q5R00C06
import lib.AOmega6Q5R00C07
import lib.AOmega6Q5R00C08

set_option maxRecDepth 100000

namespace LibAOmega6Q5R00Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R00C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨73, (some 77), 1, none⟩, ⟨74, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R00C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R00C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨74, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R00C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R00C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨79, (some 81), 1, none⟩, ⟨74, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R00C00.ok5

def hc7 : HCert := HCert.base LibAOmega6Q5R00C00.c7
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨74, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q5R00C00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q5R00C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨83, (some 87), 1, none⟩, ⟨74, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R00C00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q5R00C00.c11
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨74, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5R00C00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5R00C00.c13
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨89, (some 95), 1, none⟩, ⟨74, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5R00C00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q5R00C00.c15
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨74, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q5R00C00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q5R00C00.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨97, (some 99), 1, none⟩, ⟨74, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R00C00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q5R00C00.c19
theorem hok19 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨74, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q5R00C00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q5R00C00.c21
theorem hok21 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨101, (some 101), 1, none⟩, ⟨74, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q5R00C00.ok21

def hc23 : HCert := HCert.base LibAOmega6Q5R00C00.c23
theorem hok23 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨74, none, 1, none⟩] hc23 = true := base_okH LibAOmega6Q5R00C00.ok23

def hc25 : HCert := HCert.base LibAOmega6Q5R00C00.c25
theorem hok25 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨103, (some 105), 1, none⟩, ⟨74, none, 1, none⟩] hc25 = true := base_okH LibAOmega6Q5R00C00.ok25

def hc27 : HCert := HCert.base LibAOmega6Q5R00C00.c27
theorem hok27 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨74, none, 1, none⟩] hc27 = true := base_okH LibAOmega6Q5R00C00.ok27

def hc29 : HCert := HCert.base LibAOmega6Q5R00C00.c29
theorem hok29 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨107, (some 107), 1, none⟩, ⟨74, none, 1, none⟩] hc29 = true := base_okH LibAOmega6Q5R00C00.ok29

def hc31 : HCert := HCert.base LibAOmega6Q5R00C00.c31
theorem hok31 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨74, none, 1, none⟩] hc31 = true := base_okH LibAOmega6Q5R00C00.ok31

def hc33 : HCert := HCert.base LibAOmega6Q5R00C00.c33
theorem hok33 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨109, (some 111), 1, none⟩, ⟨74, none, 1, none⟩] hc33 = true := base_okH LibAOmega6Q5R00C00.ok33

def hc35 : HCert := HCert.base LibAOmega6Q5R00C00.c35
theorem hok35 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨74, none, 1, none⟩] hc35 = true := base_okH LibAOmega6Q5R00C00.ok35

def hc37 : HCert := HCert.base LibAOmega6Q5R00C00.c37
theorem hok37 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨113, (some 125), 1, none⟩, ⟨74, none, 1, none⟩] hc37 = true := base_okH LibAOmega6Q5R00C00.ok37

def hc39 : HCert := HCert.base LibAOmega6Q5R00C00.c39
theorem hok39 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨74, none, 1, none⟩] hc39 = true := base_okH LibAOmega6Q5R00C00.ok39

def hc41 : HCert := HCert.base LibAOmega6Q5R00C00.c41
theorem hok41 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨127, (some 129), 1, none⟩, ⟨74, none, 1, none⟩] hc41 = true := base_okH LibAOmega6Q5R00C00.ok41

def hc43 : HCert := HCert.base LibAOmega6Q5R00C00.c43
theorem hok43 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨74, none, 1, none⟩] hc43 = true := base_okH LibAOmega6Q5R00C00.ok43

def hc45 : HCert := HCert.base LibAOmega6Q5R00C00.c45
theorem hok45 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨131, (some 135), 1, none⟩, ⟨74, none, 1, none⟩] hc45 = true := base_okH LibAOmega6Q5R00C00.ok45

def hc47 : HCert := HCert.base LibAOmega6Q5R00C00.c47
theorem hok47 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨74, none, 1, none⟩] hc47 = true := base_okH LibAOmega6Q5R00C00.ok47

def hc49 : HCert := HCert.base LibAOmega6Q5R00C00.c49
theorem hok49 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨137, (some 137), 1, none⟩, ⟨74, none, 1, none⟩] hc49 = true := base_okH LibAOmega6Q5R00C00.ok49

def hc51 : HCert := HCert.base LibAOmega6Q5R00C00.c51
theorem hok51 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨74, none, 1, none⟩] hc51 = true := base_okH LibAOmega6Q5R00C00.ok51

def hc53 : HCert := HCert.base LibAOmega6Q5R00C00.c53
theorem hok53 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨139, (some 147), 1, none⟩, ⟨74, none, 1, none⟩] hc53 = true := base_okH LibAOmega6Q5R00C00.ok53

def hc55 : HCert := HCert.base LibAOmega6Q5R00C00.c55
theorem hok55 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨74, none, 1, none⟩] hc55 = true := base_okH LibAOmega6Q5R00C00.ok55

def hc57 : HCert := HCert.base LibAOmega6Q5R00C00.c57
theorem hok57 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨149, (some 149), 1, none⟩, ⟨74, none, 1, none⟩] hc57 = true := base_okH LibAOmega6Q5R00C00.ok57

def hc59 : HCert := HCert.base LibAOmega6Q5R00C00.c59
theorem hok59 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨74, none, 1, none⟩] hc59 = true := base_okH LibAOmega6Q5R00C00.ok59

def hc61 : HCert := HCert.base LibAOmega6Q5R00C00.c61
theorem hok61 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨151, (some 155), 1, none⟩, ⟨74, none, 1, none⟩] hc61 = true := base_okH LibAOmega6Q5R00C00.ok61

def hc63 : HCert := HCert.base LibAOmega6Q5R00C00.c63
theorem hok63 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨74, none, 1, none⟩] hc63 = true := base_okH LibAOmega6Q5R00C00.ok63

def hc65 : HCert := HCert.base LibAOmega6Q5R00C00.c65
theorem hok65 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨157, (some 161), 1, none⟩, ⟨74, none, 1, none⟩] hc65 = true := base_okH LibAOmega6Q5R00C00.ok65

def hc67 : HCert := HCert.base LibAOmega6Q5R00C00.c67
theorem hok67 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨74, none, 1, none⟩] hc67 = true := base_okH LibAOmega6Q5R00C00.ok67

def hc69 : HCert := HCert.base LibAOmega6Q5R00C00.c69
theorem hok69 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨163, (some 165), 1, none⟩, ⟨74, none, 1, none⟩] hc69 = true := base_okH LibAOmega6Q5R00C00.ok69

def hc71 : HCert := HCert.base LibAOmega6Q5R00C00.c71
theorem hok71 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨74, none, 1, none⟩] hc71 = true := base_okH LibAOmega6Q5R00C00.ok71

def hc73 : HCert := HCert.base LibAOmega6Q5R00C00.c73
theorem hok73 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨167, (some 171), 1, none⟩, ⟨74, none, 1, none⟩] hc73 = true := base_okH LibAOmega6Q5R00C00.ok73

def hc75 : HCert := HCert.base LibAOmega6Q5R00C00.c75
theorem hok75 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨74, none, 1, none⟩] hc75 = true := base_okH LibAOmega6Q5R00C00.ok75

def hc77 : HCert := HCert.base LibAOmega6Q5R00C00.c77
theorem hok77 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨173, (some 177), 1, none⟩, ⟨74, none, 1, none⟩] hc77 = true := base_okH LibAOmega6Q5R00C00.ok77

def hc79 : HCert := HCert.base LibAOmega6Q5R00C00.c79
theorem hok79 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨74, none, 1, none⟩] hc79 = true := base_okH LibAOmega6Q5R00C00.ok79

def hc81 : HCert := HCert.base LibAOmega6Q5R00C00.c81
theorem hok81 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨179, (some 179), 1, none⟩, ⟨74, none, 1, none⟩] hc81 = true := base_okH LibAOmega6Q5R00C00.ok81

def hc83 : HCert := HCert.base LibAOmega6Q5R00C00.c83
theorem hok83 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨74, none, 1, none⟩] hc83 = true := base_okH LibAOmega6Q5R00C00.ok83

def hc85 : HCert := HCert.base LibAOmega6Q5R00C00.c85
theorem hok85 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨181, (some 189), 1, none⟩, ⟨74, none, 1, none⟩] hc85 = true := base_okH LibAOmega6Q5R00C00.ok85

def hc87 : HCert := HCert.base LibAOmega6Q5R00C00.c87
theorem hok87 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨74, none, 1, none⟩] hc87 = true := base_okH LibAOmega6Q5R00C00.ok87

def hc89 : HCert := HCert.base LibAOmega6Q5R00C00.c89
theorem hok89 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨74, none, 1, none⟩] hc89 = true := base_okH LibAOmega6Q5R00C00.ok89

def hc91 : HCert := HCert.base LibAOmega6Q5R00C00.c91
theorem hok91 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨74, none, 1, none⟩] hc91 = true := base_okH LibAOmega6Q5R00C00.ok91

def hc93 : HCert := HCert.base LibAOmega6Q5R00C00.c93
theorem hok93 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨74, none, 1, none⟩] hc93 = true := base_okH LibAOmega6Q5R00C00.ok93

def hc95 : HCert := HCert.base LibAOmega6Q5R00C00.c95
theorem hok95 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨74, none, 1, none⟩] hc95 = true := base_okH LibAOmega6Q5R00C00.ok95

def hc97 : HCert := HCert.base LibAOmega6Q5R00C00.c97
theorem hok97 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨197, (some 197), 1, none⟩, ⟨74, none, 1, none⟩] hc97 = true := base_okH LibAOmega6Q5R00C00.ok97

def hc99 : HCert := HCert.base LibAOmega6Q5R00C00.c99
theorem hok99 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨74, none, 1, none⟩] hc99 = true := base_okH LibAOmega6Q5R00C00.ok99

def hc101 : HCert := HCert.base LibAOmega6Q5R00C00.c101
theorem hok101 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨199, (some 209), 1, none⟩, ⟨74, none, 1, none⟩] hc101 = true := base_okH LibAOmega6Q5R00C00.ok101

def hc103 : HCert := HCert.base LibAOmega6Q5R00C00.c103
theorem hok103 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨210, (some 210), 1, none⟩, ⟨74, none, 1, none⟩] hc103 = true := base_okH LibAOmega6Q5R00C00.ok103

def hc105 : HCert := HCert.base LibAOmega6Q5R00C00.c105
theorem hok105 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨211, (some 221), 1, none⟩, ⟨74, none, 1, none⟩] hc105 = true := base_okH LibAOmega6Q5R00C00.ok105

def hc107 : HCert := HCert.base LibAOmega6Q5R00C00.c107
theorem hok107 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨222, (some 222), 1, none⟩, ⟨74, none, 1, none⟩] hc107 = true := base_okH LibAOmega6Q5R00C00.ok107

def hc109 : HCert := HCert.base LibAOmega6Q5R00C00.c109
theorem hok109 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨223, (some 225), 1, none⟩, ⟨74, none, 1, none⟩] hc109 = true := base_okH LibAOmega6Q5R00C00.ok109

def hc111 : HCert := HCert.base LibAOmega6Q5R00C00.c111
theorem hok111 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨74, none, 1, none⟩] hc111 = true := base_okH LibAOmega6Q5R00C00.ok111

def hc113 : HCert := HCert.base LibAOmega6Q5R00C00.c113
theorem hok113 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨227, (some 227), 1, none⟩, ⟨74, none, 1, none⟩] hc113 = true := base_okH LibAOmega6Q5R00C00.ok113

def hc115 : HCert := HCert.base LibAOmega6Q5R00C00.c115
theorem hok115 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨228, (some 228), 1, none⟩, ⟨74, none, 1, none⟩] hc115 = true := base_okH LibAOmega6Q5R00C00.ok115

def hc117 : HCert := HCert.base LibAOmega6Q5R00C00.c117
theorem hok117 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨229, (some 231), 1, none⟩, ⟨74, none, 1, none⟩] hc117 = true := base_okH LibAOmega6Q5R00C00.ok117

def hc119 : HCert := HCert.base LibAOmega6Q5R00C00.c119
theorem hok119 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨74, none, 1, none⟩] hc119 = true := base_okH LibAOmega6Q5R00C00.ok119

def hc121 : HCert := HCert.base LibAOmega6Q5R00C00.c121
theorem hok121 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨233, (some 237), 1, none⟩, ⟨74, none, 1, none⟩] hc121 = true := base_okH LibAOmega6Q5R00C00.ok121

def hc123 : HCert := HCert.base LibAOmega6Q5R00C00.c123
theorem hok123 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨74, none, 1, none⟩] hc123 = true := base_okH LibAOmega6Q5R00C00.ok123

def hc125 : HCert := HCert.base LibAOmega6Q5R00C00.c125
theorem hok125 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨239, (some 239), 1, none⟩, ⟨74, none, 1, none⟩] hc125 = true := base_okH LibAOmega6Q5R00C00.ok125

def hc127 : HCert := HCert.base LibAOmega6Q5R00C00.c127
theorem hok127 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨74, none, 1, none⟩] hc127 = true := base_okH LibAOmega6Q5R00C00.ok127

def hc129 : HCert := HCert.base LibAOmega6Q5R00C00.c129
theorem hok129 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨241, (some 249), 1, none⟩, ⟨74, none, 1, none⟩] hc129 = true := base_okH LibAOmega6Q5R00C00.ok129

def hc131 : HCert := HCert.base LibAOmega6Q5R00C00.c131
theorem hok131 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨74, none, 1, none⟩] hc131 = true := base_okH LibAOmega6Q5R00C00.ok131

def hc133 : HCert := HCert.base LibAOmega6Q5R00C00.c133
theorem hok133 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨251, (some 255), 1, none⟩, ⟨74, none, 1, none⟩] hc133 = true := base_okH LibAOmega6Q5R00C00.ok133

def hc135 : HCert := HCert.base LibAOmega6Q5R00C00.c135
theorem hok135 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨256, (some 256), 1, none⟩, ⟨74, none, 1, none⟩] hc135 = true := base_okH LibAOmega6Q5R00C00.ok135

def hc137 : HCert := HCert.base LibAOmega6Q5R00C00.c137
theorem hok137 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨257, (some 261), 1, none⟩, ⟨74, none, 1, none⟩] hc137 = true := base_okH LibAOmega6Q5R00C00.ok137

def hc139 : HCert := HCert.base LibAOmega6Q5R00C00.c139
theorem hok139 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨74, none, 1, none⟩] hc139 = true := base_okH LibAOmega6Q5R00C00.ok139

def hc141 : HCert := HCert.base LibAOmega6Q5R00C00.c141
theorem hok141 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨263, (some 267), 1, none⟩, ⟨74, none, 1, none⟩] hc141 = true := base_okH LibAOmega6Q5R00C00.ok141

def hc143 : HCert := HCert.base LibAOmega6Q5R00C00.c143
theorem hok143 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨74, none, 1, none⟩] hc143 = true := base_okH LibAOmega6Q5R00C00.ok143

def hc145 : HCert := HCert.base LibAOmega6Q5R00C00.c145
theorem hok145 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨269, (some 269), 1, none⟩, ⟨74, none, 1, none⟩] hc145 = true := base_okH LibAOmega6Q5R00C00.ok145

def hc147 : HCert := HCert.base LibAOmega6Q5R00C00.c147
theorem hok147 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨270, (some 270), 1, none⟩, ⟨74, none, 1, none⟩] hc147 = true := base_okH LibAOmega6Q5R00C00.ok147

def hc149 : HCert := HCert.base LibAOmega6Q5R00C00.c149
theorem hok149 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨271, (some 275), 1, none⟩, ⟨74, none, 1, none⟩] hc149 = true := base_okH LibAOmega6Q5R00C00.ok149

def hc151 : HCert := HCert.base LibAOmega6Q5R00C00.c151
theorem hok151 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨276, (some 276), 1, none⟩, ⟨74, none, 1, none⟩] hc151 = true := base_okH LibAOmega6Q5R00C00.ok151

def hc153 : HCert := HCert.base LibAOmega6Q5R00C00.c153
theorem hok153 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨277, (some 279), 1, none⟩, ⟨74, none, 1, none⟩] hc153 = true := base_okH LibAOmega6Q5R00C00.ok153

def hc155 : HCert := HCert.base LibAOmega6Q5R00C00.c155
theorem hok155 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨280, (some 280), 1, none⟩, ⟨74, none, 1, none⟩] hc155 = true := base_okH LibAOmega6Q5R00C00.ok155

def hc157 : HCert := HCert.base LibAOmega6Q5R00C00.c157
theorem hok157 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨281, (some 281), 1, none⟩, ⟨74, none, 1, none⟩] hc157 = true := base_okH LibAOmega6Q5R00C00.ok157

def hc159 : HCert := HCert.base LibAOmega6Q5R00C00.c159
theorem hok159 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨282, (some 282), 1, none⟩, ⟨74, none, 1, none⟩] hc159 = true := base_okH LibAOmega6Q5R00C00.ok159

def hc161 : HCert := HCert.base LibAOmega6Q5R00C00.c161
theorem hok161 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨283, (some 291), 1, none⟩, ⟨74, none, 1, none⟩] hc161 = true := base_okH LibAOmega6Q5R00C00.ok161

def hc163 : HCert := HCert.base LibAOmega6Q5R00C00.c163
theorem hok163 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨292, (some 292), 1, none⟩, ⟨74, none, 1, none⟩] hc163 = true := base_okH LibAOmega6Q5R00C00.ok163

def hc165 : HCert := HCert.base LibAOmega6Q5R00C00.c165
theorem hok165 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨293, (some 305), 1, none⟩, ⟨74, none, 1, none⟩] hc165 = true := base_okH LibAOmega6Q5R00C00.ok165

def hc167 : HCert := HCert.base LibAOmega6Q5R00C00.c167
theorem hok167 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨306, (some 306), 1, none⟩, ⟨74, none, 1, none⟩] hc167 = true := base_okH LibAOmega6Q5R00C00.ok167

def hc169 : HCert := HCert.base LibAOmega6Q5R00C00.c169
theorem hok169 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨307, (some 309), 1, none⟩, ⟨74, none, 1, none⟩] hc169 = true := base_okH LibAOmega6Q5R00C00.ok169

def hc171 : HCert := HCert.base LibAOmega6Q5R00C00.c171
theorem hok171 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨74, none, 1, none⟩] hc171 = true := base_okH LibAOmega6Q5R00C00.ok171

def hc173 : HCert := HCert.base LibAOmega6Q5R00C00.c173
theorem hok173 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨311, (some 311), 1, none⟩, ⟨74, none, 1, none⟩] hc173 = true := base_okH LibAOmega6Q5R00C00.ok173

def hc175 : HCert := HCert.base LibAOmega6Q5R00C00.c175
theorem hok175 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨74, none, 1, none⟩] hc175 = true := base_okH LibAOmega6Q5R00C00.ok175

def hc177 : HCert := HCert.base LibAOmega6Q5R00C00.c177
theorem hok177 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨313, (some 315), 1, none⟩, ⟨74, none, 1, none⟩] hc177 = true := base_okH LibAOmega6Q5R00C00.ok177

def hc179 : HCert := HCert.base LibAOmega6Q5R00C00.c179
theorem hok179 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨316, (some 316), 1, none⟩, ⟨74, none, 1, none⟩] hc179 = true := base_okH LibAOmega6Q5R00C00.ok179

def hc181 : HCert := HCert.base LibAOmega6Q5R00C00.c181
theorem hok181 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨317, (some 329), 1, none⟩, ⟨74, none, 1, none⟩] hc181 = true := base_okH LibAOmega6Q5R00C00.ok181

def hc183 : HCert := HCert.base LibAOmega6Q5R00C00.c183
theorem hok183 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨74, none, 1, none⟩] hc183 = true := base_okH LibAOmega6Q5R00C00.ok183

def hc185 : HCert := HCert.base LibAOmega6Q5R00C00.c185
theorem hok185 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨331, (some 335), 1, none⟩, ⟨74, none, 1, none⟩] hc185 = true := base_okH LibAOmega6Q5R00C00.ok185

def hc187 : HCert := HCert.base LibAOmega6Q5R00C00.c187
theorem hok187 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨336, (some 336), 1, none⟩, ⟨74, none, 1, none⟩] hc187 = true := base_okH LibAOmega6Q5R00C00.ok187

def hc189 : HCert := HCert.base LibAOmega6Q5R00C00.c189
theorem hok189 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨337, (some 345), 1, none⟩, ⟨74, none, 1, none⟩] hc189 = true := base_okH LibAOmega6Q5R00C00.ok189

def hc191 : HCert := HCert.base LibAOmega6Q5R00C00.c191
theorem hok191 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨346, (some 346), 1, none⟩, ⟨74, none, 1, none⟩] hc191 = true := base_okH LibAOmega6Q5R00C00.ok191

def hc193 : HCert := HCert.base LibAOmega6Q5R00C00.c193
theorem hok193 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨347, (some 347), 1, none⟩, ⟨74, none, 1, none⟩] hc193 = true := base_okH LibAOmega6Q5R00C00.ok193

def hc195 : HCert := HCert.base LibAOmega6Q5R00C00.c195
theorem hok195 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨348, (some 348), 1, none⟩, ⟨74, none, 1, none⟩] hc195 = true := base_okH LibAOmega6Q5R00C00.ok195

def hc197 : HCert := HCert.base LibAOmega6Q5R00C00.c197
theorem hok197 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨349, (some 351), 1, none⟩, ⟨74, none, 1, none⟩] hc197 = true := base_okH LibAOmega6Q5R00C00.ok197

def hc199 : HCert := HCert.base LibAOmega6Q5R00C00.c199
theorem hok199 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨352, (some 352), 1, none⟩, ⟨74, none, 1, none⟩] hc199 = true := base_okH LibAOmega6Q5R00C00.ok199

def hc201 : HCert := HCert.base LibAOmega6Q5R00C00.c201
theorem hok201 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨353, (some 357), 1, none⟩, ⟨74, none, 1, none⟩] hc201 = true := base_okH LibAOmega6Q5R00C00.ok201

def hc203 : HCert := HCert.base LibAOmega6Q5R00C00.c203
theorem hok203 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨358, (some 358), 1, none⟩, ⟨74, none, 1, none⟩] hc203 = true := base_okH LibAOmega6Q5R00C00.ok203

def hc205 : HCert := HCert.base LibAOmega6Q5R00C00.c205
theorem hok205 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨359, (some 365), 1, none⟩, ⟨74, none, 1, none⟩] hc205 = true := base_okH LibAOmega6Q5R00C00.ok205

def hc207 : HCert := HCert.base LibAOmega6Q5R00C00.c207
theorem hok207 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨366, (some 366), 1, none⟩, ⟨74, none, 1, none⟩] hc207 = true := base_okH LibAOmega6Q5R00C00.ok207

def hc209 : HCert := HCert.base LibAOmega6Q5R00C00.c209
theorem hok209 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨367, (some 371), 1, none⟩, ⟨74, none, 1, none⟩] hc209 = true := base_okH LibAOmega6Q5R00C00.ok209

def hc211 : HCert := HCert.base LibAOmega6Q5R00C00.c211
theorem hok211 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨74, none, 1, none⟩] hc211 = true := base_okH LibAOmega6Q5R00C00.ok211

def hc213 : HCert := HCert.base LibAOmega6Q5R00C00.c213
theorem hok213 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨373, (some 377), 1, none⟩, ⟨74, none, 1, none⟩] hc213 = true := base_okH LibAOmega6Q5R00C00.ok213

def hc215 : HCert := HCert.base LibAOmega6Q5R00C00.c215
theorem hok215 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨378, (some 378), 1, none⟩, ⟨74, none, 1, none⟩] hc215 = true := base_okH LibAOmega6Q5R00C00.ok215

def hc217 : HCert := HCert.base LibAOmega6Q5R00C00.c217
theorem hok217 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨379, (some 381), 1, none⟩, ⟨74, none, 1, none⟩] hc217 = true := base_okH LibAOmega6Q5R00C00.ok217

def hc219 : HCert := HCert.base LibAOmega6Q5R00C00.c219
theorem hok219 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨382, (some 382), 1, none⟩, ⟨74, none, 1, none⟩] hc219 = true := base_okH LibAOmega6Q5R00C00.ok219

def hc221 : HCert := HCert.base LibAOmega6Q5R00C00.c221
theorem hok221 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨383, (some 387), 1, none⟩, ⟨74, none, 1, none⟩] hc221 = true := base_okH LibAOmega6Q5R00C00.ok221

def hc223 : HCert := HCert.base LibAOmega6Q5R00C00.c223
theorem hok223 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨388, (some 388), 1, none⟩, ⟨74, none, 1, none⟩] hc223 = true := base_okH LibAOmega6Q5R00C00.ok223

def hc225 : HCert := HCert.base LibAOmega6Q5R00C00.c225
theorem hok225 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨389, (some 395), 1, none⟩, ⟨74, none, 1, none⟩] hc225 = true := base_okH LibAOmega6Q5R00C00.ok225

def hc227 : HCert := HCert.base LibAOmega6Q5R00C00.c227
theorem hok227 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨396, (some 396), 1, none⟩, ⟨74, none, 1, none⟩] hc227 = true := base_okH LibAOmega6Q5R00C00.ok227

def hc229 : HCert := HCert.base LibAOmega6Q5R00C00.c229
theorem hok229 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨397, (some 399), 1, none⟩, ⟨74, none, 1, none⟩] hc229 = true := base_okH LibAOmega6Q5R00C00.ok229

def hc231 : HCert := HCert.base LibAOmega6Q5R00C00.c231
theorem hok231 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨400, (some 400), 1, none⟩, ⟨74, none, 1, none⟩] hc231 = true := base_okH LibAOmega6Q5R00C00.ok231

def hc233 : HCert := HCert.base LibAOmega6Q5R00C00.c233
theorem hok233 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨401, (some 407), 1, none⟩, ⟨74, none, 1, none⟩] hc233 = true := base_okH LibAOmega6Q5R00C00.ok233

def hc235 : HCert := HCert.base LibAOmega6Q5R00C00.c235
theorem hok235 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨408, (some 408), 1, none⟩, ⟨74, none, 1, none⟩] hc235 = true := base_okH LibAOmega6Q5R00C00.ok235

def hc237 : HCert := HCert.base LibAOmega6Q5R00C00.c237
theorem hok237 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨409, (some 417), 1, none⟩, ⟨74, none, 1, none⟩] hc237 = true := base_okH LibAOmega6Q5R00C00.ok237

def hc239 : HCert := HCert.base LibAOmega6Q5R00C00.c239
theorem hok239 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨418, (some 418), 1, none⟩, ⟨74, none, 1, none⟩] hc239 = true := base_okH LibAOmega6Q5R00C00.ok239

def hc241 : HCert := HCert.base LibAOmega6Q5R00C00.c241
theorem hok241 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨419, (some 419), 1, none⟩, ⟨74, none, 1, none⟩] hc241 = true := base_okH LibAOmega6Q5R00C00.ok241

def hc243 : HCert := HCert.base LibAOmega6Q5R00C00.c243
theorem hok243 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨420, (some 420), 1, none⟩, ⟨74, none, 1, none⟩] hc243 = true := base_okH LibAOmega6Q5R00C00.ok243

def hc245 : HCert := HCert.base LibAOmega6Q5R00C00.c245
theorem hok245 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨421, (some 429), 1, none⟩, ⟨74, none, 1, none⟩] hc245 = true := base_okH LibAOmega6Q5R00C00.ok245

def hc247 : HCert := HCert.base LibAOmega6Q5R00C00.c247
theorem hok247 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨430, (some 430), 1, none⟩, ⟨74, none, 1, none⟩] hc247 = true := base_okH LibAOmega6Q5R00C00.ok247

def hc249 : HCert := HCert.base LibAOmega6Q5R00C00.c249
theorem hok249 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨431, (some 431), 1, none⟩, ⟨74, none, 1, none⟩] hc249 = true := base_okH LibAOmega6Q5R00C00.ok249

def hc251 : HCert := HCert.base LibAOmega6Q5R00C00.c251
theorem hok251 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨74, none, 1, none⟩] hc251 = true := base_okH LibAOmega6Q5R00C00.ok251

def hc253 : HCert := HCert.base LibAOmega6Q5R00C00.c253
theorem hok253 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨433, (some 437), 1, none⟩, ⟨74, none, 1, none⟩] hc253 = true := base_okH LibAOmega6Q5R00C00.ok253

def hc255 : HCert := HCert.base LibAOmega6Q5R00C00.c255
theorem hok255 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨74, none, 1, none⟩] hc255 = true := base_okH LibAOmega6Q5R00C00.ok255

def hc257 : HCert := HCert.base LibAOmega6Q5R00C00.c257
theorem hok257 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨439, (some 441), 1, none⟩, ⟨74, none, 1, none⟩] hc257 = true := base_okH LibAOmega6Q5R00C00.ok257

def hc259 : HCert := HCert.base LibAOmega6Q5R00C00.c259
theorem hok259 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨74, none, 1, none⟩] hc259 = true := base_okH LibAOmega6Q5R00C00.ok259

def hc261 : HCert := HCert.base LibAOmega6Q5R00C00.c261
theorem hok261 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨443, (some 447), 1, none⟩, ⟨74, none, 1, none⟩] hc261 = true := base_okH LibAOmega6Q5R00C00.ok261

def hc263 : HCert := HCert.base LibAOmega6Q5R00C00.c263
theorem hok263 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨448, (some 448), 1, none⟩, ⟨74, none, 1, none⟩] hc263 = true := base_okH LibAOmega6Q5R00C00.ok263

def hc265 : HCert := HCert.base LibAOmega6Q5R00C00.c265
theorem hok265 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨449, (some 455), 1, none⟩, ⟨74, none, 1, none⟩] hc265 = true := base_okH LibAOmega6Q5R00C00.ok265

def hc267 : HCert := HCert.base LibAOmega6Q5R00C00.c267
theorem hok267 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨456, (some 456), 1, none⟩, ⟨74, none, 1, none⟩] hc267 = true := base_okH LibAOmega6Q5R00C00.ok267

def hc269 : HCert := HCert.base LibAOmega6Q5R00C00.c269
theorem hok269 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨457, (some 459), 1, none⟩, ⟨74, none, 1, none⟩] hc269 = true := base_okH LibAOmega6Q5R00C00.ok269

def hc271 : HCert := HCert.base LibAOmega6Q5R00C00.c271
theorem hok271 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨460, (some 460), 1, none⟩, ⟨74, none, 1, none⟩] hc271 = true := base_okH LibAOmega6Q5R00C00.ok271

def hc273 : HCert := HCert.base LibAOmega6Q5R00C00.c273
theorem hok273 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨461, (some 461), 1, none⟩, ⟨74, none, 1, none⟩] hc273 = true := base_okH LibAOmega6Q5R00C00.ok273

def hc275 : HCert := HCert.base LibAOmega6Q5R00C00.c275
theorem hok275 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨462, (some 462), 1, none⟩, ⟨74, none, 1, none⟩] hc275 = true := base_okH LibAOmega6Q5R00C00.ok275

def hc277 : HCert := HCert.base LibAOmega6Q5R00C00.c277
theorem hok277 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨463, (some 465), 1, none⟩, ⟨74, none, 1, none⟩] hc277 = true := base_okH LibAOmega6Q5R00C00.ok277

def hc279 : HCert := HCert.base LibAOmega6Q5R00C00.c279
theorem hok279 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨466, (some 466), 1, none⟩, ⟨74, none, 1, none⟩] hc279 = true := base_okH LibAOmega6Q5R00C00.ok279

def hc281 : HCert := HCert.base LibAOmega6Q5R00C00.c281
theorem hok281 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨467, (some 477), 1, none⟩, ⟨74, none, 1, none⟩] hc281 = true := base_okH LibAOmega6Q5R00C00.ok281

def hc283 : HCert := HCert.base LibAOmega6Q5R00C00.c283
theorem hok283 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨478, (some 478), 1, none⟩, ⟨74, none, 1, none⟩] hc283 = true := base_okH LibAOmega6Q5R00C00.ok283

def hc285 : HCert := HCert.base LibAOmega6Q5R00C00.c285
theorem hok285 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨479, (some 485), 1, none⟩, ⟨74, none, 1, none⟩] hc285 = true := base_okH LibAOmega6Q5R00C00.ok285

def hc287 : HCert := HCert.base LibAOmega6Q5R00C00.c287
theorem hok287 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨486, (some 486), 1, none⟩, ⟨74, none, 1, none⟩] hc287 = true := base_okH LibAOmega6Q5R00C00.ok287

def hc289 : HCert := HCert.base LibAOmega6Q5R00C00.c289
theorem hok289 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨487, (some 489), 1, none⟩, ⟨74, none, 1, none⟩] hc289 = true := base_okH LibAOmega6Q5R00C00.ok289

def hc291 : HCert := HCert.base LibAOmega6Q5R00C00.c291
theorem hok291 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨490, (some 490), 1, none⟩, ⟨74, none, 1, none⟩] hc291 = true := base_okH LibAOmega6Q5R00C00.ok291

def hc293 : HCert := HCert.base LibAOmega6Q5R00C00.c293
theorem hok293 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨491, (some 497), 1, none⟩, ⟨74, none, 1, none⟩] hc293 = true := base_okH LibAOmega6Q5R00C00.ok293

def hc295 : HCert := HCert.base LibAOmega6Q5R00C00.c295
theorem hok295 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨498, (some 498), 1, none⟩, ⟨74, none, 1, none⟩] hc295 = true := base_okH LibAOmega6Q5R00C00.ok295

def hc297 : HCert := HCert.base LibAOmega6Q5R00C00.c297
theorem hok297 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨499, (some 501), 1, none⟩, ⟨74, none, 1, none⟩] hc297 = true := base_okH LibAOmega6Q5R00C00.ok297

def hc299 : HCert := HCert.base LibAOmega6Q5R00C00.c299
theorem hok299 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨502, (some 502), 1, none⟩, ⟨74, none, 1, none⟩] hc299 = true := base_okH LibAOmega6Q5R00C00.ok299

def hc301 : HCert := HCert.base LibAOmega6Q5R00C00.c301
theorem hok301 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨503, (some 507), 1, none⟩, ⟨74, none, 1, none⟩] hc301 = true := base_okH LibAOmega6Q5R00C00.ok301

def hc303 : HCert := HCert.base LibAOmega6Q5R00C00.c303
theorem hok303 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨508, (some 508), 1, none⟩, ⟨74, none, 1, none⟩] hc303 = true := base_okH LibAOmega6Q5R00C00.ok303

def hc305 : HCert := HCert.base LibAOmega6Q5R00C00.c305
theorem hok305 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨509, (some 519), 1, none⟩, ⟨74, none, 1, none⟩] hc305 = true := base_okH LibAOmega6Q5R00C00.ok305

def hc307 : HCert := HCert.base LibAOmega6Q5R00C00.c307
theorem hok307 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨520, (some 520), 1, none⟩, ⟨74, none, 1, none⟩] hc307 = true := base_okH LibAOmega6Q5R00C00.ok307

def hc309 : HCert := HCert.base LibAOmega6Q5R00C00.c309
theorem hok309 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨521, (some 521), 1, none⟩, ⟨74, none, 1, none⟩] hc309 = true := base_okH LibAOmega6Q5R00C00.ok309

def hc311 : HCert := HCert.base LibAOmega6Q5R00C00.c311
theorem hok311 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨522, (some 522), 1, none⟩, ⟨74, none, 1, none⟩] hc311 = true := base_okH LibAOmega6Q5R00C00.ok311

def hc313 : HCert := HCert.base LibAOmega6Q5R00C00.c313
theorem hok313 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨523, (some 539), 1, none⟩, ⟨74, none, 1, none⟩] hc313 = true := base_okH LibAOmega6Q5R00C00.ok313

def hc315 : HCert := HCert.base LibAOmega6Q5R00C00.c315
theorem hok315 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨540, (some 540), 1, none⟩, ⟨74, none, 1, none⟩] hc315 = true := base_okH LibAOmega6Q5R00C00.ok315

def hc317 : HCert := HCert.base LibAOmega6Q5R00C00.c317
theorem hok317 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨541, (some 545), 1, none⟩, ⟨74, none, 1, none⟩] hc317 = true := base_okH LibAOmega6Q5R00C00.ok317

def hc319 : HCert := HCert.base LibAOmega6Q5R00C00.c319
theorem hok319 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨546, (some 546), 1, none⟩, ⟨74, none, 1, none⟩] hc319 = true := base_okH LibAOmega6Q5R00C00.ok319

def hc321 : HCert := HCert.base LibAOmega6Q5R00C00.c321
theorem hok321 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨547, (some 555), 1, none⟩, ⟨74, none, 1, none⟩] hc321 = true := base_okH LibAOmega6Q5R00C00.ok321

def hc323 : HCert := HCert.base LibAOmega6Q5R00C00.c323
theorem hok323 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨556, (some 556), 1, none⟩, ⟨74, none, 1, none⟩] hc323 = true := base_okH LibAOmega6Q5R00C00.ok323

def hc325 : HCert := HCert.base LibAOmega6Q5R00C00.c325
theorem hok325 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨557, (some 561), 1, none⟩, ⟨74, none, 1, none⟩] hc325 = true := base_okH LibAOmega6Q5R00C00.ok325

def hc327 : HCert := HCert.base LibAOmega6Q5R00C00.c327
theorem hok327 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨562, (some 562), 1, none⟩, ⟨74, none, 1, none⟩] hc327 = true := base_okH LibAOmega6Q5R00C00.ok327

def hc329 : HCert := HCert.base LibAOmega6Q5R00C00.c329
theorem hok329 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨563, (some 567), 1, none⟩, ⟨74, none, 1, none⟩] hc329 = true := base_okH LibAOmega6Q5R00C00.ok329

def hc331 : HCert := HCert.base LibAOmega6Q5R00C00.c331
theorem hok331 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨568, (some 568), 1, none⟩, ⟨74, none, 1, none⟩] hc331 = true := base_okH LibAOmega6Q5R00C00.ok331

def hc333 : HCert := HCert.base LibAOmega6Q5R00C00.c333
theorem hok333 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨569, (some 569), 1, none⟩, ⟨74, none, 1, none⟩] hc333 = true := base_okH LibAOmega6Q5R00C00.ok333

def hc335 : HCert := HCert.base LibAOmega6Q5R00C00.c335
theorem hok335 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨570, (some 570), 1, none⟩, ⟨74, none, 1, none⟩] hc335 = true := base_okH LibAOmega6Q5R00C00.ok335

def hc337 : HCert := HCert.base LibAOmega6Q5R00C00.c337
theorem hok337 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨571, (some 575), 1, none⟩, ⟨74, none, 1, none⟩] hc337 = true := base_okH LibAOmega6Q5R00C00.ok337

def hc339 : HCert := HCert.base LibAOmega6Q5R00C00.c339
theorem hok339 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨576, (some 576), 1, none⟩, ⟨74, none, 1, none⟩] hc339 = true := base_okH LibAOmega6Q5R00C00.ok339

def hc341 : HCert := HCert.base LibAOmega6Q5R00C00.c341
theorem hok341 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨577, (some 585), 1, none⟩, ⟨74, none, 1, none⟩] hc341 = true := base_okH LibAOmega6Q5R00C00.ok341

def hc343 : HCert := HCert.base LibAOmega6Q5R00C00.c343
theorem hok343 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨586, (some 586), 1, none⟩, ⟨74, none, 1, none⟩] hc343 = true := base_okH LibAOmega6Q5R00C00.ok343

def hc345 : HCert := HCert.base LibAOmega6Q5R00C00.c345
theorem hok345 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨587, (some 591), 1, none⟩, ⟨74, none, 1, none⟩] hc345 = true := base_okH LibAOmega6Q5R00C00.ok345

def hc347 : HCert := HCert.base LibAOmega6Q5R00C00.c347
theorem hok347 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨592, (some 592), 1, none⟩, ⟨74, none, 1, none⟩] hc347 = true := base_okH LibAOmega6Q5R00C00.ok347

def hc349 : HCert := HCert.base LibAOmega6Q5R00C00.c349
theorem hok349 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨593, (some 597), 1, none⟩, ⟨74, none, 1, none⟩] hc349 = true := base_okH LibAOmega6Q5R00C00.ok349

def hc351 : HCert := HCert.base LibAOmega6Q5R00C00.c351
theorem hok351 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨598, (some 598), 1, none⟩, ⟨74, none, 1, none⟩] hc351 = true := base_okH LibAOmega6Q5R00C00.ok351

def hc353 : HCert := HCert.base LibAOmega6Q5R00C00.c353
theorem hok353 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨599, (some 599), 1, none⟩, ⟨74, none, 1, none⟩] hc353 = true := base_okH LibAOmega6Q5R00C00.ok353

def hc355 : HCert := HCert.base LibAOmega6Q5R00C00.c355
theorem hok355 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨600, (some 600), 1, none⟩, ⟨74, none, 1, none⟩] hc355 = true := base_okH LibAOmega6Q5R00C00.ok355

def hc357 : HCert := HCert.base LibAOmega6Q5R00C00.c357
theorem hok357 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨601, (some 605), 1, none⟩, ⟨74, none, 1, none⟩] hc357 = true := base_okH LibAOmega6Q5R00C00.ok357

def hc359 : HCert := HCert.base LibAOmega6Q5R00C00.c359
theorem hok359 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨606, (some 606), 1, none⟩, ⟨74, none, 1, none⟩] hc359 = true := base_okH LibAOmega6Q5R00C00.ok359

def hc361 : HCert := HCert.base LibAOmega6Q5R00C00.c361
theorem hok361 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨607, (some 611), 1, none⟩, ⟨74, none, 1, none⟩] hc361 = true := base_okH LibAOmega6Q5R00C00.ok361

def hc363 : HCert := HCert.base LibAOmega6Q5R00C00.c363
theorem hok363 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨612, (some 612), 1, none⟩, ⟨74, none, 1, none⟩] hc363 = true := base_okH LibAOmega6Q5R00C00.ok363

def hc365 : HCert := HCert.base LibAOmega6Q5R00C00.c365
theorem hok365 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨613, (some 615), 1, none⟩, ⟨74, none, 1, none⟩] hc365 = true := base_okH LibAOmega6Q5R00C00.ok365

def hc367 : HCert := HCert.base LibAOmega6Q5R00C00.c367
theorem hok367 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨616, (some 616), 1, none⟩, ⟨74, none, 1, none⟩] hc367 = true := base_okH LibAOmega6Q5R00C00.ok367

def hc369 : HCert := HCert.base LibAOmega6Q5R00C00.c369
theorem hok369 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨617, (some 617), 1, none⟩, ⟨74, none, 1, none⟩] hc369 = true := base_okH LibAOmega6Q5R00C00.ok369

def hc371 : HCert := HCert.base LibAOmega6Q5R00C00.c371
theorem hok371 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨618, (some 618), 1, none⟩, ⟨74, none, 1, none⟩] hc371 = true := base_okH LibAOmega6Q5R00C00.ok371

def hc373 : HCert := HCert.base LibAOmega6Q5R00C00.c373
theorem hok373 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨619, (some 629), 1, none⟩, ⟨74, none, 1, none⟩] hc373 = true := base_okH LibAOmega6Q5R00C00.ok373

def hc375 : HCert := HCert.base LibAOmega6Q5R00C00.c375
theorem hok375 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨630, (some 630), 1, none⟩, ⟨74, none, 1, none⟩] hc375 = true := base_okH LibAOmega6Q5R00C00.ok375

def hc377 : HCert := HCert.base LibAOmega6Q5R00C00.c377
theorem hok377 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨631, (some 639), 1, none⟩, ⟨74, none, 1, none⟩] hc377 = true := base_okH LibAOmega6Q5R00C00.ok377

def hc379 : HCert := HCert.base LibAOmega6Q5R00C00.c379
theorem hok379 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨640, (some 640), 1, none⟩, ⟨74, none, 1, none⟩] hc379 = true := base_okH LibAOmega6Q5R00C00.ok379

def hc381 : HCert := HCert.base LibAOmega6Q5R00C00.c381
theorem hok381 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨641, (some 641), 1, none⟩, ⟨74, none, 1, none⟩] hc381 = true := base_okH LibAOmega6Q5R00C00.ok381

def hc383 : HCert := HCert.base LibAOmega6Q5R00C00.c383
theorem hok383 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨642, (some 642), 1, none⟩, ⟨74, none, 1, none⟩] hc383 = true := base_okH LibAOmega6Q5R00C00.ok383

def hc385 : HCert := HCert.base LibAOmega6Q5R00C00.c385
theorem hok385 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨643, (some 645), 1, none⟩, ⟨74, none, 1, none⟩] hc385 = true := base_okH LibAOmega6Q5R00C00.ok385

def hc387 : HCert := HCert.base LibAOmega6Q5R00C00.c387
theorem hok387 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨646, (some 646), 1, none⟩, ⟨74, none, 1, none⟩] hc387 = true := base_okH LibAOmega6Q5R00C00.ok387

def hc389 : HCert := HCert.base LibAOmega6Q5R00C00.c389
theorem hok389 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨647, (some 651), 1, none⟩, ⟨74, none, 1, none⟩] hc389 = true := base_okH LibAOmega6Q5R00C00.ok389

def hc391 : HCert := HCert.base LibAOmega6Q5R00C00.c391
theorem hok391 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨652, (some 652), 1, none⟩, ⟨74, none, 1, none⟩] hc391 = true := base_okH LibAOmega6Q5R00C00.ok391

def hc393 : HCert := HCert.base LibAOmega6Q5R00C00.c393
theorem hok393 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨653, (some 657), 1, none⟩, ⟨74, none, 1, none⟩] hc393 = true := base_okH LibAOmega6Q5R00C00.ok393

def hc395 : HCert := HCert.base LibAOmega6Q5R00C00.c395
theorem hok395 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨658, (some 658), 1, none⟩, ⟨74, none, 1, none⟩] hc395 = true := base_okH LibAOmega6Q5R00C00.ok395

def hc397 : HCert := HCert.base LibAOmega6Q5R00C00.c397
theorem hok397 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨659, (some 659), 1, none⟩, ⟨74, none, 1, none⟩] hc397 = true := base_okH LibAOmega6Q5R00C00.ok397

def hc399 : HCert := HCert.base LibAOmega6Q5R00C00.c399
theorem hok399 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨660, (some 660), 1, none⟩, ⟨74, none, 1, none⟩] hc399 = true := base_okH LibAOmega6Q5R00C00.ok399

def hc401 : HCert := HCert.base LibAOmega6Q5R00C00.c401
theorem hok401 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨661, (some 671), 1, none⟩, ⟨74, none, 1, none⟩] hc401 = true := base_okH LibAOmega6Q5R00C00.ok401

def hc403 : HCert := HCert.base LibAOmega6Q5R00C00.c403
theorem hok403 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨672, (some 672), 1, none⟩, ⟨74, none, 1, none⟩] hc403 = true := base_okH LibAOmega6Q5R00C00.ok403

def hc405 : HCert := HCert.base LibAOmega6Q5R00C00.c405
theorem hok405 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨673, (some 675), 1, none⟩, ⟨74, none, 1, none⟩] hc405 = true := base_okH LibAOmega6Q5R00C00.ok405

def hc407 : HCert := HCert.base LibAOmega6Q5R00C00.c407
theorem hok407 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨676, (some 676), 1, none⟩, ⟨74, none, 1, none⟩] hc407 = true := base_okH LibAOmega6Q5R00C00.ok407

def hc409 : HCert := HCert.base LibAOmega6Q5R00C00.c409
theorem hok409 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨677, (some 681), 1, none⟩, ⟨74, none, 1, none⟩] hc409 = true := base_okH LibAOmega6Q5R00C00.ok409

def hc411 : HCert := HCert.base LibAOmega6Q5R00C00.c411
theorem hok411 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨682, (some 682), 1, none⟩, ⟨74, none, 1, none⟩] hc411 = true := base_okH LibAOmega6Q5R00C00.ok411

def hc413 : HCert := HCert.base LibAOmega6Q5R00C00.c413
theorem hok413 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨683, (some 689), 1, none⟩, ⟨74, none, 1, none⟩] hc413 = true := base_okH LibAOmega6Q5R00C00.ok413

def hc415 : HCert := HCert.base LibAOmega6Q5R00C00.c415
theorem hok415 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨690, (some 690), 1, none⟩, ⟨74, none, 1, none⟩] hc415 = true := base_okH LibAOmega6Q5R00C00.ok415

def hc417 : HCert := HCert.base LibAOmega6Q5R00C00.c417
theorem hok417 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨691, (some 699), 1, none⟩, ⟨74, none, 1, none⟩] hc417 = true := base_okH LibAOmega6Q5R00C00.ok417

def hc419 : HCert := HCert.base LibAOmega6Q5R00C00.c419
theorem hok419 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨700, (some 700), 1, none⟩, ⟨74, none, 1, none⟩] hc419 = true := base_okH LibAOmega6Q5R00C00.ok419

def hc421 : HCert := HCert.base LibAOmega6Q5R00C00.c421
theorem hok421 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨701, (some 707), 1, none⟩, ⟨74, none, 1, none⟩] hc421 = true := base_okH LibAOmega6Q5R00C00.ok421

def hc423 : HCert := HCert.base LibAOmega6Q5R00C00.c423
theorem hok423 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨708, (some 708), 1, none⟩, ⟨74, none, 1, none⟩] hc423 = true := base_okH LibAOmega6Q5R00C00.ok423

def hc425 : HCert := HCert.base LibAOmega6Q5R00C00.c425
theorem hok425 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨709, (some 717), 1, none⟩, ⟨74, none, 1, none⟩] hc425 = true := base_okH LibAOmega6Q5R00C00.ok425

def hc427 : HCert := HCert.base LibAOmega6Q5R00C00.c427
theorem hok427 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨718, (some 718), 1, none⟩, ⟨74, none, 1, none⟩] hc427 = true := base_okH LibAOmega6Q5R00C00.ok427

def hc429 : HCert := HCert.base LibAOmega6Q5R00C00.c429
theorem hok429 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨719, (some 725), 1, none⟩, ⟨74, none, 1, none⟩] hc429 = true := base_okH LibAOmega6Q5R00C00.ok429

def hc431 : HCert := HCert.base LibAOmega6Q5R00C00.c431
theorem hok431 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨726, (some 726), 1, none⟩, ⟨74, none, 1, none⟩] hc431 = true := base_okH LibAOmega6Q5R00C00.ok431

def hc433 : HCert := HCert.base LibAOmega6Q5R00C00.c433
theorem hok433 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨727, (some 731), 1, none⟩, ⟨74, none, 1, none⟩] hc433 = true := base_okH LibAOmega6Q5R00C00.ok433

def hc435 : HCert := HCert.base LibAOmega6Q5R00C00.c435
theorem hok435 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨732, (some 732), 1, none⟩, ⟨74, none, 1, none⟩] hc435 = true := base_okH LibAOmega6Q5R00C00.ok435

def hc437 : HCert := HCert.base LibAOmega6Q5R00C00.c437
theorem hok437 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨733, (some 737), 1, none⟩, ⟨74, none, 1, none⟩] hc437 = true := base_okH LibAOmega6Q5R00C00.ok437

def hc439 : HCert := HCert.base LibAOmega6Q5R00C00.c439
theorem hok439 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨738, (some 738), 1, none⟩, ⟨74, none, 1, none⟩] hc439 = true := base_okH LibAOmega6Q5R00C00.ok439

def hc441 : HCert := HCert.base LibAOmega6Q5R00C00.c441
theorem hok441 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨739, (some 741), 1, none⟩, ⟨74, none, 1, none⟩] hc441 = true := base_okH LibAOmega6Q5R00C00.ok441

def hc443 : HCert := HCert.base LibAOmega6Q5R00C00.c443
theorem hok443 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨742, (some 742), 1, none⟩, ⟨74, none, 1, none⟩] hc443 = true := base_okH LibAOmega6Q5R00C00.ok443

def hc445 : HCert := HCert.base LibAOmega6Q5R00C00.c445
theorem hok445 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨743, (some 749), 1, none⟩, ⟨74, none, 1, none⟩] hc445 = true := base_okH LibAOmega6Q5R00C00.ok445

def hc447 : HCert := HCert.base LibAOmega6Q5R00C00.c447
theorem hok447 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨750, (some 750), 1, none⟩, ⟨74, none, 1, none⟩] hc447 = true := base_okH LibAOmega6Q5R00C00.ok447

def hc449 : HCert := HCert.base LibAOmega6Q5R00C00.c449
theorem hok449 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨751, (some 755), 1, none⟩, ⟨74, none, 1, none⟩] hc449 = true := base_okH LibAOmega6Q5R00C00.ok449

def hc451 : HCert := HCert.base LibAOmega6Q5R00C00.c451
theorem hok451 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨756, (some 756), 1, none⟩, ⟨74, none, 1, none⟩] hc451 = true := base_okH LibAOmega6Q5R00C00.ok451

def hc453 : HCert := HCert.base LibAOmega6Q5R00C00.c453
theorem hok453 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨757, (some 759), 1, none⟩, ⟨74, none, 1, none⟩] hc453 = true := base_okH LibAOmega6Q5R00C00.ok453

def hc455 : HCert := HCert.base LibAOmega6Q5R00C00.c455
theorem hok455 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨760, (some 760), 1, none⟩, ⟨74, none, 1, none⟩] hc455 = true := base_okH LibAOmega6Q5R00C00.ok455

def hc457 : HCert := HCert.base LibAOmega6Q5R00C00.c457
theorem hok457 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨761, (some 767), 1, none⟩, ⟨74, none, 1, none⟩] hc457 = true := base_okH LibAOmega6Q5R00C00.ok457

def hc459 : HCert := HCert.base LibAOmega6Q5R00C00.c459
theorem hok459 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨768, (some 768), 1, none⟩, ⟨74, none, 1, none⟩] hc459 = true := base_okH LibAOmega6Q5R00C00.ok459

def hc461 : HCert := HCert.base LibAOmega6Q5R00C00.c461
theorem hok461 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨769, (some 771), 1, none⟩, ⟨74, none, 1, none⟩] hc461 = true := base_okH LibAOmega6Q5R00C00.ok461

def hc463 : HCert := HCert.base LibAOmega6Q5R00C00.c463
theorem hok463 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨772, (some 772), 1, none⟩, ⟨74, none, 1, none⟩] hc463 = true := base_okH LibAOmega6Q5R00C00.ok463

def hc465 : HCert := HCert.base LibAOmega6Q5R00C00.c465
theorem hok465 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨773, (some 785), 1, none⟩, ⟨74, none, 1, none⟩] hc465 = true := base_okH LibAOmega6Q5R00C00.ok465

def hc467 : HCert := HCert.base LibAOmega6Q5R00C00.c467
theorem hok467 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨786, (some 786), 1, none⟩, ⟨74, none, 1, none⟩] hc467 = true := base_okH LibAOmega6Q5R00C00.ok467

def hc469 : HCert := HCert.base LibAOmega6Q5R00C00.c469
theorem hok469 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨787, (some 795), 1, none⟩, ⟨74, none, 1, none⟩] hc469 = true := base_okH LibAOmega6Q5R00C00.ok469

def hc471 : HCert := HCert.base LibAOmega6Q5R00C00.c471
theorem hok471 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨796, (some 796), 1, none⟩, ⟨74, none, 1, none⟩] hc471 = true := base_okH LibAOmega6Q5R00C00.ok471

def hc473 : HCert := HCert.base LibAOmega6Q5R00C00.c473
theorem hok473 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨797, (some 807), 1, none⟩, ⟨74, none, 1, none⟩] hc473 = true := base_okH LibAOmega6Q5R00C00.ok473

def hc475 : HCert := HCert.base LibAOmega6Q5R00C00.c475
theorem hok475 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨808, (some 808), 1, none⟩, ⟨74, none, 1, none⟩] hc475 = true := base_okH LibAOmega6Q5R00C00.ok475

def hc477 : HCert := HCert.base LibAOmega6Q5R00C00.c477
theorem hok477 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨809, (some 809), 1, none⟩, ⟨74, none, 1, none⟩] hc477 = true := base_okH LibAOmega6Q5R00C00.ok477

def hc479 : HCert := HCert.base LibAOmega6Q5R00C00.c479
theorem hok479 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨810, (some 810), 1, none⟩, ⟨74, none, 1, none⟩] hc479 = true := base_okH LibAOmega6Q5R00C00.ok479

def hc481 : HCert := HCert.base LibAOmega6Q5R00C00.c481
theorem hok481 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨811, (some 819), 1, none⟩, ⟨74, none, 1, none⟩] hc481 = true := base_okH LibAOmega6Q5R00C00.ok481

def hc483 : HCert := HCert.base LibAOmega6Q5R00C00.c483
theorem hok483 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨820, (some 820), 1, none⟩, ⟨74, none, 1, none⟩] hc483 = true := base_okH LibAOmega6Q5R00C00.ok483

def hc485 : HCert := HCert.base LibAOmega6Q5R00C00.c485
theorem hok485 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨821, (some 821), 1, none⟩, ⟨74, none, 1, none⟩] hc485 = true := base_okH LibAOmega6Q5R00C00.ok485

def hc487 : HCert := HCert.base LibAOmega6Q5R00C00.c487
theorem hok487 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨822, (some 822), 1, none⟩, ⟨74, none, 1, none⟩] hc487 = true := base_okH LibAOmega6Q5R00C00.ok487

def hc489 : HCert := HCert.base LibAOmega6Q5R00C00.c489
theorem hok489 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨823, (some 825), 1, none⟩, ⟨74, none, 1, none⟩] hc489 = true := base_okH LibAOmega6Q5R00C00.ok489

def hc491 : HCert := HCert.base LibAOmega6Q5R00C00.c491
theorem hok491 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨826, (some 826), 1, none⟩, ⟨74, none, 1, none⟩] hc491 = true := base_okH LibAOmega6Q5R00C00.ok491

def hc493 : HCert := HCert.base LibAOmega6Q5R00C00.c493
theorem hok493 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨827, (some 827), 1, none⟩, ⟨74, none, 1, none⟩] hc493 = true := base_okH LibAOmega6Q5R00C00.ok493

def hc495 : HCert := HCert.base LibAOmega6Q5R00C00.c495
theorem hok495 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨828, (some 828), 1, none⟩, ⟨74, none, 1, none⟩] hc495 = true := base_okH LibAOmega6Q5R00C00.ok495

def hc497 : HCert := HCert.base LibAOmega6Q5R00C00.c497
theorem hok497 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨829, (some 837), 1, none⟩, ⟨74, none, 1, none⟩] hc497 = true := base_okH LibAOmega6Q5R00C00.ok497

def hc499 : HCert := HCert.base LibAOmega6Q5R00C00.c499
theorem hok499 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨838, (some 838), 1, none⟩, ⟨74, none, 1, none⟩] hc499 = true := base_okH LibAOmega6Q5R00C00.ok499

def hc501 : HCert := HCert.base LibAOmega6Q5R00C00.c501
theorem hok501 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨839, (some 851), 1, none⟩, ⟨74, none, 1, none⟩] hc501 = true := base_okH LibAOmega6Q5R00C00.ok501

def hc503 : HCert := HCert.base LibAOmega6Q5R00C00.c503
theorem hok503 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨852, (some 852), 1, none⟩, ⟨74, none, 1, none⟩] hc503 = true := base_okH LibAOmega6Q5R00C00.ok503

def hc505 : HCert := HCert.base LibAOmega6Q5R00C00.c505
theorem hok505 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨853, (some 855), 1, none⟩, ⟨74, none, 1, none⟩] hc505 = true := base_okH LibAOmega6Q5R00C00.ok505

def hc507 : HCert := HCert.base LibAOmega6Q5R00C00.c507
theorem hok507 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨856, (some 856), 1, none⟩, ⟨74, none, 1, none⟩] hc507 = true := base_okH LibAOmega6Q5R00C00.ok507

def hc509 : HCert := HCert.base LibAOmega6Q5R00C00.c509
theorem hok509 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨857, (some 857), 1, none⟩, ⟨74, none, 1, none⟩] hc509 = true := base_okH LibAOmega6Q5R00C00.ok509

def hc511 : HCert := HCert.base LibAOmega6Q5R00C00.c511
theorem hok511 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨858, (some 858), 1, none⟩, ⟨74, none, 1, none⟩] hc511 = true := base_okH LibAOmega6Q5R00C00.ok511

def hc513 : HCert := HCert.base LibAOmega6Q5R00C00.c513
theorem hok513 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨859, (some 861), 1, none⟩, ⟨74, none, 1, none⟩] hc513 = true := base_okH LibAOmega6Q5R00C00.ok513

def hc515 : HCert := HCert.base LibAOmega6Q5R00C00.c515
theorem hok515 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨862, (some 862), 1, none⟩, ⟨74, none, 1, none⟩] hc515 = true := base_okH LibAOmega6Q5R00C00.ok515

def hc517 : HCert := HCert.base LibAOmega6Q5R00C00.c517
theorem hok517 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨863, (some 875), 1, none⟩, ⟨74, none, 1, none⟩] hc517 = true := base_okH LibAOmega6Q5R00C00.ok517

def hc519 : HCert := HCert.base LibAOmega6Q5R00C00.c519
theorem hok519 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨876, (some 876), 1, none⟩, ⟨74, none, 1, none⟩] hc519 = true := base_okH LibAOmega6Q5R00C00.ok519

def hc521 : HCert := HCert.base LibAOmega6Q5R00C00.c521
theorem hok521 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨877, (some 879), 1, none⟩, ⟨74, none, 1, none⟩] hc521 = true := base_okH LibAOmega6Q5R00C00.ok521

def hc523 : HCert := HCert.base LibAOmega6Q5R00C00.c523
theorem hok523 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨880, (some 880), 1, none⟩, ⟨74, none, 1, none⟩] hc523 = true := base_okH LibAOmega6Q5R00C00.ok523

def hc525 : HCert := HCert.base LibAOmega6Q5R00C00.c525
theorem hok525 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨881, (some 881), 1, none⟩, ⟨74, none, 1, none⟩] hc525 = true := base_okH LibAOmega6Q5R00C00.ok525

def hc527 : HCert := HCert.base LibAOmega6Q5R00C00.c527
theorem hok527 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨882, (some 882), 1, none⟩, ⟨74, none, 1, none⟩] hc527 = true := base_okH LibAOmega6Q5R00C00.ok527

def hc529 : HCert := HCert.base LibAOmega6Q5R00C00.c529
theorem hok529 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨883, (some 885), 1, none⟩, ⟨74, none, 1, none⟩] hc529 = true := base_okH LibAOmega6Q5R00C00.ok529

def hc531 : HCert := HCert.base LibAOmega6Q5R00C00.c531
theorem hok531 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨886, (some 886), 1, none⟩, ⟨74, none, 1, none⟩] hc531 = true := base_okH LibAOmega6Q5R00C00.ok531

def hc533 : HCert := HCert.base LibAOmega6Q5R00C00.c533
theorem hok533 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨887, (some 905), 1, none⟩, ⟨74, none, 1, none⟩] hc533 = true := base_okH LibAOmega6Q5R00C00.ok533

def hc535 : HCert := HCert.base LibAOmega6Q5R00C00.c535
theorem hok535 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨906, (some 906), 1, none⟩, ⟨74, none, 1, none⟩] hc535 = true := base_okH LibAOmega6Q5R00C00.ok535

def hc537 : HCert := HCert.base LibAOmega6Q5R00C00.c537
theorem hok537 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨907, (some 909), 1, none⟩, ⟨74, none, 1, none⟩] hc537 = true := base_okH LibAOmega6Q5R00C00.ok537

def hc539 : HCert := HCert.base LibAOmega6Q5R00C00.c539
theorem hok539 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨910, (some 910), 1, none⟩, ⟨74, none, 1, none⟩] hc539 = true := base_okH LibAOmega6Q5R00C00.ok539

def hc541 : HCert := HCert.base LibAOmega6Q5R00C00.c541
theorem hok541 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨911, (some 917), 1, none⟩, ⟨74, none, 1, none⟩] hc541 = true := base_okH LibAOmega6Q5R00C00.ok541

def hc543 : HCert := HCert.base LibAOmega6Q5R00C00.c543
theorem hok543 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨918, (some 918), 1, none⟩, ⟨74, none, 1, none⟩] hc543 = true := base_okH LibAOmega6Q5R00C00.ok543

def hc545 : HCert := HCert.base LibAOmega6Q5R00C00.c545
theorem hok545 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨919, (some 927), 1, none⟩, ⟨74, none, 1, none⟩] hc545 = true := base_okH LibAOmega6Q5R00C00.ok545

def hc547 : HCert := HCert.base LibAOmega6Q5R00C00.c547
theorem hok547 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨928, (some 928), 1, none⟩, ⟨74, none, 1, none⟩] hc547 = true := base_okH LibAOmega6Q5R00C00.ok547

def hc549 : HCert := HCert.base LibAOmega6Q5R00C00.c549
theorem hok549 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨929, (some 935), 1, none⟩, ⟨74, none, 1, none⟩] hc549 = true := base_okH LibAOmega6Q5R00C00.ok549

def hc551 : HCert := HCert.base LibAOmega6Q5R00C00.c551
theorem hok551 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨936, (some 936), 1, none⟩, ⟨74, none, 1, none⟩] hc551 = true := base_okH LibAOmega6Q5R00C00.ok551

def hc553 : HCert := HCert.base LibAOmega6Q5R00C00.c553
theorem hok553 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨937, (some 939), 1, none⟩, ⟨74, none, 1, none⟩] hc553 = true := base_okH LibAOmega6Q5R00C00.ok553

def hc555 : HCert := HCert.base LibAOmega6Q5R00C00.c555
theorem hok555 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨940, (some 940), 1, none⟩, ⟨74, none, 1, none⟩] hc555 = true := base_okH LibAOmega6Q5R00C00.ok555

def hc557 : HCert := HCert.base LibAOmega6Q5R00C00.c557
theorem hok557 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨941, (some 945), 1, none⟩, ⟨74, none, 1, none⟩] hc557 = true := base_okH LibAOmega6Q5R00C00.ok557

def hc559 : HCert := HCert.base LibAOmega6Q5R00C00.c559
theorem hok559 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨946, (some 946), 1, none⟩, ⟨74, none, 1, none⟩] hc559 = true := base_okH LibAOmega6Q5R00C00.ok559

def hc561 : HCert := HCert.base LibAOmega6Q5R00C00.c561
theorem hok561 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨947, (some 951), 1, none⟩, ⟨74, none, 1, none⟩] hc561 = true := base_okH LibAOmega6Q5R00C00.ok561

def hc563 : HCert := HCert.base LibAOmega6Q5R00C00.c563
theorem hok563 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨952, (some 952), 1, none⟩, ⟨74, none, 1, none⟩] hc563 = true := base_okH LibAOmega6Q5R00C00.ok563

def hc565 : HCert := HCert.base LibAOmega6Q5R00C00.c565
theorem hok565 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨953, (some 965), 1, none⟩, ⟨74, none, 1, none⟩] hc565 = true := base_okH LibAOmega6Q5R00C00.ok565

def hc567 : HCert := HCert.base LibAOmega6Q5R00C00.c567
theorem hok567 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨966, (some 966), 1, none⟩, ⟨74, none, 1, none⟩] hc567 = true := base_okH LibAOmega6Q5R00C00.ok567

def hc569 : HCert := HCert.base LibAOmega6Q5R00C00.c569
theorem hok569 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨967, (some 969), 1, none⟩, ⟨74, none, 1, none⟩] hc569 = true := base_okH LibAOmega6Q5R00C00.ok569

def hc571 : HCert := HCert.base LibAOmega6Q5R00C00.c571
theorem hok571 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨970, (some 970), 1, none⟩, ⟨74, none, 1, none⟩] hc571 = true := base_okH LibAOmega6Q5R00C00.ok571

def hc573 : HCert := HCert.base LibAOmega6Q5R00C00.c573
theorem hok573 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨971, (some 975), 1, none⟩, ⟨74, none, 1, none⟩] hc573 = true := base_okH LibAOmega6Q5R00C00.ok573

def hc575 : HCert := HCert.base LibAOmega6Q5R00C00.c575
theorem hok575 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨976, (some 976), 1, none⟩, ⟨74, none, 1, none⟩] hc575 = true := base_okH LibAOmega6Q5R00C00.ok575

def hc577 : HCert := HCert.base LibAOmega6Q5R00C00.c577
theorem hok577 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨977, (some 981), 1, none⟩, ⟨74, none, 1, none⟩] hc577 = true := base_okH LibAOmega6Q5R00C00.ok577

def hc579 : HCert := HCert.base LibAOmega6Q5R00C00.c579
theorem hok579 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨982, (some 982), 1, none⟩, ⟨74, none, 1, none⟩] hc579 = true := base_okH LibAOmega6Q5R00C00.ok579

def hc581 : HCert := HCert.base LibAOmega6Q5R00C00.c581
theorem hok581 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨983, (some 989), 1, none⟩, ⟨74, none, 1, none⟩] hc581 = true := base_okH LibAOmega6Q5R00C00.ok581

def hc583 : HCert := HCert.base LibAOmega6Q5R00C00.c583
theorem hok583 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨990, (some 990), 1, none⟩, ⟨74, none, 1, none⟩] hc583 = true := base_okH LibAOmega6Q5R00C00.ok583

def hc585 : HCert := HCert.base LibAOmega6Q5R00C00.c585
theorem hok585 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨991, (some 995), 1, none⟩, ⟨74, none, 1, none⟩] hc585 = true := base_okH LibAOmega6Q5R00C00.ok585

def hc587 : HCert := HCert.base LibAOmega6Q5R00C00.c587
theorem hok587 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨996, (some 996), 1, none⟩, ⟨74, none, 1, none⟩] hc587 = true := base_okH LibAOmega6Q5R00C00.ok587

def hc589 : HCert := HCert.base LibAOmega6Q5R00C00.c589
theorem hok589 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨997, (some 999), 1, none⟩, ⟨74, none, 1, none⟩] hc589 = true := base_okH LibAOmega6Q5R00C00.ok589

def hc592 : HCert := HCert.base LibAOmega6Q5R00C00.c592
theorem hok592 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨1000, (some 1007), 1, none⟩, ⟨1001, none, 1, none⟩] hc592 = true := base_okH LibAOmega6Q5R00C00.ok592

def hc595 : HCert := HCert.base LibAOmega6Q5R00C00.c595
theorem hok595 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨1008, none, 1, none⟩, ⟨1009, (some 1011), 1, none⟩] hc595 = true := base_okH LibAOmega6Q5R00C00.ok595

def hc597 : HCert := HCert.base LibAOmega6Q5R00C00.c597
theorem hok597 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc597 = true := base_okH LibAOmega6Q5R00C00.ok597

def hc599 : HCert := HCert.base LibAOmega6Q5R00C00.c599
theorem hok599 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, (some 1)⟩, ⟨72, (some 72), 1, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc599 = true := base_okH LibAOmega6Q5R00C00.ok599

def hc602 : HCert := HCert.base LibAOmega6Q5R00C00.c602
theorem hok602 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨72, (some 72), 1, (some 1)⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc602 = true := base_okH LibAOmega6Q5R00C00.ok602

def hc604 : HCert := HCert.base LibAOmega6Q5R00C00.c604
theorem hok604 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc604 = true := base_okH LibAOmega6Q5R00C00.ok604

def hc606 : HCert := HCert.base LibAOmega6Q5R00C00.c606
theorem hok606 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc606 = true := base_okH LibAOmega6Q5R00C00.ok606

def hc608 : HCert := HCert.base LibAOmega6Q5R00C00.c608
theorem hok608 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, (some 2)⟩, ⟨72, (some 72), 2, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc608 = true := base_okH LibAOmega6Q5R00C00.ok608

def hc610 : HCert := HCert.base LibAOmega6Q5R00C00.c610
theorem hok610 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, (some 3)⟩, ⟨72, (some 72), 2, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc610 = true := base_okH LibAOmega6Q5R00C00.ok610

def hc612 : HCert := HCert.base LibAOmega6Q5R00C00.c612
theorem hok612 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨72, (some 72), 2, (some 2)⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc612 = true := base_okH LibAOmega6Q5R00C00.ok612

def hc614 : HCert := HCert.base LibAOmega6Q5R00C00.c614
theorem hok614 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨72, (some 72), 3, (some 3)⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc614 = true := base_okH LibAOmega6Q5R00C00.ok614

def hc617 : HCert := HCert.base LibAOmega6Q5R00C00.c617
theorem hok617 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, (some 4)⟩, ⟨72, (some 72), 4, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc617 = true := base_okH LibAOmega6Q5R00C00.ok617

def hc619 : HCert := HCert.base LibAOmega6Q5R00C00.c619
theorem hok619 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, (some 5)⟩, ⟨72, (some 72), 4, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc619 = true := base_okH LibAOmega6Q5R00C00.ok619

def hc622 : HCert := HCert.base LibAOmega6Q5R00C00.c622
theorem hok622 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, (some 6)⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc622 = true := base_okH LibAOmega6Q5R00C00.ok622

def hc624 : HCert := HCert.base LibAOmega6Q5R00C00.c624
theorem hok624 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, (some 7)⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc624 = true := base_okH LibAOmega6Q5R00C00.ok624

def hc626 : HCert := HCert.base LibAOmega6Q5R00C00.c626
theorem hok626 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨1008, (some 2017), 1, none⟩, ⟨1012, none, 1, none⟩] hc626 = true := base_okH LibAOmega6Q5R00C00.ok626

def hc629 : HCert := HCert.base LibAOmega6Q5R00C00.c629
theorem hok629 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨2018, (some 2025), 1, none⟩, ⟨2019, none, 1, none⟩] hc629 = true := base_okH LibAOmega6Q5R00C00.ok629

def hc632 : HCert := HCert.base LibAOmega6Q5R00C00.c632
theorem hok632 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨2026, none, 1, none⟩, ⟨2027, (some 2027), 1, none⟩] hc632 = true := base_okH LibAOmega6Q5R00C00.ok632

def hc636 : HCert := HCert.base LibAOmega6Q5R00C00.c636
theorem hok636 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨2026, (some 3038), 1, none⟩, ⟨2028, none, 1, none⟩] hc636 = true := base_okH LibAOmega6Q5R00C00.ok636

def hc637 : HCert := HCert.base LibAOmega6Q5R00C01.c637
theorem hok637 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨3039, (some 4050), 1, none⟩, ⟨2028, none, 1, none⟩] hc637 = true := base_okH LibAOmega6Q5R00C01.ok637

def hc638 : HCert := HCert.base LibAOmega6Q5R00C01.c638
theorem hok638 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨4051, (some 4053), 1, none⟩, ⟨2028, none, 1, none⟩] hc638 = true := base_okH LibAOmega6Q5R00C01.ok638

def hc639 : HCert := HCert.base LibAOmega6Q5R00C02.c639
theorem hok639 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨4054, none, 1, none⟩, ⟨2028, none, 1, none⟩] hc639 = true := base_okH LibAOmega6Q5R00C02.ok639

def hc641 : HCert := HCert.base LibAOmega6Q5R00C02.c641
theorem hok641 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨72, (some 72), 5, (some 5)⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc641 = true := base_okH LibAOmega6Q5R00C02.ok641

def hc643 : HCert := HCert.base LibAOmega6Q5R00C02.c643
theorem hok643 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, (some 6)⟩, ⟨72, (some 72), 6, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc643 = true := base_okH LibAOmega6Q5R00C02.ok643

def hc645 : HCert := HCert.base LibAOmega6Q5R00C02.c645
theorem hok645 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, (some 7)⟩, ⟨72, (some 72), 6, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc645 = true := base_okH LibAOmega6Q5R00C02.ok645

def hc648 : HCert := HCert.base LibAOmega6Q5R00C02.c648
theorem hok648 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨1008, (some 2017), 1, none⟩, ⟨1012, none, 1, none⟩] hc648 = true := base_okH LibAOmega6Q5R00C02.ok648

def hc651 : HCert := HCert.base LibAOmega6Q5R00C02.c651
theorem hok651 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨2018, (some 2025), 1, none⟩, ⟨2019, none, 1, none⟩] hc651 = true := base_okH LibAOmega6Q5R00C02.ok651

def hc654 : HCert := HCert.base LibAOmega6Q5R00C02.c654
theorem hok654 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨2026, none, 1, none⟩, ⟨2027, (some 2027), 1, none⟩] hc654 = true := base_okH LibAOmega6Q5R00C02.ok654

def hc658 : HCert := HCert.base LibAOmega6Q5R00C03.c658
theorem hok658 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨2026, (some 3038), 1, none⟩, ⟨2028, none, 1, none⟩] hc658 = true := base_okH LibAOmega6Q5R00C03.ok658

def hc659 : HCert := HCert.base LibAOmega6Q5R00C04.c659
theorem hok659 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨3039, (some 4050), 1, none⟩, ⟨2028, none, 1, none⟩] hc659 = true := base_okH LibAOmega6Q5R00C04.ok659

def hc660 : HCert := HCert.base LibAOmega6Q5R00C04.c660
theorem hok660 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨4051, (some 4053), 1, none⟩, ⟨2028, none, 1, none⟩] hc660 = true := base_okH LibAOmega6Q5R00C04.ok660

def hc661 : HCert := HCert.base LibAOmega6Q5R00C05.c661
theorem hok661 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨4054, none, 1, none⟩, ⟨2028, none, 1, none⟩] hc661 = true := base_okH LibAOmega6Q5R00C05.ok661

def hc663 : HCert := HCert.base LibAOmega6Q5R00C05.c663
theorem hok663 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 7, (some 7)⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc663 = true := base_okH LibAOmega6Q5R00C05.ok663

def hc665 : HCert := HCert.base LibAOmega6Q5R00C05.c665
theorem hok665 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨1008, (some 2017), 1, none⟩, ⟨1012, none, 1, none⟩] hc665 = true := base_okH LibAOmega6Q5R00C05.ok665

def hc668 : HCert := HCert.base LibAOmega6Q5R00C05.c668
theorem hok668 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨2018, (some 2025), 1, none⟩, ⟨2019, none, 1, none⟩] hc668 = true := base_okH LibAOmega6Q5R00C05.ok668

def hc671 : HCert := HCert.base LibAOmega6Q5R00C05.c671
theorem hok671 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨2026, none, 1, none⟩, ⟨2027, (some 2027), 1, none⟩] hc671 = true := base_okH LibAOmega6Q5R00C05.ok671

def hc675 : HCert := HCert.base LibAOmega6Q5R00C06.c675
theorem hok675 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨2026, (some 3038), 1, none⟩, ⟨2028, none, 1, none⟩] hc675 = true := base_okH LibAOmega6Q5R00C06.ok675

def hc676 : HCert := HCert.base LibAOmega6Q5R00C07.c676
theorem hok676 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨3039, (some 4050), 1, none⟩, ⟨2028, none, 1, none⟩] hc676 = true := base_okH LibAOmega6Q5R00C07.ok676

def hc677 : HCert := HCert.base LibAOmega6Q5R00C07.c677
theorem hok677 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨4051, (some 4053), 1, none⟩, ⟨2028, none, 1, none⟩] hc677 = true := base_okH LibAOmega6Q5R00C07.ok677

def hc678 : HCert := HCert.base LibAOmega6Q5R00C08.c678
theorem hok678 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨4054, none, 1, none⟩, ⟨2028, none, 1, none⟩] hc678 = true := base_okH LibAOmega6Q5R00C08.ok678

def hc679 : HCert := HCert.base LibAOmega6Q5R00C08.c679
theorem hok679 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc679 = true := base_okH LibAOmega6Q5R00C08.ok679

def hc680 : HCert := HCert.base LibAOmega6Q5R00C08.c680
theorem hok680 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨72, (some 72), 1, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc680 = true := base_okH LibAOmega6Q5R00C08.ok680

def hc635 : HCert := HCert.splitP 4 3038 hc636 hc637
theorem hok635 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨2026, (some 4050), 1, none⟩, ⟨2028, none, 1, none⟩] hc635 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨2026, (some 4050), 1, none⟩, ⟨2028, none, 1, none⟩] 4 3038 hc636 hc637 (by decide) hok636 hok637

def hc634 : HCert := HCert.splitP 4 4050 hc635 hc638
theorem hok634 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨2026, (some 4053), 1, none⟩, ⟨2028, none, 1, none⟩] hc634 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨2026, (some 4053), 1, none⟩, ⟨2028, none, 1, none⟩] 4 4050 hc635 hc638 (by decide) hok635 hok638

def hc633 : HCert := HCert.splitP 4 4053 hc634 hc639
theorem hok633 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨2026, none, 1, none⟩, ⟨2028, none, 1, none⟩] hc633 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨2026, none, 1, none⟩, ⟨2028, none, 1, none⟩] 4 4053 hc634 hc639 (by decide) hok634 hok639

def hc631 : HCert := HCert.splitP 5 2027 hc632 hc633
theorem hok631 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨2026, none, 1, none⟩, ⟨2027, none, 1, none⟩] hc631 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨2026, none, 1, none⟩, ⟨2027, none, 1, none⟩] 5 2027 hc632 hc633 (by decide) hok632 hok633

def hc630 : HCert := HCert.tight 4 hc631
theorem hok630 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨2026, none, 1, none⟩, ⟨2019, none, 1, none⟩] hc630 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨2026, none, 1, none⟩, ⟨2019, none, 1, none⟩] 4 hc631 (by decide) hok631

def hc628 : HCert := HCert.splitP 4 2025 hc629 hc630
theorem hok628 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨2018, none, 1, none⟩, ⟨2019, none, 1, none⟩] hc628 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨2018, none, 1, none⟩, ⟨2019, none, 1, none⟩] 4 2025 hc629 hc630 (by decide) hok629 hok630

def hc627 : HCert := HCert.tight 4 hc628
theorem hok627 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨2018, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc627 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨2018, none, 1, none⟩, ⟨1012, none, 1, none⟩] 4 hc628 (by decide) hok628

def hc625 : HCert := HCert.splitP 4 2017 hc626 hc627
theorem hok625 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc625 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 4 2017 hc626 hc627 (by decide) hok626 hok627

def hc623 : HCert := HCert.splitE 2 7 hc624 hc625
theorem hok623 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc623 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 2 7 hc624 hc625 (by decide) hok624 hok625

def hc621 : HCert := HCert.splitE 2 6 hc622 hc623
theorem hok621 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc621 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨72, (some 72), 4, (some 4)⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 2 6 hc622 hc623 (by decide) hok622 hok623

def hc657 : HCert := HCert.splitP 4 3038 hc658 hc659
theorem hok657 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨2026, (some 4050), 1, none⟩, ⟨2028, none, 1, none⟩] hc657 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨2026, (some 4050), 1, none⟩, ⟨2028, none, 1, none⟩] 4 3038 hc658 hc659 (by decide) hok658 hok659

def hc656 : HCert := HCert.splitP 4 4050 hc657 hc660
theorem hok656 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨2026, (some 4053), 1, none⟩, ⟨2028, none, 1, none⟩] hc656 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨2026, (some 4053), 1, none⟩, ⟨2028, none, 1, none⟩] 4 4050 hc657 hc660 (by decide) hok657 hok660

def hc655 : HCert := HCert.splitP 4 4053 hc656 hc661
theorem hok655 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨2026, none, 1, none⟩, ⟨2028, none, 1, none⟩] hc655 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨2026, none, 1, none⟩, ⟨2028, none, 1, none⟩] 4 4053 hc656 hc661 (by decide) hok656 hok661

def hc653 : HCert := HCert.splitP 5 2027 hc654 hc655
theorem hok653 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨2026, none, 1, none⟩, ⟨2027, none, 1, none⟩] hc653 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨2026, none, 1, none⟩, ⟨2027, none, 1, none⟩] 5 2027 hc654 hc655 (by decide) hok654 hok655

def hc652 : HCert := HCert.tight 4 hc653
theorem hok652 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨2026, none, 1, none⟩, ⟨2019, none, 1, none⟩] hc652 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨2026, none, 1, none⟩, ⟨2019, none, 1, none⟩] 4 hc653 (by decide) hok653

def hc650 : HCert := HCert.splitP 4 2025 hc651 hc652
theorem hok650 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨2018, none, 1, none⟩, ⟨2019, none, 1, none⟩] hc650 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨2018, none, 1, none⟩, ⟨2019, none, 1, none⟩] 4 2025 hc651 hc652 (by decide) hok651 hok652

def hc649 : HCert := HCert.tight 4 hc650
theorem hok649 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨2018, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc649 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨2018, none, 1, none⟩, ⟨1012, none, 1, none⟩] 4 hc650 (by decide) hok650

def hc647 : HCert := HCert.splitP 4 2017 hc648 hc649
theorem hok647 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc647 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, (some 6)⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 4 2017 hc648 hc649 (by decide) hok648 hok649

def hc674 : HCert := HCert.splitP 4 3038 hc675 hc676
theorem hok674 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨2026, (some 4050), 1, none⟩, ⟨2028, none, 1, none⟩] hc674 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨2026, (some 4050), 1, none⟩, ⟨2028, none, 1, none⟩] 4 3038 hc675 hc676 (by decide) hok675 hok676

def hc673 : HCert := HCert.splitP 4 4050 hc674 hc677
theorem hok673 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨2026, (some 4053), 1, none⟩, ⟨2028, none, 1, none⟩] hc673 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨2026, (some 4053), 1, none⟩, ⟨2028, none, 1, none⟩] 4 4050 hc674 hc677 (by decide) hok674 hok677

def hc672 : HCert := HCert.splitP 4 4053 hc673 hc678
theorem hok672 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨2026, none, 1, none⟩, ⟨2028, none, 1, none⟩] hc672 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨2026, none, 1, none⟩, ⟨2028, none, 1, none⟩] 4 4053 hc673 hc678 (by decide) hok673 hok678

def hc670 : HCert := HCert.splitP 5 2027 hc671 hc672
theorem hok670 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨2026, none, 1, none⟩, ⟨2027, none, 1, none⟩] hc670 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨2026, none, 1, none⟩, ⟨2027, none, 1, none⟩] 5 2027 hc671 hc672 (by decide) hok671 hok672

def hc669 : HCert := HCert.tight 4 hc670
theorem hok669 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨2026, none, 1, none⟩, ⟨2019, none, 1, none⟩] hc669 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨2026, none, 1, none⟩, ⟨2019, none, 1, none⟩] 4 hc670 (by decide) hok670

def hc667 : HCert := HCert.splitP 4 2025 hc668 hc669
theorem hok667 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨2018, none, 1, none⟩, ⟨2019, none, 1, none⟩] hc667 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨2018, none, 1, none⟩, ⟨2019, none, 1, none⟩] 4 2025 hc668 hc669 (by decide) hok668 hok669

def hc666 : HCert := HCert.tight 4 hc667
theorem hok666 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨2018, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc666 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨2018, none, 1, none⟩, ⟨1012, none, 1, none⟩] 4 hc667 (by decide) hok667

def hc664 : HCert := HCert.splitP 4 2017 hc665 hc666
theorem hok664 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc664 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 8, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 4 2017 hc665 hc666 (by decide) hok665 hok666

def hc662 : HCert := HCert.splitE 3 7 hc663 hc664
theorem hok662 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 7, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc662 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 7, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 3 7 hc663 hc664 (by decide) hok663 hok664

def hc646 : HCert := HCert.splitE 3 6 hc647 hc662
theorem hok646 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc646 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨72, (some 72), 6, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 3 6 hc647 hc662 (by decide) hok647 hok662

def hc644 : HCert := HCert.splitE 2 7 hc645 hc646
theorem hok644 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨72, (some 72), 6, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc644 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨72, (some 72), 6, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 2 7 hc645 hc646 (by decide) hok645 hok646

def hc642 : HCert := HCert.splitE 2 6 hc643 hc644
theorem hok642 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨72, (some 72), 6, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc642 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨72, (some 72), 6, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 2 6 hc643 hc644 (by decide) hok643 hok644

def hc640 : HCert := HCert.splitE 3 5 hc641 hc642
theorem hok640 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨72, (some 72), 5, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc640 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨72, (some 72), 5, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 3 5 hc641 hc642 (by decide) hok641 hok642

def hc620 : HCert := HCert.splitE 3 4 hc621 hc640
theorem hok620 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨72, (some 72), 4, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc620 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨72, (some 72), 4, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 3 4 hc621 hc640 (by decide) hok621 hok640

def hc618 : HCert := HCert.splitE 2 5 hc619 hc620
theorem hok618 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨72, (some 72), 4, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc618 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨72, (some 72), 4, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 2 5 hc619 hc620 (by decide) hok619 hok620

def hc616 : HCert := HCert.splitE 2 4 hc617 hc618
theorem hok616 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc616 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 2 4 hc617 hc618 (by decide) hok617 hok618

def hc615 : HCert := HCert.splitE 0 4 hc616 hc679
theorem hok615 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc615 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨72, (some 72), 4, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 0 4 hc616 hc679 (by decide) hok616 hok679

def hc613 : HCert := HCert.splitE 3 3 hc614 hc615
theorem hok613 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨72, (some 72), 3, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc613 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨72, (some 72), 3, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 3 3 hc614 hc615 (by decide) hok614 hok615

def hc611 : HCert := HCert.splitE 3 2 hc612 hc613
theorem hok611 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨72, (some 72), 2, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc611 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨72, (some 72), 2, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 3 2 hc612 hc613 (by decide) hok612 hok613

def hc609 : HCert := HCert.splitE 2 3 hc610 hc611
theorem hok609 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨72, (some 72), 2, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc609 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨72, (some 72), 2, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 2 3 hc610 hc611 (by decide) hok610 hok611

def hc607 : HCert := HCert.splitE 2 2 hc608 hc609
theorem hok607 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc607 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 2 2 hc608 hc609 (by decide) hok608 hok609

def hc605 : HCert := HCert.splitE 0 3 hc606 hc607
theorem hok605 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc605 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 0 3 hc606 hc607 (by decide) hok606 hok607

def hc603 : HCert := HCert.splitE 0 2 hc604 hc605
theorem hok603 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc603 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨72, (some 72), 2, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 0 2 hc604 hc605 (by decide) hok604 hok605

def hc601 : HCert := HCert.splitE 3 1 hc602 hc603
theorem hok601 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨72, (some 72), 1, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc601 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨72, (some 72), 1, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 3 1 hc602 hc603 (by decide) hok602 hok603

def hc600 : HCert := HCert.splitE 1 1 hc601 hc680
theorem hok600 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨72, (some 72), 1, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc600 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 2, none⟩, ⟨72, (some 72), 1, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 1 1 hc601 hc680 (by decide) hok601 hok680

def hc598 : HCert := HCert.splitE 2 1 hc599 hc600
theorem hok598 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc598 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 2 1 hc599 hc600 (by decide) hok599 hok600

def hc596 : HCert := HCert.splitE 0 1 hc597 hc598
theorem hok596 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] hc596 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨1008, none, 1, none⟩, ⟨1012, none, 1, none⟩] 0 1 hc597 hc598 (by decide) hok597 hok598

def hc594 : HCert := HCert.splitP 5 1011 hc595 hc596
theorem hok594 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨1008, none, 1, none⟩, ⟨1009, none, 1, none⟩] hc594 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨1008, none, 1, none⟩, ⟨1009, none, 1, none⟩] 5 1011 hc595 hc596 (by decide) hok595 hok596

def hc593 : HCert := HCert.tight 4 hc594
theorem hok593 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨1008, none, 1, none⟩, ⟨1001, none, 1, none⟩] hc593 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨1008, none, 1, none⟩, ⟨1001, none, 1, none⟩] 4 hc594 (by decide) hok594

def hc591 : HCert := HCert.splitP 4 1007 hc592 hc593
theorem hok591 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨1000, none, 1, none⟩, ⟨1001, none, 1, none⟩] hc591 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨1000, none, 1, none⟩, ⟨1001, none, 1, none⟩] 4 1007 hc592 hc593 (by decide) hok592 hok593

def hc590 : HCert := HCert.tight 4 hc591
theorem hok590 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨1000, none, 1, none⟩, ⟨74, none, 1, none⟩] hc590 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨1000, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 hc591 (by decide) hok591

def hc588 : HCert := HCert.splitP 4 999 hc589 hc590
theorem hok588 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨997, none, 1, none⟩, ⟨74, none, 1, none⟩] hc588 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨997, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 999 hc589 hc590 (by decide) hok589 hok590

def hc586 : HCert := HCert.splitP 4 996 hc587 hc588
theorem hok586 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨996, none, 1, none⟩, ⟨74, none, 1, none⟩] hc586 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨996, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 996 hc587 hc588 (by decide) hok587 hok588

def hc584 : HCert := HCert.splitP 4 995 hc585 hc586
theorem hok584 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨991, none, 1, none⟩, ⟨74, none, 1, none⟩] hc584 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨991, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 995 hc585 hc586 (by decide) hok585 hok586

def hc582 : HCert := HCert.splitP 4 990 hc583 hc584
theorem hok582 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨990, none, 1, none⟩, ⟨74, none, 1, none⟩] hc582 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨990, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 990 hc583 hc584 (by decide) hok583 hok584

def hc580 : HCert := HCert.splitP 4 989 hc581 hc582
theorem hok580 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨983, none, 1, none⟩, ⟨74, none, 1, none⟩] hc580 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨983, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 989 hc581 hc582 (by decide) hok581 hok582

def hc578 : HCert := HCert.splitP 4 982 hc579 hc580
theorem hok578 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨982, none, 1, none⟩, ⟨74, none, 1, none⟩] hc578 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨982, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 982 hc579 hc580 (by decide) hok579 hok580

def hc576 : HCert := HCert.splitP 4 981 hc577 hc578
theorem hok576 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨977, none, 1, none⟩, ⟨74, none, 1, none⟩] hc576 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨977, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 981 hc577 hc578 (by decide) hok577 hok578

def hc574 : HCert := HCert.splitP 4 976 hc575 hc576
theorem hok574 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨976, none, 1, none⟩, ⟨74, none, 1, none⟩] hc574 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨976, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 976 hc575 hc576 (by decide) hok575 hok576

def hc572 : HCert := HCert.splitP 4 975 hc573 hc574
theorem hok572 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨971, none, 1, none⟩, ⟨74, none, 1, none⟩] hc572 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨971, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 975 hc573 hc574 (by decide) hok573 hok574

def hc570 : HCert := HCert.splitP 4 970 hc571 hc572
theorem hok570 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨970, none, 1, none⟩, ⟨74, none, 1, none⟩] hc570 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨970, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 970 hc571 hc572 (by decide) hok571 hok572

def hc568 : HCert := HCert.splitP 4 969 hc569 hc570
theorem hok568 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨967, none, 1, none⟩, ⟨74, none, 1, none⟩] hc568 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨967, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 969 hc569 hc570 (by decide) hok569 hok570

def hc566 : HCert := HCert.splitP 4 966 hc567 hc568
theorem hok566 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨966, none, 1, none⟩, ⟨74, none, 1, none⟩] hc566 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨966, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 966 hc567 hc568 (by decide) hok567 hok568

def hc564 : HCert := HCert.splitP 4 965 hc565 hc566
theorem hok564 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨953, none, 1, none⟩, ⟨74, none, 1, none⟩] hc564 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨953, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 965 hc565 hc566 (by decide) hok565 hok566

def hc562 : HCert := HCert.splitP 4 952 hc563 hc564
theorem hok562 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨952, none, 1, none⟩, ⟨74, none, 1, none⟩] hc562 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨952, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 952 hc563 hc564 (by decide) hok563 hok564

def hc560 : HCert := HCert.splitP 4 951 hc561 hc562
theorem hok560 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨947, none, 1, none⟩, ⟨74, none, 1, none⟩] hc560 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨947, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 951 hc561 hc562 (by decide) hok561 hok562

def hc558 : HCert := HCert.splitP 4 946 hc559 hc560
theorem hok558 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨946, none, 1, none⟩, ⟨74, none, 1, none⟩] hc558 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨946, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 946 hc559 hc560 (by decide) hok559 hok560

def hc556 : HCert := HCert.splitP 4 945 hc557 hc558
theorem hok556 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨941, none, 1, none⟩, ⟨74, none, 1, none⟩] hc556 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨941, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 945 hc557 hc558 (by decide) hok557 hok558

def hc554 : HCert := HCert.splitP 4 940 hc555 hc556
theorem hok554 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨940, none, 1, none⟩, ⟨74, none, 1, none⟩] hc554 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨940, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 940 hc555 hc556 (by decide) hok555 hok556

def hc552 : HCert := HCert.splitP 4 939 hc553 hc554
theorem hok552 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨937, none, 1, none⟩, ⟨74, none, 1, none⟩] hc552 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨937, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 939 hc553 hc554 (by decide) hok553 hok554

def hc550 : HCert := HCert.splitP 4 936 hc551 hc552
theorem hok550 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨936, none, 1, none⟩, ⟨74, none, 1, none⟩] hc550 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨936, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 936 hc551 hc552 (by decide) hok551 hok552

def hc548 : HCert := HCert.splitP 4 935 hc549 hc550
theorem hok548 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨929, none, 1, none⟩, ⟨74, none, 1, none⟩] hc548 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨929, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 935 hc549 hc550 (by decide) hok549 hok550

def hc546 : HCert := HCert.splitP 4 928 hc547 hc548
theorem hok546 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨928, none, 1, none⟩, ⟨74, none, 1, none⟩] hc546 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨928, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 928 hc547 hc548 (by decide) hok547 hok548

def hc544 : HCert := HCert.splitP 4 927 hc545 hc546
theorem hok544 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨919, none, 1, none⟩, ⟨74, none, 1, none⟩] hc544 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨919, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 927 hc545 hc546 (by decide) hok545 hok546

def hc542 : HCert := HCert.splitP 4 918 hc543 hc544
theorem hok542 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨918, none, 1, none⟩, ⟨74, none, 1, none⟩] hc542 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨918, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 918 hc543 hc544 (by decide) hok543 hok544

def hc540 : HCert := HCert.splitP 4 917 hc541 hc542
theorem hok540 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨911, none, 1, none⟩, ⟨74, none, 1, none⟩] hc540 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨911, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 917 hc541 hc542 (by decide) hok541 hok542

def hc538 : HCert := HCert.splitP 4 910 hc539 hc540
theorem hok538 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨910, none, 1, none⟩, ⟨74, none, 1, none⟩] hc538 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨910, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 910 hc539 hc540 (by decide) hok539 hok540

def hc536 : HCert := HCert.splitP 4 909 hc537 hc538
theorem hok536 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨907, none, 1, none⟩, ⟨74, none, 1, none⟩] hc536 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨907, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 909 hc537 hc538 (by decide) hok537 hok538

def hc534 : HCert := HCert.splitP 4 906 hc535 hc536
theorem hok534 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨906, none, 1, none⟩, ⟨74, none, 1, none⟩] hc534 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨906, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 906 hc535 hc536 (by decide) hok535 hok536

def hc532 : HCert := HCert.splitP 4 905 hc533 hc534
theorem hok532 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨887, none, 1, none⟩, ⟨74, none, 1, none⟩] hc532 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨887, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 905 hc533 hc534 (by decide) hok533 hok534

def hc530 : HCert := HCert.splitP 4 886 hc531 hc532
theorem hok530 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨886, none, 1, none⟩, ⟨74, none, 1, none⟩] hc530 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨886, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 886 hc531 hc532 (by decide) hok531 hok532

def hc528 : HCert := HCert.splitP 4 885 hc529 hc530
theorem hok528 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨883, none, 1, none⟩, ⟨74, none, 1, none⟩] hc528 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨883, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 885 hc529 hc530 (by decide) hok529 hok530

def hc526 : HCert := HCert.splitP 4 882 hc527 hc528
theorem hok526 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨882, none, 1, none⟩, ⟨74, none, 1, none⟩] hc526 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨882, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 882 hc527 hc528 (by decide) hok527 hok528

def hc524 : HCert := HCert.splitP 4 881 hc525 hc526
theorem hok524 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨881, none, 1, none⟩, ⟨74, none, 1, none⟩] hc524 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨881, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 881 hc525 hc526 (by decide) hok525 hok526

def hc522 : HCert := HCert.splitP 4 880 hc523 hc524
theorem hok522 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨880, none, 1, none⟩, ⟨74, none, 1, none⟩] hc522 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨880, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 880 hc523 hc524 (by decide) hok523 hok524

def hc520 : HCert := HCert.splitP 4 879 hc521 hc522
theorem hok520 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨877, none, 1, none⟩, ⟨74, none, 1, none⟩] hc520 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨877, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 879 hc521 hc522 (by decide) hok521 hok522

def hc518 : HCert := HCert.splitP 4 876 hc519 hc520
theorem hok518 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨876, none, 1, none⟩, ⟨74, none, 1, none⟩] hc518 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨876, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 876 hc519 hc520 (by decide) hok519 hok520

def hc516 : HCert := HCert.splitP 4 875 hc517 hc518
theorem hok516 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨863, none, 1, none⟩, ⟨74, none, 1, none⟩] hc516 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨863, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 875 hc517 hc518 (by decide) hok517 hok518

def hc514 : HCert := HCert.splitP 4 862 hc515 hc516
theorem hok514 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨862, none, 1, none⟩, ⟨74, none, 1, none⟩] hc514 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨862, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 862 hc515 hc516 (by decide) hok515 hok516

def hc512 : HCert := HCert.splitP 4 861 hc513 hc514
theorem hok512 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨859, none, 1, none⟩, ⟨74, none, 1, none⟩] hc512 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨859, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 861 hc513 hc514 (by decide) hok513 hok514

def hc510 : HCert := HCert.splitP 4 858 hc511 hc512
theorem hok510 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨858, none, 1, none⟩, ⟨74, none, 1, none⟩] hc510 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨858, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 858 hc511 hc512 (by decide) hok511 hok512

def hc508 : HCert := HCert.splitP 4 857 hc509 hc510
theorem hok508 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨857, none, 1, none⟩, ⟨74, none, 1, none⟩] hc508 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨857, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 857 hc509 hc510 (by decide) hok509 hok510

def hc506 : HCert := HCert.splitP 4 856 hc507 hc508
theorem hok506 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨856, none, 1, none⟩, ⟨74, none, 1, none⟩] hc506 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨856, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 856 hc507 hc508 (by decide) hok507 hok508

def hc504 : HCert := HCert.splitP 4 855 hc505 hc506
theorem hok504 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨853, none, 1, none⟩, ⟨74, none, 1, none⟩] hc504 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨853, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 855 hc505 hc506 (by decide) hok505 hok506

def hc502 : HCert := HCert.splitP 4 852 hc503 hc504
theorem hok502 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨852, none, 1, none⟩, ⟨74, none, 1, none⟩] hc502 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨852, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 852 hc503 hc504 (by decide) hok503 hok504

def hc500 : HCert := HCert.splitP 4 851 hc501 hc502
theorem hok500 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨839, none, 1, none⟩, ⟨74, none, 1, none⟩] hc500 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨839, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 851 hc501 hc502 (by decide) hok501 hok502

def hc498 : HCert := HCert.splitP 4 838 hc499 hc500
theorem hok498 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨838, none, 1, none⟩, ⟨74, none, 1, none⟩] hc498 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨838, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 838 hc499 hc500 (by decide) hok499 hok500

def hc496 : HCert := HCert.splitP 4 837 hc497 hc498
theorem hok496 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨829, none, 1, none⟩, ⟨74, none, 1, none⟩] hc496 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨829, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 837 hc497 hc498 (by decide) hok497 hok498

def hc494 : HCert := HCert.splitP 4 828 hc495 hc496
theorem hok494 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨828, none, 1, none⟩, ⟨74, none, 1, none⟩] hc494 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨828, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 828 hc495 hc496 (by decide) hok495 hok496

def hc492 : HCert := HCert.splitP 4 827 hc493 hc494
theorem hok492 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨827, none, 1, none⟩, ⟨74, none, 1, none⟩] hc492 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨827, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 827 hc493 hc494 (by decide) hok493 hok494

def hc490 : HCert := HCert.splitP 4 826 hc491 hc492
theorem hok490 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨826, none, 1, none⟩, ⟨74, none, 1, none⟩] hc490 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨826, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 826 hc491 hc492 (by decide) hok491 hok492

def hc488 : HCert := HCert.splitP 4 825 hc489 hc490
theorem hok488 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨823, none, 1, none⟩, ⟨74, none, 1, none⟩] hc488 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨823, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 825 hc489 hc490 (by decide) hok489 hok490

def hc486 : HCert := HCert.splitP 4 822 hc487 hc488
theorem hok486 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨822, none, 1, none⟩, ⟨74, none, 1, none⟩] hc486 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨822, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 822 hc487 hc488 (by decide) hok487 hok488

def hc484 : HCert := HCert.splitP 4 821 hc485 hc486
theorem hok484 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨821, none, 1, none⟩, ⟨74, none, 1, none⟩] hc484 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨821, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 821 hc485 hc486 (by decide) hok485 hok486

def hc482 : HCert := HCert.splitP 4 820 hc483 hc484
theorem hok482 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨820, none, 1, none⟩, ⟨74, none, 1, none⟩] hc482 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨820, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 820 hc483 hc484 (by decide) hok483 hok484

def hc480 : HCert := HCert.splitP 4 819 hc481 hc482
theorem hok480 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨811, none, 1, none⟩, ⟨74, none, 1, none⟩] hc480 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨811, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 819 hc481 hc482 (by decide) hok481 hok482

def hc478 : HCert := HCert.splitP 4 810 hc479 hc480
theorem hok478 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨810, none, 1, none⟩, ⟨74, none, 1, none⟩] hc478 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨810, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 810 hc479 hc480 (by decide) hok479 hok480

def hc476 : HCert := HCert.splitP 4 809 hc477 hc478
theorem hok476 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨809, none, 1, none⟩, ⟨74, none, 1, none⟩] hc476 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨809, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 809 hc477 hc478 (by decide) hok477 hok478

def hc474 : HCert := HCert.splitP 4 808 hc475 hc476
theorem hok474 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨808, none, 1, none⟩, ⟨74, none, 1, none⟩] hc474 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨808, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 808 hc475 hc476 (by decide) hok475 hok476

def hc472 : HCert := HCert.splitP 4 807 hc473 hc474
theorem hok472 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨797, none, 1, none⟩, ⟨74, none, 1, none⟩] hc472 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨797, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 807 hc473 hc474 (by decide) hok473 hok474

def hc470 : HCert := HCert.splitP 4 796 hc471 hc472
theorem hok470 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨796, none, 1, none⟩, ⟨74, none, 1, none⟩] hc470 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨796, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 796 hc471 hc472 (by decide) hok471 hok472

def hc468 : HCert := HCert.splitP 4 795 hc469 hc470
theorem hok468 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨787, none, 1, none⟩, ⟨74, none, 1, none⟩] hc468 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨787, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 795 hc469 hc470 (by decide) hok469 hok470

def hc466 : HCert := HCert.splitP 4 786 hc467 hc468
theorem hok466 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨786, none, 1, none⟩, ⟨74, none, 1, none⟩] hc466 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨786, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 786 hc467 hc468 (by decide) hok467 hok468

def hc464 : HCert := HCert.splitP 4 785 hc465 hc466
theorem hok464 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨773, none, 1, none⟩, ⟨74, none, 1, none⟩] hc464 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨773, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 785 hc465 hc466 (by decide) hok465 hok466

def hc462 : HCert := HCert.splitP 4 772 hc463 hc464
theorem hok462 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨772, none, 1, none⟩, ⟨74, none, 1, none⟩] hc462 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨772, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 772 hc463 hc464 (by decide) hok463 hok464

def hc460 : HCert := HCert.splitP 4 771 hc461 hc462
theorem hok460 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨769, none, 1, none⟩, ⟨74, none, 1, none⟩] hc460 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨769, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 771 hc461 hc462 (by decide) hok461 hok462

def hc458 : HCert := HCert.splitP 4 768 hc459 hc460
theorem hok458 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨768, none, 1, none⟩, ⟨74, none, 1, none⟩] hc458 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨768, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 768 hc459 hc460 (by decide) hok459 hok460

def hc456 : HCert := HCert.splitP 4 767 hc457 hc458
theorem hok456 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨761, none, 1, none⟩, ⟨74, none, 1, none⟩] hc456 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨761, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 767 hc457 hc458 (by decide) hok457 hok458

def hc454 : HCert := HCert.splitP 4 760 hc455 hc456
theorem hok454 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨760, none, 1, none⟩, ⟨74, none, 1, none⟩] hc454 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨760, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 760 hc455 hc456 (by decide) hok455 hok456

def hc452 : HCert := HCert.splitP 4 759 hc453 hc454
theorem hok452 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨757, none, 1, none⟩, ⟨74, none, 1, none⟩] hc452 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨757, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 759 hc453 hc454 (by decide) hok453 hok454

def hc450 : HCert := HCert.splitP 4 756 hc451 hc452
theorem hok450 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨756, none, 1, none⟩, ⟨74, none, 1, none⟩] hc450 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨756, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 756 hc451 hc452 (by decide) hok451 hok452

def hc448 : HCert := HCert.splitP 4 755 hc449 hc450
theorem hok448 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨751, none, 1, none⟩, ⟨74, none, 1, none⟩] hc448 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨751, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 755 hc449 hc450 (by decide) hok449 hok450

def hc446 : HCert := HCert.splitP 4 750 hc447 hc448
theorem hok446 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨750, none, 1, none⟩, ⟨74, none, 1, none⟩] hc446 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨750, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 750 hc447 hc448 (by decide) hok447 hok448

def hc444 : HCert := HCert.splitP 4 749 hc445 hc446
theorem hok444 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨743, none, 1, none⟩, ⟨74, none, 1, none⟩] hc444 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨743, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 749 hc445 hc446 (by decide) hok445 hok446

def hc442 : HCert := HCert.splitP 4 742 hc443 hc444
theorem hok442 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨742, none, 1, none⟩, ⟨74, none, 1, none⟩] hc442 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨742, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 742 hc443 hc444 (by decide) hok443 hok444

def hc440 : HCert := HCert.splitP 4 741 hc441 hc442
theorem hok440 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨739, none, 1, none⟩, ⟨74, none, 1, none⟩] hc440 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨739, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 741 hc441 hc442 (by decide) hok441 hok442

def hc438 : HCert := HCert.splitP 4 738 hc439 hc440
theorem hok438 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨738, none, 1, none⟩, ⟨74, none, 1, none⟩] hc438 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨738, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 738 hc439 hc440 (by decide) hok439 hok440

def hc436 : HCert := HCert.splitP 4 737 hc437 hc438
theorem hok436 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨733, none, 1, none⟩, ⟨74, none, 1, none⟩] hc436 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨733, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 737 hc437 hc438 (by decide) hok437 hok438

def hc434 : HCert := HCert.splitP 4 732 hc435 hc436
theorem hok434 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨732, none, 1, none⟩, ⟨74, none, 1, none⟩] hc434 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨732, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 732 hc435 hc436 (by decide) hok435 hok436

def hc432 : HCert := HCert.splitP 4 731 hc433 hc434
theorem hok432 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨727, none, 1, none⟩, ⟨74, none, 1, none⟩] hc432 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨727, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 731 hc433 hc434 (by decide) hok433 hok434

def hc430 : HCert := HCert.splitP 4 726 hc431 hc432
theorem hok430 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨726, none, 1, none⟩, ⟨74, none, 1, none⟩] hc430 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨726, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 726 hc431 hc432 (by decide) hok431 hok432

def hc428 : HCert := HCert.splitP 4 725 hc429 hc430
theorem hok428 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨719, none, 1, none⟩, ⟨74, none, 1, none⟩] hc428 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨719, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 725 hc429 hc430 (by decide) hok429 hok430

def hc426 : HCert := HCert.splitP 4 718 hc427 hc428
theorem hok426 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨718, none, 1, none⟩, ⟨74, none, 1, none⟩] hc426 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨718, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 718 hc427 hc428 (by decide) hok427 hok428

def hc424 : HCert := HCert.splitP 4 717 hc425 hc426
theorem hok424 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨709, none, 1, none⟩, ⟨74, none, 1, none⟩] hc424 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨709, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 717 hc425 hc426 (by decide) hok425 hok426

def hc422 : HCert := HCert.splitP 4 708 hc423 hc424
theorem hok422 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨708, none, 1, none⟩, ⟨74, none, 1, none⟩] hc422 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨708, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 708 hc423 hc424 (by decide) hok423 hok424

def hc420 : HCert := HCert.splitP 4 707 hc421 hc422
theorem hok420 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨701, none, 1, none⟩, ⟨74, none, 1, none⟩] hc420 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨701, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 707 hc421 hc422 (by decide) hok421 hok422

def hc418 : HCert := HCert.splitP 4 700 hc419 hc420
theorem hok418 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨700, none, 1, none⟩, ⟨74, none, 1, none⟩] hc418 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨700, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 700 hc419 hc420 (by decide) hok419 hok420

def hc416 : HCert := HCert.splitP 4 699 hc417 hc418
theorem hok416 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨691, none, 1, none⟩, ⟨74, none, 1, none⟩] hc416 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨691, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 699 hc417 hc418 (by decide) hok417 hok418

def hc414 : HCert := HCert.splitP 4 690 hc415 hc416
theorem hok414 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨690, none, 1, none⟩, ⟨74, none, 1, none⟩] hc414 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨690, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 690 hc415 hc416 (by decide) hok415 hok416

def hc412 : HCert := HCert.splitP 4 689 hc413 hc414
theorem hok412 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨683, none, 1, none⟩, ⟨74, none, 1, none⟩] hc412 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨683, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 689 hc413 hc414 (by decide) hok413 hok414

def hc410 : HCert := HCert.splitP 4 682 hc411 hc412
theorem hok410 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨682, none, 1, none⟩, ⟨74, none, 1, none⟩] hc410 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨682, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 682 hc411 hc412 (by decide) hok411 hok412

def hc408 : HCert := HCert.splitP 4 681 hc409 hc410
theorem hok408 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨677, none, 1, none⟩, ⟨74, none, 1, none⟩] hc408 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨677, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 681 hc409 hc410 (by decide) hok409 hok410

def hc406 : HCert := HCert.splitP 4 676 hc407 hc408
theorem hok406 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨676, none, 1, none⟩, ⟨74, none, 1, none⟩] hc406 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨676, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 676 hc407 hc408 (by decide) hok407 hok408

def hc404 : HCert := HCert.splitP 4 675 hc405 hc406
theorem hok404 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨673, none, 1, none⟩, ⟨74, none, 1, none⟩] hc404 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨673, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 675 hc405 hc406 (by decide) hok405 hok406

def hc402 : HCert := HCert.splitP 4 672 hc403 hc404
theorem hok402 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨672, none, 1, none⟩, ⟨74, none, 1, none⟩] hc402 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨672, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 672 hc403 hc404 (by decide) hok403 hok404

def hc400 : HCert := HCert.splitP 4 671 hc401 hc402
theorem hok400 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨661, none, 1, none⟩, ⟨74, none, 1, none⟩] hc400 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨661, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 671 hc401 hc402 (by decide) hok401 hok402

def hc398 : HCert := HCert.splitP 4 660 hc399 hc400
theorem hok398 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨660, none, 1, none⟩, ⟨74, none, 1, none⟩] hc398 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨660, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 660 hc399 hc400 (by decide) hok399 hok400

def hc396 : HCert := HCert.splitP 4 659 hc397 hc398
theorem hok396 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨659, none, 1, none⟩, ⟨74, none, 1, none⟩] hc396 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨659, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 659 hc397 hc398 (by decide) hok397 hok398

def hc394 : HCert := HCert.splitP 4 658 hc395 hc396
theorem hok394 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨658, none, 1, none⟩, ⟨74, none, 1, none⟩] hc394 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨658, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 658 hc395 hc396 (by decide) hok395 hok396

def hc392 : HCert := HCert.splitP 4 657 hc393 hc394
theorem hok392 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨653, none, 1, none⟩, ⟨74, none, 1, none⟩] hc392 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨653, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 657 hc393 hc394 (by decide) hok393 hok394

def hc390 : HCert := HCert.splitP 4 652 hc391 hc392
theorem hok390 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨652, none, 1, none⟩, ⟨74, none, 1, none⟩] hc390 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨652, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 652 hc391 hc392 (by decide) hok391 hok392

def hc388 : HCert := HCert.splitP 4 651 hc389 hc390
theorem hok388 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨647, none, 1, none⟩, ⟨74, none, 1, none⟩] hc388 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨647, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 651 hc389 hc390 (by decide) hok389 hok390

def hc386 : HCert := HCert.splitP 4 646 hc387 hc388
theorem hok386 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨646, none, 1, none⟩, ⟨74, none, 1, none⟩] hc386 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨646, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 646 hc387 hc388 (by decide) hok387 hok388

def hc384 : HCert := HCert.splitP 4 645 hc385 hc386
theorem hok384 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨643, none, 1, none⟩, ⟨74, none, 1, none⟩] hc384 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨643, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 645 hc385 hc386 (by decide) hok385 hok386

def hc382 : HCert := HCert.splitP 4 642 hc383 hc384
theorem hok382 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨642, none, 1, none⟩, ⟨74, none, 1, none⟩] hc382 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨642, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 642 hc383 hc384 (by decide) hok383 hok384

def hc380 : HCert := HCert.splitP 4 641 hc381 hc382
theorem hok380 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨641, none, 1, none⟩, ⟨74, none, 1, none⟩] hc380 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨641, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 641 hc381 hc382 (by decide) hok381 hok382

def hc378 : HCert := HCert.splitP 4 640 hc379 hc380
theorem hok378 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨640, none, 1, none⟩, ⟨74, none, 1, none⟩] hc378 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨640, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 640 hc379 hc380 (by decide) hok379 hok380

def hc376 : HCert := HCert.splitP 4 639 hc377 hc378
theorem hok376 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨631, none, 1, none⟩, ⟨74, none, 1, none⟩] hc376 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨631, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 639 hc377 hc378 (by decide) hok377 hok378

def hc374 : HCert := HCert.splitP 4 630 hc375 hc376
theorem hok374 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨630, none, 1, none⟩, ⟨74, none, 1, none⟩] hc374 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨630, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 630 hc375 hc376 (by decide) hok375 hok376

def hc372 : HCert := HCert.splitP 4 629 hc373 hc374
theorem hok372 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨619, none, 1, none⟩, ⟨74, none, 1, none⟩] hc372 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨619, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 629 hc373 hc374 (by decide) hok373 hok374

def hc370 : HCert := HCert.splitP 4 618 hc371 hc372
theorem hok370 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨618, none, 1, none⟩, ⟨74, none, 1, none⟩] hc370 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨618, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 618 hc371 hc372 (by decide) hok371 hok372

def hc368 : HCert := HCert.splitP 4 617 hc369 hc370
theorem hok368 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨617, none, 1, none⟩, ⟨74, none, 1, none⟩] hc368 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨617, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 617 hc369 hc370 (by decide) hok369 hok370

def hc366 : HCert := HCert.splitP 4 616 hc367 hc368
theorem hok366 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨616, none, 1, none⟩, ⟨74, none, 1, none⟩] hc366 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨616, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 616 hc367 hc368 (by decide) hok367 hok368

def hc364 : HCert := HCert.splitP 4 615 hc365 hc366
theorem hok364 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨613, none, 1, none⟩, ⟨74, none, 1, none⟩] hc364 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨613, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 615 hc365 hc366 (by decide) hok365 hok366

def hc362 : HCert := HCert.splitP 4 612 hc363 hc364
theorem hok362 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨612, none, 1, none⟩, ⟨74, none, 1, none⟩] hc362 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨612, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 612 hc363 hc364 (by decide) hok363 hok364

def hc360 : HCert := HCert.splitP 4 611 hc361 hc362
theorem hok360 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨607, none, 1, none⟩, ⟨74, none, 1, none⟩] hc360 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨607, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 611 hc361 hc362 (by decide) hok361 hok362

def hc358 : HCert := HCert.splitP 4 606 hc359 hc360
theorem hok358 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨606, none, 1, none⟩, ⟨74, none, 1, none⟩] hc358 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨606, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 606 hc359 hc360 (by decide) hok359 hok360

def hc356 : HCert := HCert.splitP 4 605 hc357 hc358
theorem hok356 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨601, none, 1, none⟩, ⟨74, none, 1, none⟩] hc356 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨601, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 605 hc357 hc358 (by decide) hok357 hok358

def hc354 : HCert := HCert.splitP 4 600 hc355 hc356
theorem hok354 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨600, none, 1, none⟩, ⟨74, none, 1, none⟩] hc354 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨600, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 600 hc355 hc356 (by decide) hok355 hok356

def hc352 : HCert := HCert.splitP 4 599 hc353 hc354
theorem hok352 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨599, none, 1, none⟩, ⟨74, none, 1, none⟩] hc352 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨599, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 599 hc353 hc354 (by decide) hok353 hok354

def hc350 : HCert := HCert.splitP 4 598 hc351 hc352
theorem hok350 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨598, none, 1, none⟩, ⟨74, none, 1, none⟩] hc350 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨598, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 598 hc351 hc352 (by decide) hok351 hok352

def hc348 : HCert := HCert.splitP 4 597 hc349 hc350
theorem hok348 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨593, none, 1, none⟩, ⟨74, none, 1, none⟩] hc348 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨593, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 597 hc349 hc350 (by decide) hok349 hok350

def hc346 : HCert := HCert.splitP 4 592 hc347 hc348
theorem hok346 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨592, none, 1, none⟩, ⟨74, none, 1, none⟩] hc346 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨592, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 592 hc347 hc348 (by decide) hok347 hok348

def hc344 : HCert := HCert.splitP 4 591 hc345 hc346
theorem hok344 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨587, none, 1, none⟩, ⟨74, none, 1, none⟩] hc344 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨587, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 591 hc345 hc346 (by decide) hok345 hok346

def hc342 : HCert := HCert.splitP 4 586 hc343 hc344
theorem hok342 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨586, none, 1, none⟩, ⟨74, none, 1, none⟩] hc342 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨586, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 586 hc343 hc344 (by decide) hok343 hok344

def hc340 : HCert := HCert.splitP 4 585 hc341 hc342
theorem hok340 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨577, none, 1, none⟩, ⟨74, none, 1, none⟩] hc340 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨577, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 585 hc341 hc342 (by decide) hok341 hok342

def hc338 : HCert := HCert.splitP 4 576 hc339 hc340
theorem hok338 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨576, none, 1, none⟩, ⟨74, none, 1, none⟩] hc338 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨576, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 576 hc339 hc340 (by decide) hok339 hok340

def hc336 : HCert := HCert.splitP 4 575 hc337 hc338
theorem hok336 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨571, none, 1, none⟩, ⟨74, none, 1, none⟩] hc336 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨571, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 575 hc337 hc338 (by decide) hok337 hok338

def hc334 : HCert := HCert.splitP 4 570 hc335 hc336
theorem hok334 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨570, none, 1, none⟩, ⟨74, none, 1, none⟩] hc334 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨570, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 570 hc335 hc336 (by decide) hok335 hok336

def hc332 : HCert := HCert.splitP 4 569 hc333 hc334
theorem hok332 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨569, none, 1, none⟩, ⟨74, none, 1, none⟩] hc332 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨569, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 569 hc333 hc334 (by decide) hok333 hok334

def hc330 : HCert := HCert.splitP 4 568 hc331 hc332
theorem hok330 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨568, none, 1, none⟩, ⟨74, none, 1, none⟩] hc330 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨568, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 568 hc331 hc332 (by decide) hok331 hok332

def hc328 : HCert := HCert.splitP 4 567 hc329 hc330
theorem hok328 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨563, none, 1, none⟩, ⟨74, none, 1, none⟩] hc328 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨563, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 567 hc329 hc330 (by decide) hok329 hok330

def hc326 : HCert := HCert.splitP 4 562 hc327 hc328
theorem hok326 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨562, none, 1, none⟩, ⟨74, none, 1, none⟩] hc326 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨562, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 562 hc327 hc328 (by decide) hok327 hok328

def hc324 : HCert := HCert.splitP 4 561 hc325 hc326
theorem hok324 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨557, none, 1, none⟩, ⟨74, none, 1, none⟩] hc324 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨557, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 561 hc325 hc326 (by decide) hok325 hok326

def hc322 : HCert := HCert.splitP 4 556 hc323 hc324
theorem hok322 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨556, none, 1, none⟩, ⟨74, none, 1, none⟩] hc322 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨556, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 556 hc323 hc324 (by decide) hok323 hok324

def hc320 : HCert := HCert.splitP 4 555 hc321 hc322
theorem hok320 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨547, none, 1, none⟩, ⟨74, none, 1, none⟩] hc320 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨547, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 555 hc321 hc322 (by decide) hok321 hok322

def hc318 : HCert := HCert.splitP 4 546 hc319 hc320
theorem hok318 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨546, none, 1, none⟩, ⟨74, none, 1, none⟩] hc318 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨546, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 546 hc319 hc320 (by decide) hok319 hok320

def hc316 : HCert := HCert.splitP 4 545 hc317 hc318
theorem hok316 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨541, none, 1, none⟩, ⟨74, none, 1, none⟩] hc316 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨541, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 545 hc317 hc318 (by decide) hok317 hok318

def hc314 : HCert := HCert.splitP 4 540 hc315 hc316
theorem hok314 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨540, none, 1, none⟩, ⟨74, none, 1, none⟩] hc314 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨540, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 540 hc315 hc316 (by decide) hok315 hok316

def hc312 : HCert := HCert.splitP 4 539 hc313 hc314
theorem hok312 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨523, none, 1, none⟩, ⟨74, none, 1, none⟩] hc312 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨523, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 539 hc313 hc314 (by decide) hok313 hok314

def hc310 : HCert := HCert.splitP 4 522 hc311 hc312
theorem hok310 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨522, none, 1, none⟩, ⟨74, none, 1, none⟩] hc310 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨522, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 522 hc311 hc312 (by decide) hok311 hok312

def hc308 : HCert := HCert.splitP 4 521 hc309 hc310
theorem hok308 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨521, none, 1, none⟩, ⟨74, none, 1, none⟩] hc308 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨521, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 521 hc309 hc310 (by decide) hok309 hok310

def hc306 : HCert := HCert.splitP 4 520 hc307 hc308
theorem hok306 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨520, none, 1, none⟩, ⟨74, none, 1, none⟩] hc306 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨520, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 520 hc307 hc308 (by decide) hok307 hok308

def hc304 : HCert := HCert.splitP 4 519 hc305 hc306
theorem hok304 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨509, none, 1, none⟩, ⟨74, none, 1, none⟩] hc304 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨509, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 519 hc305 hc306 (by decide) hok305 hok306

def hc302 : HCert := HCert.splitP 4 508 hc303 hc304
theorem hok302 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨508, none, 1, none⟩, ⟨74, none, 1, none⟩] hc302 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨508, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 508 hc303 hc304 (by decide) hok303 hok304

def hc300 : HCert := HCert.splitP 4 507 hc301 hc302
theorem hok300 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨503, none, 1, none⟩, ⟨74, none, 1, none⟩] hc300 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨503, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 507 hc301 hc302 (by decide) hok301 hok302

def hc298 : HCert := HCert.splitP 4 502 hc299 hc300
theorem hok298 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨502, none, 1, none⟩, ⟨74, none, 1, none⟩] hc298 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨502, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 502 hc299 hc300 (by decide) hok299 hok300

def hc296 : HCert := HCert.splitP 4 501 hc297 hc298
theorem hok296 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨499, none, 1, none⟩, ⟨74, none, 1, none⟩] hc296 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨499, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 501 hc297 hc298 (by decide) hok297 hok298

def hc294 : HCert := HCert.splitP 4 498 hc295 hc296
theorem hok294 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨498, none, 1, none⟩, ⟨74, none, 1, none⟩] hc294 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨498, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 498 hc295 hc296 (by decide) hok295 hok296

def hc292 : HCert := HCert.splitP 4 497 hc293 hc294
theorem hok292 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨491, none, 1, none⟩, ⟨74, none, 1, none⟩] hc292 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨491, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 497 hc293 hc294 (by decide) hok293 hok294

def hc290 : HCert := HCert.splitP 4 490 hc291 hc292
theorem hok290 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨490, none, 1, none⟩, ⟨74, none, 1, none⟩] hc290 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨490, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 490 hc291 hc292 (by decide) hok291 hok292

def hc288 : HCert := HCert.splitP 4 489 hc289 hc290
theorem hok288 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨487, none, 1, none⟩, ⟨74, none, 1, none⟩] hc288 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨487, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 489 hc289 hc290 (by decide) hok289 hok290

def hc286 : HCert := HCert.splitP 4 486 hc287 hc288
theorem hok286 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨486, none, 1, none⟩, ⟨74, none, 1, none⟩] hc286 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨486, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 486 hc287 hc288 (by decide) hok287 hok288

def hc284 : HCert := HCert.splitP 4 485 hc285 hc286
theorem hok284 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨479, none, 1, none⟩, ⟨74, none, 1, none⟩] hc284 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨479, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 485 hc285 hc286 (by decide) hok285 hok286

def hc282 : HCert := HCert.splitP 4 478 hc283 hc284
theorem hok282 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨478, none, 1, none⟩, ⟨74, none, 1, none⟩] hc282 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨478, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 478 hc283 hc284 (by decide) hok283 hok284

def hc280 : HCert := HCert.splitP 4 477 hc281 hc282
theorem hok280 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨467, none, 1, none⟩, ⟨74, none, 1, none⟩] hc280 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨467, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 477 hc281 hc282 (by decide) hok281 hok282

def hc278 : HCert := HCert.splitP 4 466 hc279 hc280
theorem hok278 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨466, none, 1, none⟩, ⟨74, none, 1, none⟩] hc278 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨466, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 466 hc279 hc280 (by decide) hok279 hok280

def hc276 : HCert := HCert.splitP 4 465 hc277 hc278
theorem hok276 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨463, none, 1, none⟩, ⟨74, none, 1, none⟩] hc276 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨463, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 465 hc277 hc278 (by decide) hok277 hok278

def hc274 : HCert := HCert.splitP 4 462 hc275 hc276
theorem hok274 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨462, none, 1, none⟩, ⟨74, none, 1, none⟩] hc274 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨462, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 462 hc275 hc276 (by decide) hok275 hok276

def hc272 : HCert := HCert.splitP 4 461 hc273 hc274
theorem hok272 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨461, none, 1, none⟩, ⟨74, none, 1, none⟩] hc272 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨461, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 461 hc273 hc274 (by decide) hok273 hok274

def hc270 : HCert := HCert.splitP 4 460 hc271 hc272
theorem hok270 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨460, none, 1, none⟩, ⟨74, none, 1, none⟩] hc270 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨460, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 460 hc271 hc272 (by decide) hok271 hok272

def hc268 : HCert := HCert.splitP 4 459 hc269 hc270
theorem hok268 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨457, none, 1, none⟩, ⟨74, none, 1, none⟩] hc268 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨457, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 459 hc269 hc270 (by decide) hok269 hok270

def hc266 : HCert := HCert.splitP 4 456 hc267 hc268
theorem hok266 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨456, none, 1, none⟩, ⟨74, none, 1, none⟩] hc266 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨456, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 456 hc267 hc268 (by decide) hok267 hok268

def hc264 : HCert := HCert.splitP 4 455 hc265 hc266
theorem hok264 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨449, none, 1, none⟩, ⟨74, none, 1, none⟩] hc264 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨449, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 455 hc265 hc266 (by decide) hok265 hok266

def hc262 : HCert := HCert.splitP 4 448 hc263 hc264
theorem hok262 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨448, none, 1, none⟩, ⟨74, none, 1, none⟩] hc262 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨448, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 448 hc263 hc264 (by decide) hok263 hok264

def hc260 : HCert := HCert.splitP 4 447 hc261 hc262
theorem hok260 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨443, none, 1, none⟩, ⟨74, none, 1, none⟩] hc260 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨443, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 447 hc261 hc262 (by decide) hok261 hok262

def hc258 : HCert := HCert.splitP 4 442 hc259 hc260
theorem hok258 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨442, none, 1, none⟩, ⟨74, none, 1, none⟩] hc258 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨442, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 442 hc259 hc260 (by decide) hok259 hok260

def hc256 : HCert := HCert.splitP 4 441 hc257 hc258
theorem hok256 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨439, none, 1, none⟩, ⟨74, none, 1, none⟩] hc256 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨439, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 441 hc257 hc258 (by decide) hok257 hok258

def hc254 : HCert := HCert.splitP 4 438 hc255 hc256
theorem hok254 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨438, none, 1, none⟩, ⟨74, none, 1, none⟩] hc254 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨438, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 438 hc255 hc256 (by decide) hok255 hok256

def hc252 : HCert := HCert.splitP 4 437 hc253 hc254
theorem hok252 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨433, none, 1, none⟩, ⟨74, none, 1, none⟩] hc252 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨433, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 437 hc253 hc254 (by decide) hok253 hok254

def hc250 : HCert := HCert.splitP 4 432 hc251 hc252
theorem hok250 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨432, none, 1, none⟩, ⟨74, none, 1, none⟩] hc250 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨432, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 432 hc251 hc252 (by decide) hok251 hok252

def hc248 : HCert := HCert.splitP 4 431 hc249 hc250
theorem hok248 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨431, none, 1, none⟩, ⟨74, none, 1, none⟩] hc248 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨431, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 431 hc249 hc250 (by decide) hok249 hok250

def hc246 : HCert := HCert.splitP 4 430 hc247 hc248
theorem hok246 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨430, none, 1, none⟩, ⟨74, none, 1, none⟩] hc246 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨430, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 430 hc247 hc248 (by decide) hok247 hok248

def hc244 : HCert := HCert.splitP 4 429 hc245 hc246
theorem hok244 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨421, none, 1, none⟩, ⟨74, none, 1, none⟩] hc244 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨421, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 429 hc245 hc246 (by decide) hok245 hok246

def hc242 : HCert := HCert.splitP 4 420 hc243 hc244
theorem hok242 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨420, none, 1, none⟩, ⟨74, none, 1, none⟩] hc242 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨420, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 420 hc243 hc244 (by decide) hok243 hok244

def hc240 : HCert := HCert.splitP 4 419 hc241 hc242
theorem hok240 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨419, none, 1, none⟩, ⟨74, none, 1, none⟩] hc240 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨419, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 419 hc241 hc242 (by decide) hok241 hok242

def hc238 : HCert := HCert.splitP 4 418 hc239 hc240
theorem hok238 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨418, none, 1, none⟩, ⟨74, none, 1, none⟩] hc238 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨418, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 418 hc239 hc240 (by decide) hok239 hok240

def hc236 : HCert := HCert.splitP 4 417 hc237 hc238
theorem hok236 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨409, none, 1, none⟩, ⟨74, none, 1, none⟩] hc236 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨409, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 417 hc237 hc238 (by decide) hok237 hok238

def hc234 : HCert := HCert.splitP 4 408 hc235 hc236
theorem hok234 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨408, none, 1, none⟩, ⟨74, none, 1, none⟩] hc234 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨408, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 408 hc235 hc236 (by decide) hok235 hok236

def hc232 : HCert := HCert.splitP 4 407 hc233 hc234
theorem hok232 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨401, none, 1, none⟩, ⟨74, none, 1, none⟩] hc232 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨401, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 407 hc233 hc234 (by decide) hok233 hok234

def hc230 : HCert := HCert.splitP 4 400 hc231 hc232
theorem hok230 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨400, none, 1, none⟩, ⟨74, none, 1, none⟩] hc230 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨400, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 400 hc231 hc232 (by decide) hok231 hok232

def hc228 : HCert := HCert.splitP 4 399 hc229 hc230
theorem hok228 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨397, none, 1, none⟩, ⟨74, none, 1, none⟩] hc228 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨397, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 399 hc229 hc230 (by decide) hok229 hok230

def hc226 : HCert := HCert.splitP 4 396 hc227 hc228
theorem hok226 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨396, none, 1, none⟩, ⟨74, none, 1, none⟩] hc226 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨396, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 396 hc227 hc228 (by decide) hok227 hok228

def hc224 : HCert := HCert.splitP 4 395 hc225 hc226
theorem hok224 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨389, none, 1, none⟩, ⟨74, none, 1, none⟩] hc224 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨389, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 395 hc225 hc226 (by decide) hok225 hok226

def hc222 : HCert := HCert.splitP 4 388 hc223 hc224
theorem hok222 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨388, none, 1, none⟩, ⟨74, none, 1, none⟩] hc222 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨388, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 388 hc223 hc224 (by decide) hok223 hok224

def hc220 : HCert := HCert.splitP 4 387 hc221 hc222
theorem hok220 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨383, none, 1, none⟩, ⟨74, none, 1, none⟩] hc220 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨383, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 387 hc221 hc222 (by decide) hok221 hok222

def hc218 : HCert := HCert.splitP 4 382 hc219 hc220
theorem hok218 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨382, none, 1, none⟩, ⟨74, none, 1, none⟩] hc218 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨382, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 382 hc219 hc220 (by decide) hok219 hok220

def hc216 : HCert := HCert.splitP 4 381 hc217 hc218
theorem hok216 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨379, none, 1, none⟩, ⟨74, none, 1, none⟩] hc216 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨379, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 381 hc217 hc218 (by decide) hok217 hok218

def hc214 : HCert := HCert.splitP 4 378 hc215 hc216
theorem hok214 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨378, none, 1, none⟩, ⟨74, none, 1, none⟩] hc214 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨378, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 378 hc215 hc216 (by decide) hok215 hok216

def hc212 : HCert := HCert.splitP 4 377 hc213 hc214
theorem hok212 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨373, none, 1, none⟩, ⟨74, none, 1, none⟩] hc212 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨373, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 377 hc213 hc214 (by decide) hok213 hok214

def hc210 : HCert := HCert.splitP 4 372 hc211 hc212
theorem hok210 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨372, none, 1, none⟩, ⟨74, none, 1, none⟩] hc210 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨372, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 372 hc211 hc212 (by decide) hok211 hok212

def hc208 : HCert := HCert.splitP 4 371 hc209 hc210
theorem hok208 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨367, none, 1, none⟩, ⟨74, none, 1, none⟩] hc208 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨367, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 371 hc209 hc210 (by decide) hok209 hok210

def hc206 : HCert := HCert.splitP 4 366 hc207 hc208
theorem hok206 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨366, none, 1, none⟩, ⟨74, none, 1, none⟩] hc206 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨366, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 366 hc207 hc208 (by decide) hok207 hok208

def hc204 : HCert := HCert.splitP 4 365 hc205 hc206
theorem hok204 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨359, none, 1, none⟩, ⟨74, none, 1, none⟩] hc204 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨359, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 365 hc205 hc206 (by decide) hok205 hok206

def hc202 : HCert := HCert.splitP 4 358 hc203 hc204
theorem hok202 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨358, none, 1, none⟩, ⟨74, none, 1, none⟩] hc202 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨358, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 358 hc203 hc204 (by decide) hok203 hok204

def hc200 : HCert := HCert.splitP 4 357 hc201 hc202
theorem hok200 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨353, none, 1, none⟩, ⟨74, none, 1, none⟩] hc200 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨353, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 357 hc201 hc202 (by decide) hok201 hok202

def hc198 : HCert := HCert.splitP 4 352 hc199 hc200
theorem hok198 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨352, none, 1, none⟩, ⟨74, none, 1, none⟩] hc198 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨352, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 352 hc199 hc200 (by decide) hok199 hok200

def hc196 : HCert := HCert.splitP 4 351 hc197 hc198
theorem hok196 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨349, none, 1, none⟩, ⟨74, none, 1, none⟩] hc196 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨349, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 351 hc197 hc198 (by decide) hok197 hok198

def hc194 : HCert := HCert.splitP 4 348 hc195 hc196
theorem hok194 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨348, none, 1, none⟩, ⟨74, none, 1, none⟩] hc194 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨348, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 348 hc195 hc196 (by decide) hok195 hok196

def hc192 : HCert := HCert.splitP 4 347 hc193 hc194
theorem hok192 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨347, none, 1, none⟩, ⟨74, none, 1, none⟩] hc192 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨347, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 347 hc193 hc194 (by decide) hok193 hok194

def hc190 : HCert := HCert.splitP 4 346 hc191 hc192
theorem hok190 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨346, none, 1, none⟩, ⟨74, none, 1, none⟩] hc190 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨346, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 346 hc191 hc192 (by decide) hok191 hok192

def hc188 : HCert := HCert.splitP 4 345 hc189 hc190
theorem hok188 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨337, none, 1, none⟩, ⟨74, none, 1, none⟩] hc188 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨337, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 345 hc189 hc190 (by decide) hok189 hok190

def hc186 : HCert := HCert.splitP 4 336 hc187 hc188
theorem hok186 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨336, none, 1, none⟩, ⟨74, none, 1, none⟩] hc186 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨336, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 336 hc187 hc188 (by decide) hok187 hok188

def hc184 : HCert := HCert.splitP 4 335 hc185 hc186
theorem hok184 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨331, none, 1, none⟩, ⟨74, none, 1, none⟩] hc184 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨331, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 335 hc185 hc186 (by decide) hok185 hok186

def hc182 : HCert := HCert.splitP 4 330 hc183 hc184
theorem hok182 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨330, none, 1, none⟩, ⟨74, none, 1, none⟩] hc182 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨330, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 330 hc183 hc184 (by decide) hok183 hok184

def hc180 : HCert := HCert.splitP 4 329 hc181 hc182
theorem hok180 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨317, none, 1, none⟩, ⟨74, none, 1, none⟩] hc180 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨317, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 329 hc181 hc182 (by decide) hok181 hok182

def hc178 : HCert := HCert.splitP 4 316 hc179 hc180
theorem hok178 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨316, none, 1, none⟩, ⟨74, none, 1, none⟩] hc178 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨316, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 316 hc179 hc180 (by decide) hok179 hok180

def hc176 : HCert := HCert.splitP 4 315 hc177 hc178
theorem hok176 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨313, none, 1, none⟩, ⟨74, none, 1, none⟩] hc176 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨313, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 315 hc177 hc178 (by decide) hok177 hok178

def hc174 : HCert := HCert.splitP 4 312 hc175 hc176
theorem hok174 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨312, none, 1, none⟩, ⟨74, none, 1, none⟩] hc174 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨312, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 312 hc175 hc176 (by decide) hok175 hok176

def hc172 : HCert := HCert.splitP 4 311 hc173 hc174
theorem hok172 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨311, none, 1, none⟩, ⟨74, none, 1, none⟩] hc172 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨311, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 311 hc173 hc174 (by decide) hok173 hok174

def hc170 : HCert := HCert.splitP 4 310 hc171 hc172
theorem hok170 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨310, none, 1, none⟩, ⟨74, none, 1, none⟩] hc170 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨310, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 310 hc171 hc172 (by decide) hok171 hok172

def hc168 : HCert := HCert.splitP 4 309 hc169 hc170
theorem hok168 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨307, none, 1, none⟩, ⟨74, none, 1, none⟩] hc168 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨307, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 309 hc169 hc170 (by decide) hok169 hok170

def hc166 : HCert := HCert.splitP 4 306 hc167 hc168
theorem hok166 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨306, none, 1, none⟩, ⟨74, none, 1, none⟩] hc166 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨306, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 306 hc167 hc168 (by decide) hok167 hok168

def hc164 : HCert := HCert.splitP 4 305 hc165 hc166
theorem hok164 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨293, none, 1, none⟩, ⟨74, none, 1, none⟩] hc164 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨293, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 305 hc165 hc166 (by decide) hok165 hok166

def hc162 : HCert := HCert.splitP 4 292 hc163 hc164
theorem hok162 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨292, none, 1, none⟩, ⟨74, none, 1, none⟩] hc162 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨292, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 292 hc163 hc164 (by decide) hok163 hok164

def hc160 : HCert := HCert.splitP 4 291 hc161 hc162
theorem hok160 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨283, none, 1, none⟩, ⟨74, none, 1, none⟩] hc160 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨283, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 291 hc161 hc162 (by decide) hok161 hok162

def hc158 : HCert := HCert.splitP 4 282 hc159 hc160
theorem hok158 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨282, none, 1, none⟩, ⟨74, none, 1, none⟩] hc158 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨282, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 282 hc159 hc160 (by decide) hok159 hok160

def hc156 : HCert := HCert.splitP 4 281 hc157 hc158
theorem hok156 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨281, none, 1, none⟩, ⟨74, none, 1, none⟩] hc156 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨281, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 281 hc157 hc158 (by decide) hok157 hok158

def hc154 : HCert := HCert.splitP 4 280 hc155 hc156
theorem hok154 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨280, none, 1, none⟩, ⟨74, none, 1, none⟩] hc154 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨280, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 280 hc155 hc156 (by decide) hok155 hok156

def hc152 : HCert := HCert.splitP 4 279 hc153 hc154
theorem hok152 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨277, none, 1, none⟩, ⟨74, none, 1, none⟩] hc152 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨277, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 279 hc153 hc154 (by decide) hok153 hok154

def hc150 : HCert := HCert.splitP 4 276 hc151 hc152
theorem hok150 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨276, none, 1, none⟩, ⟨74, none, 1, none⟩] hc150 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨276, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 276 hc151 hc152 (by decide) hok151 hok152

def hc148 : HCert := HCert.splitP 4 275 hc149 hc150
theorem hok148 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨271, none, 1, none⟩, ⟨74, none, 1, none⟩] hc148 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨271, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 275 hc149 hc150 (by decide) hok149 hok150

def hc146 : HCert := HCert.splitP 4 270 hc147 hc148
theorem hok146 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨270, none, 1, none⟩, ⟨74, none, 1, none⟩] hc146 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨270, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 270 hc147 hc148 (by decide) hok147 hok148

def hc144 : HCert := HCert.splitP 4 269 hc145 hc146
theorem hok144 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨269, none, 1, none⟩, ⟨74, none, 1, none⟩] hc144 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨269, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 269 hc145 hc146 (by decide) hok145 hok146

def hc142 : HCert := HCert.splitP 4 268 hc143 hc144
theorem hok142 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨268, none, 1, none⟩, ⟨74, none, 1, none⟩] hc142 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨268, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 268 hc143 hc144 (by decide) hok143 hok144

def hc140 : HCert := HCert.splitP 4 267 hc141 hc142
theorem hok140 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨263, none, 1, none⟩, ⟨74, none, 1, none⟩] hc140 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨263, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 267 hc141 hc142 (by decide) hok141 hok142

def hc138 : HCert := HCert.splitP 4 262 hc139 hc140
theorem hok138 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨262, none, 1, none⟩, ⟨74, none, 1, none⟩] hc138 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨262, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 262 hc139 hc140 (by decide) hok139 hok140

def hc136 : HCert := HCert.splitP 4 261 hc137 hc138
theorem hok136 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨257, none, 1, none⟩, ⟨74, none, 1, none⟩] hc136 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨257, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 261 hc137 hc138 (by decide) hok137 hok138

def hc134 : HCert := HCert.splitP 4 256 hc135 hc136
theorem hok134 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨256, none, 1, none⟩, ⟨74, none, 1, none⟩] hc134 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨256, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 256 hc135 hc136 (by decide) hok135 hok136

def hc132 : HCert := HCert.splitP 4 255 hc133 hc134
theorem hok132 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨251, none, 1, none⟩, ⟨74, none, 1, none⟩] hc132 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨251, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 255 hc133 hc134 (by decide) hok133 hok134

def hc130 : HCert := HCert.splitP 4 250 hc131 hc132
theorem hok130 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨250, none, 1, none⟩, ⟨74, none, 1, none⟩] hc130 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨250, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 250 hc131 hc132 (by decide) hok131 hok132

def hc128 : HCert := HCert.splitP 4 249 hc129 hc130
theorem hok128 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨241, none, 1, none⟩, ⟨74, none, 1, none⟩] hc128 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨241, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 249 hc129 hc130 (by decide) hok129 hok130

def hc126 : HCert := HCert.splitP 4 240 hc127 hc128
theorem hok126 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨240, none, 1, none⟩, ⟨74, none, 1, none⟩] hc126 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨240, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 240 hc127 hc128 (by decide) hok127 hok128

def hc124 : HCert := HCert.splitP 4 239 hc125 hc126
theorem hok124 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨239, none, 1, none⟩, ⟨74, none, 1, none⟩] hc124 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨239, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 239 hc125 hc126 (by decide) hok125 hok126

def hc122 : HCert := HCert.splitP 4 238 hc123 hc124
theorem hok122 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨238, none, 1, none⟩, ⟨74, none, 1, none⟩] hc122 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨238, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 238 hc123 hc124 (by decide) hok123 hok124

def hc120 : HCert := HCert.splitP 4 237 hc121 hc122
theorem hok120 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨233, none, 1, none⟩, ⟨74, none, 1, none⟩] hc120 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨233, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 237 hc121 hc122 (by decide) hok121 hok122

def hc118 : HCert := HCert.splitP 4 232 hc119 hc120
theorem hok118 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨232, none, 1, none⟩, ⟨74, none, 1, none⟩] hc118 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨232, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 232 hc119 hc120 (by decide) hok119 hok120

def hc116 : HCert := HCert.splitP 4 231 hc117 hc118
theorem hok116 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨229, none, 1, none⟩, ⟨74, none, 1, none⟩] hc116 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨229, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 231 hc117 hc118 (by decide) hok117 hok118

def hc114 : HCert := HCert.splitP 4 228 hc115 hc116
theorem hok114 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨228, none, 1, none⟩, ⟨74, none, 1, none⟩] hc114 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨228, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 228 hc115 hc116 (by decide) hok115 hok116

def hc112 : HCert := HCert.splitP 4 227 hc113 hc114
theorem hok112 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨227, none, 1, none⟩, ⟨74, none, 1, none⟩] hc112 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨227, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 227 hc113 hc114 (by decide) hok113 hok114

def hc110 : HCert := HCert.splitP 4 226 hc111 hc112
theorem hok110 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨226, none, 1, none⟩, ⟨74, none, 1, none⟩] hc110 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨226, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 226 hc111 hc112 (by decide) hok111 hok112

def hc108 : HCert := HCert.splitP 4 225 hc109 hc110
theorem hok108 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨223, none, 1, none⟩, ⟨74, none, 1, none⟩] hc108 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨223, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 225 hc109 hc110 (by decide) hok109 hok110

def hc106 : HCert := HCert.splitP 4 222 hc107 hc108
theorem hok106 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨222, none, 1, none⟩, ⟨74, none, 1, none⟩] hc106 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨222, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 222 hc107 hc108 (by decide) hok107 hok108

def hc104 : HCert := HCert.splitP 4 221 hc105 hc106
theorem hok104 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨211, none, 1, none⟩, ⟨74, none, 1, none⟩] hc104 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨211, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 221 hc105 hc106 (by decide) hok105 hok106

def hc102 : HCert := HCert.splitP 4 210 hc103 hc104
theorem hok102 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨210, none, 1, none⟩, ⟨74, none, 1, none⟩] hc102 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨210, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 210 hc103 hc104 (by decide) hok103 hok104

def hc100 : HCert := HCert.splitP 4 209 hc101 hc102
theorem hok100 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨199, none, 1, none⟩, ⟨74, none, 1, none⟩] hc100 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨199, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 209 hc101 hc102 (by decide) hok101 hok102

def hc98 : HCert := HCert.splitP 4 198 hc99 hc100
theorem hok98 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨198, none, 1, none⟩, ⟨74, none, 1, none⟩] hc98 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨198, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 198 hc99 hc100 (by decide) hok99 hok100

def hc96 : HCert := HCert.splitP 4 197 hc97 hc98
theorem hok96 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨197, none, 1, none⟩, ⟨74, none, 1, none⟩] hc96 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨197, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 197 hc97 hc98 (by decide) hok97 hok98

def hc94 : HCert := HCert.splitP 4 196 hc95 hc96
theorem hok94 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨196, none, 1, none⟩, ⟨74, none, 1, none⟩] hc94 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨196, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 196 hc95 hc96 (by decide) hok95 hok96

def hc92 : HCert := HCert.splitP 4 195 hc93 hc94
theorem hok92 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨193, none, 1, none⟩, ⟨74, none, 1, none⟩] hc92 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨193, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 195 hc93 hc94 (by decide) hok93 hok94

def hc90 : HCert := HCert.splitP 4 192 hc91 hc92
theorem hok90 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨192, none, 1, none⟩, ⟨74, none, 1, none⟩] hc90 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨192, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 192 hc91 hc92 (by decide) hok91 hok92

def hc88 : HCert := HCert.splitP 4 191 hc89 hc90
theorem hok88 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨191, none, 1, none⟩, ⟨74, none, 1, none⟩] hc88 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨191, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 191 hc89 hc90 (by decide) hok89 hok90

def hc86 : HCert := HCert.splitP 4 190 hc87 hc88
theorem hok86 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨190, none, 1, none⟩, ⟨74, none, 1, none⟩] hc86 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨190, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 190 hc87 hc88 (by decide) hok87 hok88

def hc84 : HCert := HCert.splitP 4 189 hc85 hc86
theorem hok84 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨181, none, 1, none⟩, ⟨74, none, 1, none⟩] hc84 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨181, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 189 hc85 hc86 (by decide) hok85 hok86

def hc82 : HCert := HCert.splitP 4 180 hc83 hc84
theorem hok82 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨180, none, 1, none⟩, ⟨74, none, 1, none⟩] hc82 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨180, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 180 hc83 hc84 (by decide) hok83 hok84

def hc80 : HCert := HCert.splitP 4 179 hc81 hc82
theorem hok80 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨179, none, 1, none⟩, ⟨74, none, 1, none⟩] hc80 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨179, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 179 hc81 hc82 (by decide) hok81 hok82

def hc78 : HCert := HCert.splitP 4 178 hc79 hc80
theorem hok78 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨178, none, 1, none⟩, ⟨74, none, 1, none⟩] hc78 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨178, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 178 hc79 hc80 (by decide) hok79 hok80

def hc76 : HCert := HCert.splitP 4 177 hc77 hc78
theorem hok76 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨173, none, 1, none⟩, ⟨74, none, 1, none⟩] hc76 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨173, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 177 hc77 hc78 (by decide) hok77 hok78

def hc74 : HCert := HCert.splitP 4 172 hc75 hc76
theorem hok74 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨172, none, 1, none⟩, ⟨74, none, 1, none⟩] hc74 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨172, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 172 hc75 hc76 (by decide) hok75 hok76

def hc72 : HCert := HCert.splitP 4 171 hc73 hc74
theorem hok72 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨167, none, 1, none⟩, ⟨74, none, 1, none⟩] hc72 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨167, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 171 hc73 hc74 (by decide) hok73 hok74

def hc70 : HCert := HCert.splitP 4 166 hc71 hc72
theorem hok70 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨166, none, 1, none⟩, ⟨74, none, 1, none⟩] hc70 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨166, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 166 hc71 hc72 (by decide) hok71 hok72

def hc68 : HCert := HCert.splitP 4 165 hc69 hc70
theorem hok68 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨163, none, 1, none⟩, ⟨74, none, 1, none⟩] hc68 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨163, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 165 hc69 hc70 (by decide) hok69 hok70

def hc66 : HCert := HCert.splitP 4 162 hc67 hc68
theorem hok66 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨162, none, 1, none⟩, ⟨74, none, 1, none⟩] hc66 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨162, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 162 hc67 hc68 (by decide) hok67 hok68

def hc64 : HCert := HCert.splitP 4 161 hc65 hc66
theorem hok64 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨157, none, 1, none⟩, ⟨74, none, 1, none⟩] hc64 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨157, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 161 hc65 hc66 (by decide) hok65 hok66

def hc62 : HCert := HCert.splitP 4 156 hc63 hc64
theorem hok62 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨156, none, 1, none⟩, ⟨74, none, 1, none⟩] hc62 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨156, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 156 hc63 hc64 (by decide) hok63 hok64

def hc60 : HCert := HCert.splitP 4 155 hc61 hc62
theorem hok60 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨151, none, 1, none⟩, ⟨74, none, 1, none⟩] hc60 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨151, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 155 hc61 hc62 (by decide) hok61 hok62

def hc58 : HCert := HCert.splitP 4 150 hc59 hc60
theorem hok58 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨150, none, 1, none⟩, ⟨74, none, 1, none⟩] hc58 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨150, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 150 hc59 hc60 (by decide) hok59 hok60

def hc56 : HCert := HCert.splitP 4 149 hc57 hc58
theorem hok56 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨149, none, 1, none⟩, ⟨74, none, 1, none⟩] hc56 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨149, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 149 hc57 hc58 (by decide) hok57 hok58

def hc54 : HCert := HCert.splitP 4 148 hc55 hc56
theorem hok54 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨148, none, 1, none⟩, ⟨74, none, 1, none⟩] hc54 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨148, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 148 hc55 hc56 (by decide) hok55 hok56

def hc52 : HCert := HCert.splitP 4 147 hc53 hc54
theorem hok52 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨139, none, 1, none⟩, ⟨74, none, 1, none⟩] hc52 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨139, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 147 hc53 hc54 (by decide) hok53 hok54

def hc50 : HCert := HCert.splitP 4 138 hc51 hc52
theorem hok50 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨138, none, 1, none⟩, ⟨74, none, 1, none⟩] hc50 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨138, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 138 hc51 hc52 (by decide) hok51 hok52

def hc48 : HCert := HCert.splitP 4 137 hc49 hc50
theorem hok48 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨137, none, 1, none⟩, ⟨74, none, 1, none⟩] hc48 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨137, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 137 hc49 hc50 (by decide) hok49 hok50

def hc46 : HCert := HCert.splitP 4 136 hc47 hc48
theorem hok46 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨136, none, 1, none⟩, ⟨74, none, 1, none⟩] hc46 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨136, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 136 hc47 hc48 (by decide) hok47 hok48

def hc44 : HCert := HCert.splitP 4 135 hc45 hc46
theorem hok44 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨131, none, 1, none⟩, ⟨74, none, 1, none⟩] hc44 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨131, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 135 hc45 hc46 (by decide) hok45 hok46

def hc42 : HCert := HCert.splitP 4 130 hc43 hc44
theorem hok42 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨130, none, 1, none⟩, ⟨74, none, 1, none⟩] hc42 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨130, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 130 hc43 hc44 (by decide) hok43 hok44

def hc40 : HCert := HCert.splitP 4 129 hc41 hc42
theorem hok40 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨127, none, 1, none⟩, ⟨74, none, 1, none⟩] hc40 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨127, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 129 hc41 hc42 (by decide) hok41 hok42

def hc38 : HCert := HCert.splitP 4 126 hc39 hc40
theorem hok38 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨126, none, 1, none⟩, ⟨74, none, 1, none⟩] hc38 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨126, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 126 hc39 hc40 (by decide) hok39 hok40

def hc36 : HCert := HCert.splitP 4 125 hc37 hc38
theorem hok36 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨113, none, 1, none⟩, ⟨74, none, 1, none⟩] hc36 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨113, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 125 hc37 hc38 (by decide) hok37 hok38

def hc34 : HCert := HCert.splitP 4 112 hc35 hc36
theorem hok34 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨112, none, 1, none⟩, ⟨74, none, 1, none⟩] hc34 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨112, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 112 hc35 hc36 (by decide) hok35 hok36

def hc32 : HCert := HCert.splitP 4 111 hc33 hc34
theorem hok32 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨109, none, 1, none⟩, ⟨74, none, 1, none⟩] hc32 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨109, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 111 hc33 hc34 (by decide) hok33 hok34

def hc30 : HCert := HCert.splitP 4 108 hc31 hc32
theorem hok30 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨108, none, 1, none⟩, ⟨74, none, 1, none⟩] hc30 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨108, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 108 hc31 hc32 (by decide) hok31 hok32

def hc28 : HCert := HCert.splitP 4 107 hc29 hc30
theorem hok28 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨107, none, 1, none⟩, ⟨74, none, 1, none⟩] hc28 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨107, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 107 hc29 hc30 (by decide) hok29 hok30

def hc26 : HCert := HCert.splitP 4 106 hc27 hc28
theorem hok26 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨106, none, 1, none⟩, ⟨74, none, 1, none⟩] hc26 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨106, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 106 hc27 hc28 (by decide) hok27 hok28

def hc24 : HCert := HCert.splitP 4 105 hc25 hc26
theorem hok24 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨103, none, 1, none⟩, ⟨74, none, 1, none⟩] hc24 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨103, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 105 hc25 hc26 (by decide) hok25 hok26

def hc22 : HCert := HCert.splitP 4 102 hc23 hc24
theorem hok22 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨102, none, 1, none⟩, ⟨74, none, 1, none⟩] hc22 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨102, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 102 hc23 hc24 (by decide) hok23 hok24

def hc20 : HCert := HCert.splitP 4 101 hc21 hc22
theorem hok20 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨101, none, 1, none⟩, ⟨74, none, 1, none⟩] hc20 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨101, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 101 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 4 100 hc19 hc20
theorem hok18 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨100, none, 1, none⟩, ⟨74, none, 1, none⟩] hc18 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨100, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 100 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 4 99 hc17 hc18
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨97, none, 1, none⟩, ⟨74, none, 1, none⟩] hc16 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨97, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 99 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 4 96 hc15 hc16
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨96, none, 1, none⟩, ⟨74, none, 1, none⟩] hc14 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨96, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 96 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 4 95 hc13 hc14
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨89, none, 1, none⟩, ⟨74, none, 1, none⟩] hc12 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨89, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 95 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 4 88 hc11 hc12
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨88, none, 1, none⟩, ⟨74, none, 1, none⟩] hc10 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨88, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 88 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 4 87 hc9 hc10
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨83, none, 1, none⟩, ⟨74, none, 1, none⟩] hc8 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨83, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 87 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 4 82 hc7 hc8
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨82, none, 1, none⟩, ⟨74, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨82, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 82 hc7 hc8 (by decide) hok7 hok8

def hc4 : HCert := HCert.splitP 4 81 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨79, none, 1, none⟩, ⟨74, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨79, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 81 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 4 78 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨74, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨78, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 78 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 4 77 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨73, none, 1, none⟩, ⟨74, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨73, none, 1, none⟩, ⟨74, none, 1, none⟩] 4 77 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨73, none, 1, none⟩, ⟨74, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R00Box

#print axioms LibAOmega6Q5R00Box.cert_ok

#print axioms LibAOmega6Q5R00Box.hok1
#print axioms LibAOmega6Q5R00Box.hok3
#print axioms LibAOmega6Q5R00Box.hok5
#print axioms LibAOmega6Q5R00Box.hok7
#print axioms LibAOmega6Q5R00Box.hok9
#print axioms LibAOmega6Q5R00Box.hok11
#print axioms LibAOmega6Q5R00Box.hok13
#print axioms LibAOmega6Q5R00Box.hok15
#print axioms LibAOmega6Q5R00Box.hok17
#print axioms LibAOmega6Q5R00Box.hok19
#print axioms LibAOmega6Q5R00Box.hok21
#print axioms LibAOmega6Q5R00Box.hok23
#print axioms LibAOmega6Q5R00Box.hok25
#print axioms LibAOmega6Q5R00Box.hok27
#print axioms LibAOmega6Q5R00Box.hok29
#print axioms LibAOmega6Q5R00Box.hok31
#print axioms LibAOmega6Q5R00Box.hok33
#print axioms LibAOmega6Q5R00Box.hok35
#print axioms LibAOmega6Q5R00Box.hok37
#print axioms LibAOmega6Q5R00Box.hok39
#print axioms LibAOmega6Q5R00Box.hok41
#print axioms LibAOmega6Q5R00Box.hok43
#print axioms LibAOmega6Q5R00Box.hok45
#print axioms LibAOmega6Q5R00Box.hok47
#print axioms LibAOmega6Q5R00Box.hok49
#print axioms LibAOmega6Q5R00Box.hok51
#print axioms LibAOmega6Q5R00Box.hok53
#print axioms LibAOmega6Q5R00Box.hok55
#print axioms LibAOmega6Q5R00Box.hok57
#print axioms LibAOmega6Q5R00Box.hok59
#print axioms LibAOmega6Q5R00Box.hok61
#print axioms LibAOmega6Q5R00Box.hok63
#print axioms LibAOmega6Q5R00Box.hok65
#print axioms LibAOmega6Q5R00Box.hok67
#print axioms LibAOmega6Q5R00Box.hok69
#print axioms LibAOmega6Q5R00Box.hok71
#print axioms LibAOmega6Q5R00Box.hok73
#print axioms LibAOmega6Q5R00Box.hok75
#print axioms LibAOmega6Q5R00Box.hok77
#print axioms LibAOmega6Q5R00Box.hok79
#print axioms LibAOmega6Q5R00Box.hok81
#print axioms LibAOmega6Q5R00Box.hok83
#print axioms LibAOmega6Q5R00Box.hok85
#print axioms LibAOmega6Q5R00Box.hok87
#print axioms LibAOmega6Q5R00Box.hok89
#print axioms LibAOmega6Q5R00Box.hok91
#print axioms LibAOmega6Q5R00Box.hok93
#print axioms LibAOmega6Q5R00Box.hok95
#print axioms LibAOmega6Q5R00Box.hok97
#print axioms LibAOmega6Q5R00Box.hok99
#print axioms LibAOmega6Q5R00Box.hok101
#print axioms LibAOmega6Q5R00Box.hok103
#print axioms LibAOmega6Q5R00Box.hok105
#print axioms LibAOmega6Q5R00Box.hok107
#print axioms LibAOmega6Q5R00Box.hok109
#print axioms LibAOmega6Q5R00Box.hok111
#print axioms LibAOmega6Q5R00Box.hok113
#print axioms LibAOmega6Q5R00Box.hok115
#print axioms LibAOmega6Q5R00Box.hok117
#print axioms LibAOmega6Q5R00Box.hok119
#print axioms LibAOmega6Q5R00Box.hok121
#print axioms LibAOmega6Q5R00Box.hok123
#print axioms LibAOmega6Q5R00Box.hok125
#print axioms LibAOmega6Q5R00Box.hok127
#print axioms LibAOmega6Q5R00Box.hok129
#print axioms LibAOmega6Q5R00Box.hok131
#print axioms LibAOmega6Q5R00Box.hok133
#print axioms LibAOmega6Q5R00Box.hok135
#print axioms LibAOmega6Q5R00Box.hok137
#print axioms LibAOmega6Q5R00Box.hok139
#print axioms LibAOmega6Q5R00Box.hok141
#print axioms LibAOmega6Q5R00Box.hok143
#print axioms LibAOmega6Q5R00Box.hok145
#print axioms LibAOmega6Q5R00Box.hok147
#print axioms LibAOmega6Q5R00Box.hok149
#print axioms LibAOmega6Q5R00Box.hok151
#print axioms LibAOmega6Q5R00Box.hok153
#print axioms LibAOmega6Q5R00Box.hok155
#print axioms LibAOmega6Q5R00Box.hok157
#print axioms LibAOmega6Q5R00Box.hok159
#print axioms LibAOmega6Q5R00Box.hok161
#print axioms LibAOmega6Q5R00Box.hok163
#print axioms LibAOmega6Q5R00Box.hok165
#print axioms LibAOmega6Q5R00Box.hok167
#print axioms LibAOmega6Q5R00Box.hok169
#print axioms LibAOmega6Q5R00Box.hok171
#print axioms LibAOmega6Q5R00Box.hok173
#print axioms LibAOmega6Q5R00Box.hok175
#print axioms LibAOmega6Q5R00Box.hok177
#print axioms LibAOmega6Q5R00Box.hok179
#print axioms LibAOmega6Q5R00Box.hok181
#print axioms LibAOmega6Q5R00Box.hok183
#print axioms LibAOmega6Q5R00Box.hok185
#print axioms LibAOmega6Q5R00Box.hok187
#print axioms LibAOmega6Q5R00Box.hok189
#print axioms LibAOmega6Q5R00Box.hok191
#print axioms LibAOmega6Q5R00Box.hok193
#print axioms LibAOmega6Q5R00Box.hok195
#print axioms LibAOmega6Q5R00Box.hok197
#print axioms LibAOmega6Q5R00Box.hok199
#print axioms LibAOmega6Q5R00Box.hok201
#print axioms LibAOmega6Q5R00Box.hok203
#print axioms LibAOmega6Q5R00Box.hok205
#print axioms LibAOmega6Q5R00Box.hok207
#print axioms LibAOmega6Q5R00Box.hok209
#print axioms LibAOmega6Q5R00Box.hok211
#print axioms LibAOmega6Q5R00Box.hok213
#print axioms LibAOmega6Q5R00Box.hok215
#print axioms LibAOmega6Q5R00Box.hok217
#print axioms LibAOmega6Q5R00Box.hok219
#print axioms LibAOmega6Q5R00Box.hok221
#print axioms LibAOmega6Q5R00Box.hok223
#print axioms LibAOmega6Q5R00Box.hok225
#print axioms LibAOmega6Q5R00Box.hok227
#print axioms LibAOmega6Q5R00Box.hok229
#print axioms LibAOmega6Q5R00Box.hok231
#print axioms LibAOmega6Q5R00Box.hok233
#print axioms LibAOmega6Q5R00Box.hok235
#print axioms LibAOmega6Q5R00Box.hok237
#print axioms LibAOmega6Q5R00Box.hok239
#print axioms LibAOmega6Q5R00Box.hok241
#print axioms LibAOmega6Q5R00Box.hok243
#print axioms LibAOmega6Q5R00Box.hok245
#print axioms LibAOmega6Q5R00Box.hok247
#print axioms LibAOmega6Q5R00Box.hok249
#print axioms LibAOmega6Q5R00Box.hok251
#print axioms LibAOmega6Q5R00Box.hok253
#print axioms LibAOmega6Q5R00Box.hok255
#print axioms LibAOmega6Q5R00Box.hok257
#print axioms LibAOmega6Q5R00Box.hok259
#print axioms LibAOmega6Q5R00Box.hok261
#print axioms LibAOmega6Q5R00Box.hok263
#print axioms LibAOmega6Q5R00Box.hok265
#print axioms LibAOmega6Q5R00Box.hok267
#print axioms LibAOmega6Q5R00Box.hok269
#print axioms LibAOmega6Q5R00Box.hok271
#print axioms LibAOmega6Q5R00Box.hok273
#print axioms LibAOmega6Q5R00Box.hok275
#print axioms LibAOmega6Q5R00Box.hok277
#print axioms LibAOmega6Q5R00Box.hok279
#print axioms LibAOmega6Q5R00Box.hok281
#print axioms LibAOmega6Q5R00Box.hok283
#print axioms LibAOmega6Q5R00Box.hok285
#print axioms LibAOmega6Q5R00Box.hok287
#print axioms LibAOmega6Q5R00Box.hok289
#print axioms LibAOmega6Q5R00Box.hok291
#print axioms LibAOmega6Q5R00Box.hok293
#print axioms LibAOmega6Q5R00Box.hok295
#print axioms LibAOmega6Q5R00Box.hok297
#print axioms LibAOmega6Q5R00Box.hok299
#print axioms LibAOmega6Q5R00Box.hok301
#print axioms LibAOmega6Q5R00Box.hok303
#print axioms LibAOmega6Q5R00Box.hok305
#print axioms LibAOmega6Q5R00Box.hok307
#print axioms LibAOmega6Q5R00Box.hok309
#print axioms LibAOmega6Q5R00Box.hok311
#print axioms LibAOmega6Q5R00Box.hok313
#print axioms LibAOmega6Q5R00Box.hok315
#print axioms LibAOmega6Q5R00Box.hok317
#print axioms LibAOmega6Q5R00Box.hok319
#print axioms LibAOmega6Q5R00Box.hok321
#print axioms LibAOmega6Q5R00Box.hok323
#print axioms LibAOmega6Q5R00Box.hok325
#print axioms LibAOmega6Q5R00Box.hok327
#print axioms LibAOmega6Q5R00Box.hok329
#print axioms LibAOmega6Q5R00Box.hok331
#print axioms LibAOmega6Q5R00Box.hok333
#print axioms LibAOmega6Q5R00Box.hok335
#print axioms LibAOmega6Q5R00Box.hok337
#print axioms LibAOmega6Q5R00Box.hok339
#print axioms LibAOmega6Q5R00Box.hok341
#print axioms LibAOmega6Q5R00Box.hok343
#print axioms LibAOmega6Q5R00Box.hok345
#print axioms LibAOmega6Q5R00Box.hok347
#print axioms LibAOmega6Q5R00Box.hok349
#print axioms LibAOmega6Q5R00Box.hok351
#print axioms LibAOmega6Q5R00Box.hok353
#print axioms LibAOmega6Q5R00Box.hok355
#print axioms LibAOmega6Q5R00Box.hok357
#print axioms LibAOmega6Q5R00Box.hok359
#print axioms LibAOmega6Q5R00Box.hok361
#print axioms LibAOmega6Q5R00Box.hok363
#print axioms LibAOmega6Q5R00Box.hok365
#print axioms LibAOmega6Q5R00Box.hok367
#print axioms LibAOmega6Q5R00Box.hok369
#print axioms LibAOmega6Q5R00Box.hok371
#print axioms LibAOmega6Q5R00Box.hok373
#print axioms LibAOmega6Q5R00Box.hok375
#print axioms LibAOmega6Q5R00Box.hok377
#print axioms LibAOmega6Q5R00Box.hok379
#print axioms LibAOmega6Q5R00Box.hok381
#print axioms LibAOmega6Q5R00Box.hok383
#print axioms LibAOmega6Q5R00Box.hok385
#print axioms LibAOmega6Q5R00Box.hok387
#print axioms LibAOmega6Q5R00Box.hok389
#print axioms LibAOmega6Q5R00Box.hok391
#print axioms LibAOmega6Q5R00Box.hok393
#print axioms LibAOmega6Q5R00Box.hok395
#print axioms LibAOmega6Q5R00Box.hok397
#print axioms LibAOmega6Q5R00Box.hok399
#print axioms LibAOmega6Q5R00Box.hok401
#print axioms LibAOmega6Q5R00Box.hok403
#print axioms LibAOmega6Q5R00Box.hok405
#print axioms LibAOmega6Q5R00Box.hok407
#print axioms LibAOmega6Q5R00Box.hok409
#print axioms LibAOmega6Q5R00Box.hok411
#print axioms LibAOmega6Q5R00Box.hok413
#print axioms LibAOmega6Q5R00Box.hok415
#print axioms LibAOmega6Q5R00Box.hok417
#print axioms LibAOmega6Q5R00Box.hok419
#print axioms LibAOmega6Q5R00Box.hok421
#print axioms LibAOmega6Q5R00Box.hok423
#print axioms LibAOmega6Q5R00Box.hok425
#print axioms LibAOmega6Q5R00Box.hok427
#print axioms LibAOmega6Q5R00Box.hok429
#print axioms LibAOmega6Q5R00Box.hok431
#print axioms LibAOmega6Q5R00Box.hok433
#print axioms LibAOmega6Q5R00Box.hok435
#print axioms LibAOmega6Q5R00Box.hok437
#print axioms LibAOmega6Q5R00Box.hok439
#print axioms LibAOmega6Q5R00Box.hok441
#print axioms LibAOmega6Q5R00Box.hok443
#print axioms LibAOmega6Q5R00Box.hok445
#print axioms LibAOmega6Q5R00Box.hok447
#print axioms LibAOmega6Q5R00Box.hok449
#print axioms LibAOmega6Q5R00Box.hok451
#print axioms LibAOmega6Q5R00Box.hok453
#print axioms LibAOmega6Q5R00Box.hok455
#print axioms LibAOmega6Q5R00Box.hok457
#print axioms LibAOmega6Q5R00Box.hok459
#print axioms LibAOmega6Q5R00Box.hok461
#print axioms LibAOmega6Q5R00Box.hok463
#print axioms LibAOmega6Q5R00Box.hok465
#print axioms LibAOmega6Q5R00Box.hok467
#print axioms LibAOmega6Q5R00Box.hok469
#print axioms LibAOmega6Q5R00Box.hok471
#print axioms LibAOmega6Q5R00Box.hok473
#print axioms LibAOmega6Q5R00Box.hok475
#print axioms LibAOmega6Q5R00Box.hok477
#print axioms LibAOmega6Q5R00Box.hok479
#print axioms LibAOmega6Q5R00Box.hok481
#print axioms LibAOmega6Q5R00Box.hok483
#print axioms LibAOmega6Q5R00Box.hok485
#print axioms LibAOmega6Q5R00Box.hok487
#print axioms LibAOmega6Q5R00Box.hok489
#print axioms LibAOmega6Q5R00Box.hok491
#print axioms LibAOmega6Q5R00Box.hok493
#print axioms LibAOmega6Q5R00Box.hok495
#print axioms LibAOmega6Q5R00Box.hok497
#print axioms LibAOmega6Q5R00Box.hok499
#print axioms LibAOmega6Q5R00Box.hok501
#print axioms LibAOmega6Q5R00Box.hok503
#print axioms LibAOmega6Q5R00Box.hok505
#print axioms LibAOmega6Q5R00Box.hok507
#print axioms LibAOmega6Q5R00Box.hok509
#print axioms LibAOmega6Q5R00Box.hok511
#print axioms LibAOmega6Q5R00Box.hok513
#print axioms LibAOmega6Q5R00Box.hok515
#print axioms LibAOmega6Q5R00Box.hok517
#print axioms LibAOmega6Q5R00Box.hok519
#print axioms LibAOmega6Q5R00Box.hok521
#print axioms LibAOmega6Q5R00Box.hok523
#print axioms LibAOmega6Q5R00Box.hok525
#print axioms LibAOmega6Q5R00Box.hok527
#print axioms LibAOmega6Q5R00Box.hok529
#print axioms LibAOmega6Q5R00Box.hok531
#print axioms LibAOmega6Q5R00Box.hok533
#print axioms LibAOmega6Q5R00Box.hok535
#print axioms LibAOmega6Q5R00Box.hok537
#print axioms LibAOmega6Q5R00Box.hok539
#print axioms LibAOmega6Q5R00Box.hok541
#print axioms LibAOmega6Q5R00Box.hok543
#print axioms LibAOmega6Q5R00Box.hok545
#print axioms LibAOmega6Q5R00Box.hok547
#print axioms LibAOmega6Q5R00Box.hok549
#print axioms LibAOmega6Q5R00Box.hok551
#print axioms LibAOmega6Q5R00Box.hok553
#print axioms LibAOmega6Q5R00Box.hok555
#print axioms LibAOmega6Q5R00Box.hok557
#print axioms LibAOmega6Q5R00Box.hok559
#print axioms LibAOmega6Q5R00Box.hok561
#print axioms LibAOmega6Q5R00Box.hok563
#print axioms LibAOmega6Q5R00Box.hok565
#print axioms LibAOmega6Q5R00Box.hok567
#print axioms LibAOmega6Q5R00Box.hok569
#print axioms LibAOmega6Q5R00Box.hok571
#print axioms LibAOmega6Q5R00Box.hok573
#print axioms LibAOmega6Q5R00Box.hok575
#print axioms LibAOmega6Q5R00Box.hok577
#print axioms LibAOmega6Q5R00Box.hok579
#print axioms LibAOmega6Q5R00Box.hok581
#print axioms LibAOmega6Q5R00Box.hok583
#print axioms LibAOmega6Q5R00Box.hok585
#print axioms LibAOmega6Q5R00Box.hok587
#print axioms LibAOmega6Q5R00Box.hok589
#print axioms LibAOmega6Q5R00Box.hok592
#print axioms LibAOmega6Q5R00Box.hok595
#print axioms LibAOmega6Q5R00Box.hok597
#print axioms LibAOmega6Q5R00Box.hok599
#print axioms LibAOmega6Q5R00Box.hok602
#print axioms LibAOmega6Q5R00Box.hok604
#print axioms LibAOmega6Q5R00Box.hok606
#print axioms LibAOmega6Q5R00Box.hok608
#print axioms LibAOmega6Q5R00Box.hok610
#print axioms LibAOmega6Q5R00Box.hok612
#print axioms LibAOmega6Q5R00Box.hok614
#print axioms LibAOmega6Q5R00Box.hok617
#print axioms LibAOmega6Q5R00Box.hok619
#print axioms LibAOmega6Q5R00Box.hok622
#print axioms LibAOmega6Q5R00Box.hok624
#print axioms LibAOmega6Q5R00Box.hok626
#print axioms LibAOmega6Q5R00Box.hok629
#print axioms LibAOmega6Q5R00Box.hok632
#print axioms LibAOmega6Q5R00Box.hok636
#print axioms LibAOmega6Q5R00Box.hok637
#print axioms LibAOmega6Q5R00Box.hok638
#print axioms LibAOmega6Q5R00Box.hok639
#print axioms LibAOmega6Q5R00Box.hok641
#print axioms LibAOmega6Q5R00Box.hok643
#print axioms LibAOmega6Q5R00Box.hok645
#print axioms LibAOmega6Q5R00Box.hok648
#print axioms LibAOmega6Q5R00Box.hok651
#print axioms LibAOmega6Q5R00Box.hok654
#print axioms LibAOmega6Q5R00Box.hok658
#print axioms LibAOmega6Q5R00Box.hok659
#print axioms LibAOmega6Q5R00Box.hok660
#print axioms LibAOmega6Q5R00Box.hok661
#print axioms LibAOmega6Q5R00Box.hok663
#print axioms LibAOmega6Q5R00Box.hok665
#print axioms LibAOmega6Q5R00Box.hok668
#print axioms LibAOmega6Q5R00Box.hok671
#print axioms LibAOmega6Q5R00Box.hok675
#print axioms LibAOmega6Q5R00Box.hok676
#print axioms LibAOmega6Q5R00Box.hok677
#print axioms LibAOmega6Q5R00Box.hok678
#print axioms LibAOmega6Q5R00Box.hok679
#print axioms LibAOmega6Q5R00Box.hok680
#print axioms LibAOmega6Q5R00Box.hok635
#print axioms LibAOmega6Q5R00Box.hok634
#print axioms LibAOmega6Q5R00Box.hok633
#print axioms LibAOmega6Q5R00Box.hok631
#print axioms LibAOmega6Q5R00Box.hok630
#print axioms LibAOmega6Q5R00Box.hok628
#print axioms LibAOmega6Q5R00Box.hok627
#print axioms LibAOmega6Q5R00Box.hok625
#print axioms LibAOmega6Q5R00Box.hok623
#print axioms LibAOmega6Q5R00Box.hok621
#print axioms LibAOmega6Q5R00Box.hok657
#print axioms LibAOmega6Q5R00Box.hok656
#print axioms LibAOmega6Q5R00Box.hok655
#print axioms LibAOmega6Q5R00Box.hok653
#print axioms LibAOmega6Q5R00Box.hok652
#print axioms LibAOmega6Q5R00Box.hok650
#print axioms LibAOmega6Q5R00Box.hok649
#print axioms LibAOmega6Q5R00Box.hok647
#print axioms LibAOmega6Q5R00Box.hok674
#print axioms LibAOmega6Q5R00Box.hok673
#print axioms LibAOmega6Q5R00Box.hok672
#print axioms LibAOmega6Q5R00Box.hok670
#print axioms LibAOmega6Q5R00Box.hok669
#print axioms LibAOmega6Q5R00Box.hok667
#print axioms LibAOmega6Q5R00Box.hok666
#print axioms LibAOmega6Q5R00Box.hok664
#print axioms LibAOmega6Q5R00Box.hok662
#print axioms LibAOmega6Q5R00Box.hok646
#print axioms LibAOmega6Q5R00Box.hok644
#print axioms LibAOmega6Q5R00Box.hok642
#print axioms LibAOmega6Q5R00Box.hok640
#print axioms LibAOmega6Q5R00Box.hok620
#print axioms LibAOmega6Q5R00Box.hok618
#print axioms LibAOmega6Q5R00Box.hok616
#print axioms LibAOmega6Q5R00Box.hok615
#print axioms LibAOmega6Q5R00Box.hok613
#print axioms LibAOmega6Q5R00Box.hok611
#print axioms LibAOmega6Q5R00Box.hok609
#print axioms LibAOmega6Q5R00Box.hok607
#print axioms LibAOmega6Q5R00Box.hok605
#print axioms LibAOmega6Q5R00Box.hok603
#print axioms LibAOmega6Q5R00Box.hok601
#print axioms LibAOmega6Q5R00Box.hok600
#print axioms LibAOmega6Q5R00Box.hok598
#print axioms LibAOmega6Q5R00Box.hok596
#print axioms LibAOmega6Q5R00Box.hok594
#print axioms LibAOmega6Q5R00Box.hok593
#print axioms LibAOmega6Q5R00Box.hok591
#print axioms LibAOmega6Q5R00Box.hok590
#print axioms LibAOmega6Q5R00Box.hok588
#print axioms LibAOmega6Q5R00Box.hok586
#print axioms LibAOmega6Q5R00Box.hok584
#print axioms LibAOmega6Q5R00Box.hok582
#print axioms LibAOmega6Q5R00Box.hok580
#print axioms LibAOmega6Q5R00Box.hok578
#print axioms LibAOmega6Q5R00Box.hok576
#print axioms LibAOmega6Q5R00Box.hok574
#print axioms LibAOmega6Q5R00Box.hok572
#print axioms LibAOmega6Q5R00Box.hok570
#print axioms LibAOmega6Q5R00Box.hok568
#print axioms LibAOmega6Q5R00Box.hok566
#print axioms LibAOmega6Q5R00Box.hok564
#print axioms LibAOmega6Q5R00Box.hok562
#print axioms LibAOmega6Q5R00Box.hok560
#print axioms LibAOmega6Q5R00Box.hok558
#print axioms LibAOmega6Q5R00Box.hok556
#print axioms LibAOmega6Q5R00Box.hok554
#print axioms LibAOmega6Q5R00Box.hok552
#print axioms LibAOmega6Q5R00Box.hok550
#print axioms LibAOmega6Q5R00Box.hok548
#print axioms LibAOmega6Q5R00Box.hok546
#print axioms LibAOmega6Q5R00Box.hok544
#print axioms LibAOmega6Q5R00Box.hok542
#print axioms LibAOmega6Q5R00Box.hok540
#print axioms LibAOmega6Q5R00Box.hok538
#print axioms LibAOmega6Q5R00Box.hok536
#print axioms LibAOmega6Q5R00Box.hok534
#print axioms LibAOmega6Q5R00Box.hok532
#print axioms LibAOmega6Q5R00Box.hok530
#print axioms LibAOmega6Q5R00Box.hok528
#print axioms LibAOmega6Q5R00Box.hok526
#print axioms LibAOmega6Q5R00Box.hok524
#print axioms LibAOmega6Q5R00Box.hok522
#print axioms LibAOmega6Q5R00Box.hok520
#print axioms LibAOmega6Q5R00Box.hok518
#print axioms LibAOmega6Q5R00Box.hok516
#print axioms LibAOmega6Q5R00Box.hok514
#print axioms LibAOmega6Q5R00Box.hok512
#print axioms LibAOmega6Q5R00Box.hok510
#print axioms LibAOmega6Q5R00Box.hok508
#print axioms LibAOmega6Q5R00Box.hok506
#print axioms LibAOmega6Q5R00Box.hok504
#print axioms LibAOmega6Q5R00Box.hok502
#print axioms LibAOmega6Q5R00Box.hok500
#print axioms LibAOmega6Q5R00Box.hok498
#print axioms LibAOmega6Q5R00Box.hok496
#print axioms LibAOmega6Q5R00Box.hok494
#print axioms LibAOmega6Q5R00Box.hok492
#print axioms LibAOmega6Q5R00Box.hok490
#print axioms LibAOmega6Q5R00Box.hok488
#print axioms LibAOmega6Q5R00Box.hok486
#print axioms LibAOmega6Q5R00Box.hok484
#print axioms LibAOmega6Q5R00Box.hok482
#print axioms LibAOmega6Q5R00Box.hok480
#print axioms LibAOmega6Q5R00Box.hok478
#print axioms LibAOmega6Q5R00Box.hok476
#print axioms LibAOmega6Q5R00Box.hok474
#print axioms LibAOmega6Q5R00Box.hok472
#print axioms LibAOmega6Q5R00Box.hok470
#print axioms LibAOmega6Q5R00Box.hok468
#print axioms LibAOmega6Q5R00Box.hok466
#print axioms LibAOmega6Q5R00Box.hok464
#print axioms LibAOmega6Q5R00Box.hok462
#print axioms LibAOmega6Q5R00Box.hok460
#print axioms LibAOmega6Q5R00Box.hok458
#print axioms LibAOmega6Q5R00Box.hok456
#print axioms LibAOmega6Q5R00Box.hok454
#print axioms LibAOmega6Q5R00Box.hok452
#print axioms LibAOmega6Q5R00Box.hok450
#print axioms LibAOmega6Q5R00Box.hok448
#print axioms LibAOmega6Q5R00Box.hok446
#print axioms LibAOmega6Q5R00Box.hok444
#print axioms LibAOmega6Q5R00Box.hok442
#print axioms LibAOmega6Q5R00Box.hok440
#print axioms LibAOmega6Q5R00Box.hok438
#print axioms LibAOmega6Q5R00Box.hok436
#print axioms LibAOmega6Q5R00Box.hok434
#print axioms LibAOmega6Q5R00Box.hok432
#print axioms LibAOmega6Q5R00Box.hok430
#print axioms LibAOmega6Q5R00Box.hok428
#print axioms LibAOmega6Q5R00Box.hok426
#print axioms LibAOmega6Q5R00Box.hok424
#print axioms LibAOmega6Q5R00Box.hok422
#print axioms LibAOmega6Q5R00Box.hok420
#print axioms LibAOmega6Q5R00Box.hok418
#print axioms LibAOmega6Q5R00Box.hok416
#print axioms LibAOmega6Q5R00Box.hok414
#print axioms LibAOmega6Q5R00Box.hok412
#print axioms LibAOmega6Q5R00Box.hok410
#print axioms LibAOmega6Q5R00Box.hok408
#print axioms LibAOmega6Q5R00Box.hok406
#print axioms LibAOmega6Q5R00Box.hok404
#print axioms LibAOmega6Q5R00Box.hok402
#print axioms LibAOmega6Q5R00Box.hok400
#print axioms LibAOmega6Q5R00Box.hok398
#print axioms LibAOmega6Q5R00Box.hok396
#print axioms LibAOmega6Q5R00Box.hok394
#print axioms LibAOmega6Q5R00Box.hok392
#print axioms LibAOmega6Q5R00Box.hok390
#print axioms LibAOmega6Q5R00Box.hok388
#print axioms LibAOmega6Q5R00Box.hok386
#print axioms LibAOmega6Q5R00Box.hok384
#print axioms LibAOmega6Q5R00Box.hok382
#print axioms LibAOmega6Q5R00Box.hok380
#print axioms LibAOmega6Q5R00Box.hok378
#print axioms LibAOmega6Q5R00Box.hok376
#print axioms LibAOmega6Q5R00Box.hok374
#print axioms LibAOmega6Q5R00Box.hok372
#print axioms LibAOmega6Q5R00Box.hok370
#print axioms LibAOmega6Q5R00Box.hok368
#print axioms LibAOmega6Q5R00Box.hok366
#print axioms LibAOmega6Q5R00Box.hok364
#print axioms LibAOmega6Q5R00Box.hok362
#print axioms LibAOmega6Q5R00Box.hok360
#print axioms LibAOmega6Q5R00Box.hok358
#print axioms LibAOmega6Q5R00Box.hok356
#print axioms LibAOmega6Q5R00Box.hok354
#print axioms LibAOmega6Q5R00Box.hok352
#print axioms LibAOmega6Q5R00Box.hok350
#print axioms LibAOmega6Q5R00Box.hok348
#print axioms LibAOmega6Q5R00Box.hok346
#print axioms LibAOmega6Q5R00Box.hok344
#print axioms LibAOmega6Q5R00Box.hok342
#print axioms LibAOmega6Q5R00Box.hok340
#print axioms LibAOmega6Q5R00Box.hok338
#print axioms LibAOmega6Q5R00Box.hok336
#print axioms LibAOmega6Q5R00Box.hok334
#print axioms LibAOmega6Q5R00Box.hok332
#print axioms LibAOmega6Q5R00Box.hok330
#print axioms LibAOmega6Q5R00Box.hok328
#print axioms LibAOmega6Q5R00Box.hok326
#print axioms LibAOmega6Q5R00Box.hok324
#print axioms LibAOmega6Q5R00Box.hok322
#print axioms LibAOmega6Q5R00Box.hok320
#print axioms LibAOmega6Q5R00Box.hok318
#print axioms LibAOmega6Q5R00Box.hok316
#print axioms LibAOmega6Q5R00Box.hok314
#print axioms LibAOmega6Q5R00Box.hok312
#print axioms LibAOmega6Q5R00Box.hok310
#print axioms LibAOmega6Q5R00Box.hok308
#print axioms LibAOmega6Q5R00Box.hok306
#print axioms LibAOmega6Q5R00Box.hok304
#print axioms LibAOmega6Q5R00Box.hok302
#print axioms LibAOmega6Q5R00Box.hok300
#print axioms LibAOmega6Q5R00Box.hok298
#print axioms LibAOmega6Q5R00Box.hok296
#print axioms LibAOmega6Q5R00Box.hok294
#print axioms LibAOmega6Q5R00Box.hok292
#print axioms LibAOmega6Q5R00Box.hok290
#print axioms LibAOmega6Q5R00Box.hok288
#print axioms LibAOmega6Q5R00Box.hok286
#print axioms LibAOmega6Q5R00Box.hok284
#print axioms LibAOmega6Q5R00Box.hok282
#print axioms LibAOmega6Q5R00Box.hok280
#print axioms LibAOmega6Q5R00Box.hok278
#print axioms LibAOmega6Q5R00Box.hok276
#print axioms LibAOmega6Q5R00Box.hok274
#print axioms LibAOmega6Q5R00Box.hok272
#print axioms LibAOmega6Q5R00Box.hok270
#print axioms LibAOmega6Q5R00Box.hok268
#print axioms LibAOmega6Q5R00Box.hok266
#print axioms LibAOmega6Q5R00Box.hok264
#print axioms LibAOmega6Q5R00Box.hok262
#print axioms LibAOmega6Q5R00Box.hok260
#print axioms LibAOmega6Q5R00Box.hok258
#print axioms LibAOmega6Q5R00Box.hok256
#print axioms LibAOmega6Q5R00Box.hok254
#print axioms LibAOmega6Q5R00Box.hok252
#print axioms LibAOmega6Q5R00Box.hok250
#print axioms LibAOmega6Q5R00Box.hok248
#print axioms LibAOmega6Q5R00Box.hok246
#print axioms LibAOmega6Q5R00Box.hok244
#print axioms LibAOmega6Q5R00Box.hok242
#print axioms LibAOmega6Q5R00Box.hok240
#print axioms LibAOmega6Q5R00Box.hok238
#print axioms LibAOmega6Q5R00Box.hok236
#print axioms LibAOmega6Q5R00Box.hok234
#print axioms LibAOmega6Q5R00Box.hok232
#print axioms LibAOmega6Q5R00Box.hok230
#print axioms LibAOmega6Q5R00Box.hok228
#print axioms LibAOmega6Q5R00Box.hok226
#print axioms LibAOmega6Q5R00Box.hok224
#print axioms LibAOmega6Q5R00Box.hok222
#print axioms LibAOmega6Q5R00Box.hok220
#print axioms LibAOmega6Q5R00Box.hok218
#print axioms LibAOmega6Q5R00Box.hok216
#print axioms LibAOmega6Q5R00Box.hok214
#print axioms LibAOmega6Q5R00Box.hok212
#print axioms LibAOmega6Q5R00Box.hok210
#print axioms LibAOmega6Q5R00Box.hok208
#print axioms LibAOmega6Q5R00Box.hok206
#print axioms LibAOmega6Q5R00Box.hok204
#print axioms LibAOmega6Q5R00Box.hok202
#print axioms LibAOmega6Q5R00Box.hok200
#print axioms LibAOmega6Q5R00Box.hok198
#print axioms LibAOmega6Q5R00Box.hok196
#print axioms LibAOmega6Q5R00Box.hok194
#print axioms LibAOmega6Q5R00Box.hok192
#print axioms LibAOmega6Q5R00Box.hok190
#print axioms LibAOmega6Q5R00Box.hok188
#print axioms LibAOmega6Q5R00Box.hok186
#print axioms LibAOmega6Q5R00Box.hok184
#print axioms LibAOmega6Q5R00Box.hok182
#print axioms LibAOmega6Q5R00Box.hok180
#print axioms LibAOmega6Q5R00Box.hok178
#print axioms LibAOmega6Q5R00Box.hok176
#print axioms LibAOmega6Q5R00Box.hok174
#print axioms LibAOmega6Q5R00Box.hok172
#print axioms LibAOmega6Q5R00Box.hok170
#print axioms LibAOmega6Q5R00Box.hok168
#print axioms LibAOmega6Q5R00Box.hok166
#print axioms LibAOmega6Q5R00Box.hok164
#print axioms LibAOmega6Q5R00Box.hok162
#print axioms LibAOmega6Q5R00Box.hok160
#print axioms LibAOmega6Q5R00Box.hok158
#print axioms LibAOmega6Q5R00Box.hok156
#print axioms LibAOmega6Q5R00Box.hok154
#print axioms LibAOmega6Q5R00Box.hok152
#print axioms LibAOmega6Q5R00Box.hok150
#print axioms LibAOmega6Q5R00Box.hok148
#print axioms LibAOmega6Q5R00Box.hok146
#print axioms LibAOmega6Q5R00Box.hok144
#print axioms LibAOmega6Q5R00Box.hok142
#print axioms LibAOmega6Q5R00Box.hok140
#print axioms LibAOmega6Q5R00Box.hok138
#print axioms LibAOmega6Q5R00Box.hok136
#print axioms LibAOmega6Q5R00Box.hok134
#print axioms LibAOmega6Q5R00Box.hok132
#print axioms LibAOmega6Q5R00Box.hok130
#print axioms LibAOmega6Q5R00Box.hok128
#print axioms LibAOmega6Q5R00Box.hok126
#print axioms LibAOmega6Q5R00Box.hok124
#print axioms LibAOmega6Q5R00Box.hok122
#print axioms LibAOmega6Q5R00Box.hok120
#print axioms LibAOmega6Q5R00Box.hok118
#print axioms LibAOmega6Q5R00Box.hok116
#print axioms LibAOmega6Q5R00Box.hok114
#print axioms LibAOmega6Q5R00Box.hok112
#print axioms LibAOmega6Q5R00Box.hok110
#print axioms LibAOmega6Q5R00Box.hok108
#print axioms LibAOmega6Q5R00Box.hok106
#print axioms LibAOmega6Q5R00Box.hok104
#print axioms LibAOmega6Q5R00Box.hok102
#print axioms LibAOmega6Q5R00Box.hok100
#print axioms LibAOmega6Q5R00Box.hok98
#print axioms LibAOmega6Q5R00Box.hok96
#print axioms LibAOmega6Q5R00Box.hok94
#print axioms LibAOmega6Q5R00Box.hok92
#print axioms LibAOmega6Q5R00Box.hok90
#print axioms LibAOmega6Q5R00Box.hok88
#print axioms LibAOmega6Q5R00Box.hok86
#print axioms LibAOmega6Q5R00Box.hok84
#print axioms LibAOmega6Q5R00Box.hok82
#print axioms LibAOmega6Q5R00Box.hok80
#print axioms LibAOmega6Q5R00Box.hok78
#print axioms LibAOmega6Q5R00Box.hok76
#print axioms LibAOmega6Q5R00Box.hok74
#print axioms LibAOmega6Q5R00Box.hok72
#print axioms LibAOmega6Q5R00Box.hok70
#print axioms LibAOmega6Q5R00Box.hok68
#print axioms LibAOmega6Q5R00Box.hok66
#print axioms LibAOmega6Q5R00Box.hok64
#print axioms LibAOmega6Q5R00Box.hok62
#print axioms LibAOmega6Q5R00Box.hok60
#print axioms LibAOmega6Q5R00Box.hok58
#print axioms LibAOmega6Q5R00Box.hok56
#print axioms LibAOmega6Q5R00Box.hok54
#print axioms LibAOmega6Q5R00Box.hok52
#print axioms LibAOmega6Q5R00Box.hok50
#print axioms LibAOmega6Q5R00Box.hok48
#print axioms LibAOmega6Q5R00Box.hok46
#print axioms LibAOmega6Q5R00Box.hok44
#print axioms LibAOmega6Q5R00Box.hok42
#print axioms LibAOmega6Q5R00Box.hok40
#print axioms LibAOmega6Q5R00Box.hok38
#print axioms LibAOmega6Q5R00Box.hok36
#print axioms LibAOmega6Q5R00Box.hok34
#print axioms LibAOmega6Q5R00Box.hok32
#print axioms LibAOmega6Q5R00Box.hok30
#print axioms LibAOmega6Q5R00Box.hok28
#print axioms LibAOmega6Q5R00Box.hok26
#print axioms LibAOmega6Q5R00Box.hok24
#print axioms LibAOmega6Q5R00Box.hok22
#print axioms LibAOmega6Q5R00Box.hok20
#print axioms LibAOmega6Q5R00Box.hok18
#print axioms LibAOmega6Q5R00Box.hok16
#print axioms LibAOmega6Q5R00Box.hok14
#print axioms LibAOmega6Q5R00Box.hok12
#print axioms LibAOmega6Q5R00Box.hok10
#print axioms LibAOmega6Q5R00Box.hok8
#print axioms LibAOmega6Q5R00Box.hok6
#print axioms LibAOmega6Q5R00Box.hok4
#print axioms LibAOmega6Q5R00Box.hok2
#print axioms LibAOmega6Q5R00Box.hok0
