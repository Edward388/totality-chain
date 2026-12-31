/-
  lib/AOmega6Q5R62Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R62 above the chunks (115 inner nodes, 0 holes, 115 chunks in 9 modules, 122460 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R62C00
import lib.AOmega6Q5R62C01
import lib.AOmega6Q5R62C02
import lib.AOmega6Q5R62C03
import lib.AOmega6Q5R62C04
import lib.AOmega6Q5R62C05
import lib.AOmega6Q5R62C06
import lib.AOmega6Q5R62C07
import lib.AOmega6Q5R62C08

set_option maxRecDepth 100000

namespace LibAOmega6Q5R62Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R62C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨83, (some 87), 1, none⟩, ⟨84, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R62C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R62C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨84, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R62C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R62C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨89, (some 95), 1, none⟩, ⟨84, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R62C00.ok5

def hc7 : HCert := HCert.base LibAOmega6Q5R62C00.c7
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨84, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q5R62C00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q5R62C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨97, (some 99), 1, none⟩, ⟨84, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R62C00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q5R62C00.c11
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨84, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5R62C00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5R62C00.c13
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨101, (some 101), 1, none⟩, ⟨84, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5R62C00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q5R62C00.c15
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨84, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q5R62C00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q5R62C00.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨103, (some 105), 1, none⟩, ⟨84, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R62C00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q5R62C00.c19
theorem hok19 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨84, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q5R62C00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q5R62C00.c21
theorem hok21 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨107, (some 107), 1, none⟩, ⟨84, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q5R62C00.ok21

def hc23 : HCert := HCert.base LibAOmega6Q5R62C00.c23
theorem hok23 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨84, none, 1, none⟩] hc23 = true := base_okH LibAOmega6Q5R62C00.ok23

def hc25 : HCert := HCert.base LibAOmega6Q5R62C00.c25
theorem hok25 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨109, (some 111), 1, none⟩, ⟨84, none, 1, none⟩] hc25 = true := base_okH LibAOmega6Q5R62C00.ok25

def hc27 : HCert := HCert.base LibAOmega6Q5R62C00.c27
theorem hok27 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨84, none, 1, none⟩] hc27 = true := base_okH LibAOmega6Q5R62C00.ok27

def hc29 : HCert := HCert.base LibAOmega6Q5R62C00.c29
theorem hok29 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨113, (some 125), 1, none⟩, ⟨84, none, 1, none⟩] hc29 = true := base_okH LibAOmega6Q5R62C00.ok29

def hc33 : HCert := HCert.base LibAOmega6Q5R62C00.c33
theorem hok33 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨127, (some 129), 1, none⟩] hc33 = true := base_okH LibAOmega6Q5R62C00.ok33

def hc35 : HCert := HCert.base LibAOmega6Q5R62C00.c35
theorem hok35 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨130, none, 1, none⟩] hc35 = true := base_okH LibAOmega6Q5R62C00.ok35

def hc37 : HCert := HCert.base LibAOmega6Q5R62C00.c37
theorem hok37 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, (some 1)⟩, ⟨82, (some 82), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨130, none, 1, none⟩] hc37 = true := base_okH LibAOmega6Q5R62C00.ok37

def hc39 : HCert := HCert.base LibAOmega6Q5R62C00.c39
theorem hok39 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 1, (some 1)⟩, ⟨126, (some 126), 1, none⟩, ⟨130, none, 1, none⟩] hc39 = true := base_okH LibAOmega6Q5R62C00.ok39

def hc41 : HCert := HCert.base LibAOmega6Q5R62C00.c41
theorem hok41 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 1, (some 1)⟩, ⟨130, none, 1, none⟩] hc41 = true := base_okH LibAOmega6Q5R62C00.ok41

def hc43 : HCert := HCert.base LibAOmega6Q5R62C00.c43
theorem hok43 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] hc43 = true := base_okH LibAOmega6Q5R62C00.ok43

def hc45 : HCert := HCert.base LibAOmega6Q5R62C00.c45
theorem hok45 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] hc45 = true := base_okH LibAOmega6Q5R62C00.ok45

def hc47 : HCert := HCert.base LibAOmega6Q5R62C00.c47
theorem hok47 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] hc47 = true := base_okH LibAOmega6Q5R62C00.ok47

def hc49 : HCert := HCert.base LibAOmega6Q5R62C00.c49
theorem hok49 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] hc49 = true := base_okH LibAOmega6Q5R62C00.ok49

def hc51 : HCert := HCert.base LibAOmega6Q5R62C00.c51
theorem hok51 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, (some 3)⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] hc51 = true := base_okH LibAOmega6Q5R62C00.ok51

def hc53 : HCert := HCert.base LibAOmega6Q5R62C00.c53
theorem hok53 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 2, (some 2)⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] hc53 = true := base_okH LibAOmega6Q5R62C00.ok53

def hc55 : HCert := HCert.base LibAOmega6Q5R62C00.c55
theorem hok55 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 3, (some 3)⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] hc55 = true := base_okH LibAOmega6Q5R62C00.ok55

def hc57 : HCert := HCert.base LibAOmega6Q5R62C00.c57
theorem hok57 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 2, (some 2)⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] hc57 = true := base_okH LibAOmega6Q5R62C00.ok57

def hc59 : HCert := HCert.base LibAOmega6Q5R62C00.c59
theorem hok59 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 3, (some 3)⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] hc59 = true := base_okH LibAOmega6Q5R62C00.ok59

def hc61 : HCert := HCert.base LibAOmega6Q5R62C00.c61
theorem hok61 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 2, (some 2)⟩, ⟨130, none, 1, none⟩] hc61 = true := base_okH LibAOmega6Q5R62C00.ok61

def hc63 : HCert := HCert.base LibAOmega6Q5R62C00.c63
theorem hok63 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 3, (some 3)⟩, ⟨130, none, 1, none⟩] hc63 = true := base_okH LibAOmega6Q5R62C00.ok63

def hc65 : HCert := HCert.base LibAOmega6Q5R62C00.c65
theorem hok65 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] hc65 = true := base_okH LibAOmega6Q5R62C00.ok65

def hc67 : HCert := HCert.base LibAOmega6Q5R62C00.c67
theorem hok67 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] hc67 = true := base_okH LibAOmega6Q5R62C00.ok67

def hc69 : HCert := HCert.base LibAOmega6Q5R62C00.c69
theorem hok69 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, (some 4)⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] hc69 = true := base_okH LibAOmega6Q5R62C00.ok69

def hc71 : HCert := HCert.base LibAOmega6Q5R62C00.c71
theorem hok71 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 4, (some 4)⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] hc71 = true := base_okH LibAOmega6Q5R62C00.ok71

def hc73 : HCert := HCert.base LibAOmega6Q5R62C00.c73
theorem hok73 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 5, (some 5)⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] hc73 = true := base_okH LibAOmega6Q5R62C00.ok73

def hc76 : HCert := HCert.base LibAOmega6Q5R62C01.c76
theorem hok76 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] hc76 = true := base_okH LibAOmega6Q5R62C01.ok76

def hc78 : HCert := HCert.base LibAOmega6Q5R62C01.c78
theorem hok78 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 5, (some 5)⟩, ⟨130, none, 1, none⟩] hc78 = true := base_okH LibAOmega6Q5R62C01.ok78

def hc80 : HCert := HCert.base LibAOmega6Q5R62C01.c80
theorem hok80 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc80 = true := base_okH LibAOmega6Q5R62C01.ok80

def hc82 : HCert := HCert.base LibAOmega6Q5R62C01.c82
theorem hok82 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc82 = true := base_okH LibAOmega6Q5R62C01.ok82

def hc84 : HCert := HCert.base LibAOmega6Q5R62C01.c84
theorem hok84 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc84 = true := base_okH LibAOmega6Q5R62C01.ok84

def hc86 : HCert := HCert.base LibAOmega6Q5R62C01.c86
theorem hok86 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc86 = true := base_okH LibAOmega6Q5R62C01.ok86

def hc88 : HCert := HCert.base LibAOmega6Q5R62C01.c88
theorem hok88 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc88 = true := base_okH LibAOmega6Q5R62C01.ok88

def hc90 : HCert := HCert.base LibAOmega6Q5R62C01.c90
theorem hok90 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 6, (some 6)⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc90 = true := base_okH LibAOmega6Q5R62C01.ok90

def hc92 : HCert := HCert.base LibAOmega6Q5R62C01.c92
theorem hok92 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 7, (some 7)⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc92 = true := base_okH LibAOmega6Q5R62C01.ok92

def hc94 : HCert := HCert.base LibAOmega6Q5R62C01.c94
theorem hok94 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, (some 6)⟩, ⟨130, none, 1, none⟩] hc94 = true := base_okH LibAOmega6Q5R62C01.ok94

def hc96 : HCert := HCert.base LibAOmega6Q5R62C01.c96
theorem hok96 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 7, (some 7)⟩, ⟨130, none, 1, none⟩] hc96 = true := base_okH LibAOmega6Q5R62C01.ok96

def hc98 : HCert := HCert.base LibAOmega6Q5R62C01.c98
theorem hok98 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨130, (some 261), 1, none⟩] hc98 = true := base_okH LibAOmega6Q5R62C01.ok98

def hc100 : HCert := HCert.base LibAOmega6Q5R62C01.c100
theorem hok100 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨262, (some 525), 1, none⟩] hc100 = true := base_okH LibAOmega6Q5R62C01.ok100

def hc102 : HCert := HCert.base LibAOmega6Q5R62C01.c102
theorem hok102 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨526, (some 539), 1, none⟩] hc102 = true := base_okH LibAOmega6Q5R62C01.ok102

def hc104 : HCert := HCert.base LibAOmega6Q5R62C01.c104
theorem hok104 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨540, (some 1081), 1, none⟩] hc104 = true := base_okH LibAOmega6Q5R62C01.ok104

def hc106 : HCert := HCert.base LibAOmega6Q5R62C01.c106
theorem hok106 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨1082, (some 1085), 1, none⟩] hc106 = true := base_okH LibAOmega6Q5R62C01.ok106

def hc108 : HCert := HCert.base LibAOmega6Q5R62C01.c108
theorem hok108 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨1086, (some 2173), 1, none⟩] hc108 = true := base_okH LibAOmega6Q5R62C01.ok108

def hc110 : HCert := HCert.base LibAOmega6Q5R62C01.c110
theorem hok110 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨2174, (some 2177), 1, none⟩] hc110 = true := base_okH LibAOmega6Q5R62C01.ok110

def hc112 : HCert := HCert.base LibAOmega6Q5R62C01.c112
theorem hok112 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨2178, (some 4357), 1, none⟩] hc112 = true := base_okH LibAOmega6Q5R62C01.ok112

def hc114 : HCert := HCert.base LibAOmega6Q5R62C01.c114
theorem hok114 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨4358, (some 4361), 1, none⟩] hc114 = true := base_okH LibAOmega6Q5R62C01.ok114

def hc116 : HCert := HCert.base LibAOmega6Q5R62C01.c116
theorem hok116 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨4362, (some 8725), 1, none⟩] hc116 = true := base_okH LibAOmega6Q5R62C01.ok116

def hc118 : HCert := HCert.base LibAOmega6Q5R62C01.c118
theorem hok118 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨8726, (some 8729), 1, none⟩] hc118 = true := base_okH LibAOmega6Q5R62C01.ok118

def hc122 : HCert := HCert.base LibAOmega6Q5R62C02.c122
theorem hok122 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨8730, (some 13089), 1, none⟩] hc122 = true := base_okH LibAOmega6Q5R62C02.ok122

def hc123 : HCert := HCert.base LibAOmega6Q5R62C03.c123
theorem hok123 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨13090, (some 17448), 1, none⟩] hc123 = true := base_okH LibAOmega6Q5R62C03.ok123

def hc124 : HCert := HCert.base LibAOmega6Q5R62C03.c124
theorem hok124 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨17449, (some 17461), 1, none⟩] hc124 = true := base_okH LibAOmega6Q5R62C03.ok124

def hc125 : HCert := HCert.base LibAOmega6Q5R62C03.c125
theorem hok125 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨17462, none, 1, none⟩] hc125 = true := base_okH LibAOmega6Q5R62C03.ok125

def hc127 : HCert := HCert.base LibAOmega6Q5R62C03.c127
theorem hok127 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 5, (some 5)⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] hc127 = true := base_okH LibAOmega6Q5R62C03.ok127

def hc130 : HCert := HCert.base LibAOmega6Q5R62C03.c130
theorem hok130 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] hc130 = true := base_okH LibAOmega6Q5R62C03.ok130

def hc132 : HCert := HCert.base LibAOmega6Q5R62C03.c132
theorem hok132 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] hc132 = true := base_okH LibAOmega6Q5R62C03.ok132

def hc134 : HCert := HCert.base LibAOmega6Q5R62C03.c134
theorem hok134 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] hc134 = true := base_okH LibAOmega6Q5R62C03.ok134

def hc136 : HCert := HCert.base LibAOmega6Q5R62C03.c136
theorem hok136 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] hc136 = true := base_okH LibAOmega6Q5R62C03.ok136

def hc138 : HCert := HCert.base LibAOmega6Q5R62C03.c138
theorem hok138 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] hc138 = true := base_okH LibAOmega6Q5R62C03.ok138

def hc140 : HCert := HCert.base LibAOmega6Q5R62C03.c140
theorem hok140 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 6, (some 6)⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] hc140 = true := base_okH LibAOmega6Q5R62C03.ok140

def hc142 : HCert := HCert.base LibAOmega6Q5R62C03.c142
theorem hok142 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 7, (some 7)⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] hc142 = true := base_okH LibAOmega6Q5R62C03.ok142

def hc144 : HCert := HCert.base LibAOmega6Q5R62C03.c144
theorem hok144 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 6, (some 6)⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] hc144 = true := base_okH LibAOmega6Q5R62C03.ok144

def hc146 : HCert := HCert.base LibAOmega6Q5R62C03.c146
theorem hok146 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 7, (some 7)⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] hc146 = true := base_okH LibAOmega6Q5R62C03.ok146

def hc148 : HCert := HCert.base LibAOmega6Q5R62C03.c148
theorem hok148 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, (some 261), 1, none⟩] hc148 = true := base_okH LibAOmega6Q5R62C03.ok148

def hc150 : HCert := HCert.base LibAOmega6Q5R62C03.c150
theorem hok150 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨262, (some 525), 1, none⟩] hc150 = true := base_okH LibAOmega6Q5R62C03.ok150

def hc152 : HCert := HCert.base LibAOmega6Q5R62C03.c152
theorem hok152 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨526, (some 539), 1, none⟩] hc152 = true := base_okH LibAOmega6Q5R62C03.ok152

def hc154 : HCert := HCert.base LibAOmega6Q5R62C03.c154
theorem hok154 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨540, (some 1081), 1, none⟩] hc154 = true := base_okH LibAOmega6Q5R62C03.ok154

def hc156 : HCert := HCert.base LibAOmega6Q5R62C03.c156
theorem hok156 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨1082, (some 1085), 1, none⟩] hc156 = true := base_okH LibAOmega6Q5R62C03.ok156

def hc158 : HCert := HCert.base LibAOmega6Q5R62C03.c158
theorem hok158 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨1086, (some 2173), 1, none⟩] hc158 = true := base_okH LibAOmega6Q5R62C03.ok158

def hc160 : HCert := HCert.base LibAOmega6Q5R62C03.c160
theorem hok160 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨2174, (some 2177), 1, none⟩] hc160 = true := base_okH LibAOmega6Q5R62C03.ok160

def hc162 : HCert := HCert.base LibAOmega6Q5R62C03.c162
theorem hok162 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨2178, (some 4357), 1, none⟩] hc162 = true := base_okH LibAOmega6Q5R62C03.ok162

def hc164 : HCert := HCert.base LibAOmega6Q5R62C03.c164
theorem hok164 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨4358, (some 4361), 1, none⟩] hc164 = true := base_okH LibAOmega6Q5R62C03.ok164

def hc166 : HCert := HCert.base LibAOmega6Q5R62C03.c166
theorem hok166 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨4362, (some 8725), 1, none⟩] hc166 = true := base_okH LibAOmega6Q5R62C03.ok166

def hc168 : HCert := HCert.base LibAOmega6Q5R62C03.c168
theorem hok168 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨8726, (some 8729), 1, none⟩] hc168 = true := base_okH LibAOmega6Q5R62C03.ok168

def hc172 : HCert := HCert.base LibAOmega6Q5R62C04.c172
theorem hok172 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨8730, (some 13089), 1, none⟩] hc172 = true := base_okH LibAOmega6Q5R62C04.ok172

def hc173 : HCert := HCert.base LibAOmega6Q5R62C05.c173
theorem hok173 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨13090, (some 17448), 1, none⟩] hc173 = true := base_okH LibAOmega6Q5R62C05.ok173

def hc174 : HCert := HCert.base LibAOmega6Q5R62C05.c174
theorem hok174 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨17449, (some 17461), 1, none⟩] hc174 = true := base_okH LibAOmega6Q5R62C05.ok174

def hc175 : HCert := HCert.base LibAOmega6Q5R62C05.c175
theorem hok175 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨17462, none, 1, none⟩] hc175 = true := base_okH LibAOmega6Q5R62C05.ok175

def hc177 : HCert := HCert.base LibAOmega6Q5R62C05.c177
theorem hok177 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 5, (some 5)⟩, ⟨130, none, 1, none⟩] hc177 = true := base_okH LibAOmega6Q5R62C05.ok177

def hc179 : HCert := HCert.base LibAOmega6Q5R62C05.c179
theorem hok179 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc179 = true := base_okH LibAOmega6Q5R62C05.ok179

def hc181 : HCert := HCert.base LibAOmega6Q5R62C05.c181
theorem hok181 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc181 = true := base_okH LibAOmega6Q5R62C05.ok181

def hc183 : HCert := HCert.base LibAOmega6Q5R62C05.c183
theorem hok183 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc183 = true := base_okH LibAOmega6Q5R62C05.ok183

def hc185 : HCert := HCert.base LibAOmega6Q5R62C05.c185
theorem hok185 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc185 = true := base_okH LibAOmega6Q5R62C05.ok185

def hc187 : HCert := HCert.base LibAOmega6Q5R62C05.c187
theorem hok187 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc187 = true := base_okH LibAOmega6Q5R62C05.ok187

def hc189 : HCert := HCert.base LibAOmega6Q5R62C05.c189
theorem hok189 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 6, (some 6)⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc189 = true := base_okH LibAOmega6Q5R62C05.ok189

def hc191 : HCert := HCert.base LibAOmega6Q5R62C05.c191
theorem hok191 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 7, (some 7)⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc191 = true := base_okH LibAOmega6Q5R62C05.ok191

def hc193 : HCert := HCert.base LibAOmega6Q5R62C05.c193
theorem hok193 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 6, (some 6)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc193 = true := base_okH LibAOmega6Q5R62C05.ok193

def hc195 : HCert := HCert.base LibAOmega6Q5R62C05.c195
theorem hok195 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 7, (some 7)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc195 = true := base_okH LibAOmega6Q5R62C05.ok195

def hc197 : HCert := HCert.base LibAOmega6Q5R62C05.c197
theorem hok197 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 6, (some 6)⟩, ⟨130, none, 1, none⟩] hc197 = true := base_okH LibAOmega6Q5R62C05.ok197

def hc199 : HCert := HCert.base LibAOmega6Q5R62C05.c199
theorem hok199 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 7, (some 7)⟩, ⟨130, none, 1, none⟩] hc199 = true := base_okH LibAOmega6Q5R62C05.ok199

def hc201 : HCert := HCert.base LibAOmega6Q5R62C05.c201
theorem hok201 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨130, (some 261), 1, none⟩] hc201 = true := base_okH LibAOmega6Q5R62C05.ok201

def hc203 : HCert := HCert.base LibAOmega6Q5R62C05.c203
theorem hok203 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨262, (some 525), 1, none⟩] hc203 = true := base_okH LibAOmega6Q5R62C05.ok203

def hc205 : HCert := HCert.base LibAOmega6Q5R62C05.c205
theorem hok205 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨526, (some 539), 1, none⟩] hc205 = true := base_okH LibAOmega6Q5R62C05.ok205

def hc207 : HCert := HCert.base LibAOmega6Q5R62C05.c207
theorem hok207 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨540, (some 1081), 1, none⟩] hc207 = true := base_okH LibAOmega6Q5R62C05.ok207

def hc209 : HCert := HCert.base LibAOmega6Q5R62C05.c209
theorem hok209 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨1082, (some 1085), 1, none⟩] hc209 = true := base_okH LibAOmega6Q5R62C05.ok209

def hc211 : HCert := HCert.base LibAOmega6Q5R62C05.c211
theorem hok211 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨1086, (some 2173), 1, none⟩] hc211 = true := base_okH LibAOmega6Q5R62C05.ok211

def hc213 : HCert := HCert.base LibAOmega6Q5R62C05.c213
theorem hok213 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨2174, (some 2177), 1, none⟩] hc213 = true := base_okH LibAOmega6Q5R62C05.ok213

def hc215 : HCert := HCert.base LibAOmega6Q5R62C05.c215
theorem hok215 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨2178, (some 4357), 1, none⟩] hc215 = true := base_okH LibAOmega6Q5R62C05.ok215

def hc217 : HCert := HCert.base LibAOmega6Q5R62C05.c217
theorem hok217 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨4358, (some 4361), 1, none⟩] hc217 = true := base_okH LibAOmega6Q5R62C05.ok217

def hc219 : HCert := HCert.base LibAOmega6Q5R62C05.c219
theorem hok219 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨4362, (some 8725), 1, none⟩] hc219 = true := base_okH LibAOmega6Q5R62C05.ok219

def hc221 : HCert := HCert.base LibAOmega6Q5R62C05.c221
theorem hok221 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨8726, (some 8729), 1, none⟩] hc221 = true := base_okH LibAOmega6Q5R62C05.ok221

def hc225 : HCert := HCert.base LibAOmega6Q5R62C06.c225
theorem hok225 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨8730, (some 13089), 1, none⟩] hc225 = true := base_okH LibAOmega6Q5R62C06.ok225

def hc226 : HCert := HCert.base LibAOmega6Q5R62C07.c226
theorem hok226 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨13090, (some 17448), 1, none⟩] hc226 = true := base_okH LibAOmega6Q5R62C07.ok226

def hc227 : HCert := HCert.base LibAOmega6Q5R62C07.c227
theorem hok227 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨17449, (some 17461), 1, none⟩] hc227 = true := base_okH LibAOmega6Q5R62C07.ok227

def hc228 : HCert := HCert.base LibAOmega6Q5R62C07.c228
theorem hok228 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨17462, none, 1, none⟩] hc228 = true := base_okH LibAOmega6Q5R62C07.ok228

def hc229 : HCert := HCert.base LibAOmega6Q5R62C08.c229
theorem hok229 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨127, none, 1, none⟩, ⟨84, none, 1, none⟩] hc229 = true := base_okH LibAOmega6Q5R62C08.ok229

def hc121 : HCert := HCert.splitP 5 13089 hc122 hc123
theorem hok121 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨8730, (some 17448), 1, none⟩] hc121 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨8730, (some 17448), 1, none⟩] 5 13089 hc122 hc123 (by decide) hok122 hok123

def hc120 : HCert := HCert.splitP 5 17448 hc121 hc124
theorem hok120 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨8730, (some 17461), 1, none⟩] hc120 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨8730, (some 17461), 1, none⟩] 5 17448 hc121 hc124 (by decide) hok121 hok124

def hc119 : HCert := HCert.splitP 5 17461 hc120 hc125
theorem hok119 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨8730, none, 1, none⟩] hc119 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨8730, none, 1, none⟩] 5 17461 hc120 hc125 (by decide) hok120 hok125

def hc117 : HCert := HCert.splitP 5 8729 hc118 hc119
theorem hok117 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨8726, none, 1, none⟩] hc117 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨8726, none, 1, none⟩] 5 8729 hc118 hc119 (by decide) hok118 hok119

def hc115 : HCert := HCert.splitP 5 8725 hc116 hc117
theorem hok115 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨4362, none, 1, none⟩] hc115 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨4362, none, 1, none⟩] 5 8725 hc116 hc117 (by decide) hok116 hok117

def hc113 : HCert := HCert.splitP 5 4361 hc114 hc115
theorem hok113 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨4358, none, 1, none⟩] hc113 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨4358, none, 1, none⟩] 5 4361 hc114 hc115 (by decide) hok114 hok115

def hc111 : HCert := HCert.splitP 5 4357 hc112 hc113
theorem hok111 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨2178, none, 1, none⟩] hc111 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨2178, none, 1, none⟩] 5 4357 hc112 hc113 (by decide) hok112 hok113

def hc109 : HCert := HCert.splitP 5 2177 hc110 hc111
theorem hok109 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨2174, none, 1, none⟩] hc109 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨2174, none, 1, none⟩] 5 2177 hc110 hc111 (by decide) hok110 hok111

def hc107 : HCert := HCert.splitP 5 2173 hc108 hc109
theorem hok107 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨1086, none, 1, none⟩] hc107 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨1086, none, 1, none⟩] 5 2173 hc108 hc109 (by decide) hok108 hok109

def hc105 : HCert := HCert.splitP 5 1085 hc106 hc107
theorem hok105 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨1082, none, 1, none⟩] hc105 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨1082, none, 1, none⟩] 5 1085 hc106 hc107 (by decide) hok106 hok107

def hc103 : HCert := HCert.splitP 5 1081 hc104 hc105
theorem hok103 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨540, none, 1, none⟩] hc103 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨540, none, 1, none⟩] 5 1081 hc104 hc105 (by decide) hok104 hok105

def hc101 : HCert := HCert.splitP 5 539 hc102 hc103
theorem hok101 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨526, none, 1, none⟩] hc101 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨526, none, 1, none⟩] 5 539 hc102 hc103 (by decide) hok102 hok103

def hc99 : HCert := HCert.splitP 5 525 hc100 hc101
theorem hok99 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨262, none, 1, none⟩] hc99 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨262, none, 1, none⟩] 5 525 hc100 hc101 (by decide) hok100 hok101

def hc97 : HCert := HCert.splitP 5 261 hc98 hc99
theorem hok97 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨130, none, 1, none⟩] hc97 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 8, none⟩, ⟨130, none, 1, none⟩] 5 261 hc98 hc99 (by decide) hok98 hok99

def hc95 : HCert := HCert.splitE 4 7 hc96 hc97
theorem hok95 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 7, none⟩, ⟨130, none, 1, none⟩] hc95 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 7, none⟩, ⟨130, none, 1, none⟩] 4 7 hc96 hc97 (by decide) hok96 hok97

def hc93 : HCert := HCert.splitE 4 6 hc94 hc95
theorem hok93 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc93 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] 4 6 hc94 hc95 (by decide) hok94 hok95

def hc91 : HCert := HCert.splitE 2 7 hc92 hc93
theorem hok91 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 7, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc91 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 7, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] 2 7 hc92 hc93 (by decide) hok92 hok93

def hc89 : HCert := HCert.splitE 2 6 hc90 hc91
theorem hok89 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc89 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] 2 6 hc90 hc91 (by decide) hok90 hok91

def hc87 : HCert := HCert.splitE 1 7 hc88 hc89
theorem hok87 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc87 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] 1 7 hc88 hc89 (by decide) hok88 hok89

def hc85 : HCert := HCert.splitE 1 6 hc86 hc87
theorem hok85 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc85 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] 1 6 hc86 hc87 (by decide) hok86 hok87

def hc83 : HCert := HCert.splitE 0 7 hc84 hc85
theorem hok83 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc83 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] 0 7 hc84 hc85 (by decide) hok84 hok85

def hc81 : HCert := HCert.splitE 0 6 hc82 hc83
theorem hok81 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc81 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] 0 6 hc82 hc83 (by decide) hok82 hok83

def hc79 : HCert := HCert.splitE 1 5 hc80 hc81
theorem hok79 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc79 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] 1 5 hc80 hc81 (by decide) hok80 hok81

def hc77 : HCert := HCert.splitE 4 5 hc78 hc79
theorem hok77 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 5, none⟩, ⟨130, none, 1, none⟩] hc77 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 5, none⟩, ⟨130, none, 1, none⟩] 4 5 hc78 hc79 (by decide) hok78 hok79

def hc75 : HCert := HCert.splitE 4 4 hc76 hc77
theorem hok75 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] hc75 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, (some 4)⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] 4 4 hc76 hc77 (by decide) hok76 hok77

def hc171 : HCert := HCert.splitP 5 13089 hc172 hc173
theorem hok171 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨8730, (some 17448), 1, none⟩] hc171 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨8730, (some 17448), 1, none⟩] 5 13089 hc172 hc173 (by decide) hok172 hok173

def hc170 : HCert := HCert.splitP 5 17448 hc171 hc174
theorem hok170 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨8730, (some 17461), 1, none⟩] hc170 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨8730, (some 17461), 1, none⟩] 5 17448 hc171 hc174 (by decide) hok171 hok174

def hc169 : HCert := HCert.splitP 5 17461 hc170 hc175
theorem hok169 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨8730, none, 1, none⟩] hc169 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨8730, none, 1, none⟩] 5 17461 hc170 hc175 (by decide) hok170 hok175

def hc167 : HCert := HCert.splitP 5 8729 hc168 hc169
theorem hok167 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨8726, none, 1, none⟩] hc167 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨8726, none, 1, none⟩] 5 8729 hc168 hc169 (by decide) hok168 hok169

def hc165 : HCert := HCert.splitP 5 8725 hc166 hc167
theorem hok165 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨4362, none, 1, none⟩] hc165 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨4362, none, 1, none⟩] 5 8725 hc166 hc167 (by decide) hok166 hok167

def hc163 : HCert := HCert.splitP 5 4361 hc164 hc165
theorem hok163 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨4358, none, 1, none⟩] hc163 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨4358, none, 1, none⟩] 5 4361 hc164 hc165 (by decide) hok164 hok165

def hc161 : HCert := HCert.splitP 5 4357 hc162 hc163
theorem hok161 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨2178, none, 1, none⟩] hc161 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨2178, none, 1, none⟩] 5 4357 hc162 hc163 (by decide) hok162 hok163

def hc159 : HCert := HCert.splitP 5 2177 hc160 hc161
theorem hok159 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨2174, none, 1, none⟩] hc159 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨2174, none, 1, none⟩] 5 2177 hc160 hc161 (by decide) hok160 hok161

def hc157 : HCert := HCert.splitP 5 2173 hc158 hc159
theorem hok157 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨1086, none, 1, none⟩] hc157 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨1086, none, 1, none⟩] 5 2173 hc158 hc159 (by decide) hok158 hok159

def hc155 : HCert := HCert.splitP 5 1085 hc156 hc157
theorem hok155 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨1082, none, 1, none⟩] hc155 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨1082, none, 1, none⟩] 5 1085 hc156 hc157 (by decide) hok156 hok157

def hc153 : HCert := HCert.splitP 5 1081 hc154 hc155
theorem hok153 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨540, none, 1, none⟩] hc153 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨540, none, 1, none⟩] 5 1081 hc154 hc155 (by decide) hok154 hok155

def hc151 : HCert := HCert.splitP 5 539 hc152 hc153
theorem hok151 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨526, none, 1, none⟩] hc151 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨526, none, 1, none⟩] 5 539 hc152 hc153 (by decide) hok152 hok153

def hc149 : HCert := HCert.splitP 5 525 hc150 hc151
theorem hok149 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨262, none, 1, none⟩] hc149 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨262, none, 1, none⟩] 5 525 hc150 hc151 (by decide) hok150 hok151

def hc147 : HCert := HCert.splitP 5 261 hc148 hc149
theorem hok147 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] hc147 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] 5 261 hc148 hc149 (by decide) hok148 hok149

def hc145 : HCert := HCert.splitE 3 7 hc146 hc147
theorem hok145 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 7, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] hc145 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 7, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] 3 7 hc146 hc147 (by decide) hok146 hok147

def hc143 : HCert := HCert.splitE 3 6 hc144 hc145
theorem hok143 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] hc143 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] 3 6 hc144 hc145 (by decide) hok144 hok145

def hc141 : HCert := HCert.splitE 2 7 hc142 hc143
theorem hok141 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 7, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] hc141 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 7, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] 2 7 hc142 hc143 (by decide) hok142 hok143

def hc139 : HCert := HCert.splitE 2 6 hc140 hc141
theorem hok139 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] hc139 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] 2 6 hc140 hc141 (by decide) hok140 hok141

def hc137 : HCert := HCert.splitE 1 7 hc138 hc139
theorem hok137 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] hc137 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] 1 7 hc138 hc139 (by decide) hok138 hok139

def hc135 : HCert := HCert.splitE 1 6 hc136 hc137
theorem hok135 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] hc135 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] 1 6 hc136 hc137 (by decide) hok136 hok137

def hc133 : HCert := HCert.splitE 0 7 hc134 hc135
theorem hok133 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] hc133 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] 0 7 hc134 hc135 (by decide) hok134 hok135

def hc131 : HCert := HCert.splitE 0 6 hc132 hc133
theorem hok131 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] hc131 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] 0 6 hc132 hc133 (by decide) hok132 hok133

def hc129 : HCert := HCert.splitE 1 5 hc130 hc131
theorem hok129 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] hc129 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, (some 4)⟩, ⟨130, none, 1, none⟩] 1 5 hc130 hc131 (by decide) hok130 hok131

def hc224 : HCert := HCert.splitP 5 13089 hc225 hc226
theorem hok224 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨8730, (some 17448), 1, none⟩] hc224 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨8730, (some 17448), 1, none⟩] 5 13089 hc225 hc226 (by decide) hok225 hok226

def hc223 : HCert := HCert.splitP 5 17448 hc224 hc227
theorem hok223 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨8730, (some 17461), 1, none⟩] hc223 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨8730, (some 17461), 1, none⟩] 5 17448 hc224 hc227 (by decide) hok224 hok227

def hc222 : HCert := HCert.splitP 5 17461 hc223 hc228
theorem hok222 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨8730, none, 1, none⟩] hc222 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨8730, none, 1, none⟩] 5 17461 hc223 hc228 (by decide) hok223 hok228

def hc220 : HCert := HCert.splitP 5 8729 hc221 hc222
theorem hok220 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨8726, none, 1, none⟩] hc220 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨8726, none, 1, none⟩] 5 8729 hc221 hc222 (by decide) hok221 hok222

def hc218 : HCert := HCert.splitP 5 8725 hc219 hc220
theorem hok218 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨4362, none, 1, none⟩] hc218 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨4362, none, 1, none⟩] 5 8725 hc219 hc220 (by decide) hok219 hok220

def hc216 : HCert := HCert.splitP 5 4361 hc217 hc218
theorem hok216 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨4358, none, 1, none⟩] hc216 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨4358, none, 1, none⟩] 5 4361 hc217 hc218 (by decide) hok217 hok218

def hc214 : HCert := HCert.splitP 5 4357 hc215 hc216
theorem hok214 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨2178, none, 1, none⟩] hc214 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨2178, none, 1, none⟩] 5 4357 hc215 hc216 (by decide) hok215 hok216

def hc212 : HCert := HCert.splitP 5 2177 hc213 hc214
theorem hok212 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨2174, none, 1, none⟩] hc212 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨2174, none, 1, none⟩] 5 2177 hc213 hc214 (by decide) hok213 hok214

def hc210 : HCert := HCert.splitP 5 2173 hc211 hc212
theorem hok210 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨1086, none, 1, none⟩] hc210 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨1086, none, 1, none⟩] 5 2173 hc211 hc212 (by decide) hok211 hok212

def hc208 : HCert := HCert.splitP 5 1085 hc209 hc210
theorem hok208 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨1082, none, 1, none⟩] hc208 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨1082, none, 1, none⟩] 5 1085 hc209 hc210 (by decide) hok209 hok210

def hc206 : HCert := HCert.splitP 5 1081 hc207 hc208
theorem hok206 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨540, none, 1, none⟩] hc206 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨540, none, 1, none⟩] 5 1081 hc207 hc208 (by decide) hok207 hok208

def hc204 : HCert := HCert.splitP 5 539 hc205 hc206
theorem hok204 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨526, none, 1, none⟩] hc204 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨526, none, 1, none⟩] 5 539 hc205 hc206 (by decide) hok205 hok206

def hc202 : HCert := HCert.splitP 5 525 hc203 hc204
theorem hok202 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨262, none, 1, none⟩] hc202 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨262, none, 1, none⟩] 5 525 hc203 hc204 (by decide) hok203 hok204

def hc200 : HCert := HCert.splitP 5 261 hc201 hc202
theorem hok200 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨130, none, 1, none⟩] hc200 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 8, none⟩, ⟨130, none, 1, none⟩] 5 261 hc201 hc202 (by decide) hok201 hok202

def hc198 : HCert := HCert.splitE 4 7 hc199 hc200
theorem hok198 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 7, none⟩, ⟨130, none, 1, none⟩] hc198 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 7, none⟩, ⟨130, none, 1, none⟩] 4 7 hc199 hc200 (by decide) hok199 hok200

def hc196 : HCert := HCert.splitE 4 6 hc197 hc198
theorem hok196 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc196 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 8, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] 4 6 hc197 hc198 (by decide) hok197 hok198

def hc194 : HCert := HCert.splitE 3 7 hc195 hc196
theorem hok194 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 7, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc194 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 7, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] 3 7 hc195 hc196 (by decide) hok195 hok196

def hc192 : HCert := HCert.splitE 3 6 hc193 hc194
theorem hok192 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc192 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 8, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] 3 6 hc193 hc194 (by decide) hok193 hok194

def hc190 : HCert := HCert.splitE 2 7 hc191 hc192
theorem hok190 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 7, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc190 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 7, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] 2 7 hc191 hc192 (by decide) hok191 hok192

def hc188 : HCert := HCert.splitE 2 6 hc189 hc190
theorem hok188 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc188 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] 2 6 hc189 hc190 (by decide) hok189 hok190

def hc186 : HCert := HCert.splitE 1 7 hc187 hc188
theorem hok186 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc186 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] 1 7 hc187 hc188 (by decide) hok187 hok188

def hc184 : HCert := HCert.splitE 1 6 hc185 hc186
theorem hok184 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc184 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] 1 6 hc185 hc186 (by decide) hok185 hok186

def hc182 : HCert := HCert.splitE 0 7 hc183 hc184
theorem hok182 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc182 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] 0 7 hc183 hc184 (by decide) hok183 hok184

def hc180 : HCert := HCert.splitE 0 6 hc181 hc182
theorem hok180 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc180 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 6, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] 0 6 hc181 hc182 (by decide) hok181 hok182

def hc178 : HCert := HCert.splitE 1 5 hc179 hc180
theorem hok178 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] hc178 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 6, none⟩, ⟨130, none, 1, none⟩] 1 5 hc179 hc180 (by decide) hok179 hok180

def hc176 : HCert := HCert.splitE 4 5 hc177 hc178
theorem hok176 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 5, none⟩, ⟨130, none, 1, none⟩] hc176 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 5, none⟩, ⟨130, none, 1, none⟩] 4 5 hc177 hc178 (by decide) hok177 hok178

def hc128 : HCert := HCert.splitE 4 4 hc129 hc176
theorem hok128 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] hc128 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 6, none⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] 4 4 hc129 hc176 (by decide) hok129 hok176

def hc126 : HCert := HCert.splitE 3 5 hc127 hc128
theorem hok126 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 5, none⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] hc126 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 5, none⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] 3 5 hc127 hc128 (by decide) hok127 hok128

def hc74 : HCert := HCert.splitE 3 4 hc75 hc126
theorem hok74 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] hc74 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 6, none⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] 3 4 hc75 hc126 (by decide) hok75 hok126

def hc72 : HCert := HCert.splitE 2 5 hc73 hc74
theorem hok72 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 5, none⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] hc72 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 5, none⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] 2 5 hc73 hc74 (by decide) hok73 hok74

def hc70 : HCert := HCert.splitE 2 4 hc71 hc72
theorem hok70 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] hc70 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 5, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] 2 4 hc71 hc72 (by decide) hok71 hok72

def hc68 : HCert := HCert.splitE 1 4 hc69 hc70
theorem hok68 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] hc68 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] 1 4 hc69 hc70 (by decide) hok69 hok70

def hc66 : HCert := HCert.splitE 0 5 hc67 hc68
theorem hok66 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] hc66 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] 0 5 hc67 hc68 (by decide) hok67 hok68

def hc64 : HCert := HCert.splitE 0 4 hc65 hc66
theorem hok64 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] hc64 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 4, none⟩, ⟨130, none, 1, none⟩] 0 4 hc65 hc66 (by decide) hok65 hok66

def hc62 : HCert := HCert.splitE 4 3 hc63 hc64
theorem hok62 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 3, none⟩, ⟨130, none, 1, none⟩] hc62 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 3, none⟩, ⟨130, none, 1, none⟩] 4 3 hc63 hc64 (by decide) hok63 hok64

def hc60 : HCert := HCert.splitE 4 2 hc61 hc62
theorem hok60 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] hc60 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 4, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] 4 2 hc61 hc62 (by decide) hok61 hok62

def hc58 : HCert := HCert.splitE 3 3 hc59 hc60
theorem hok58 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 3, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] hc58 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 3, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] 3 3 hc59 hc60 (by decide) hok59 hok60

def hc56 : HCert := HCert.splitE 3 2 hc57 hc58
theorem hok56 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] hc56 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 4, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] 3 2 hc57 hc58 (by decide) hok57 hok58

def hc54 : HCert := HCert.splitE 2 3 hc55 hc56
theorem hok54 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 3, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] hc54 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 3, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] 2 3 hc55 hc56 (by decide) hok55 hok56

def hc52 : HCert := HCert.splitE 2 2 hc53 hc54
theorem hok52 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] hc52 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 4, none⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] 2 2 hc53 hc54 (by decide) hok53 hok54

def hc50 : HCert := HCert.splitE 1 3 hc51 hc52
theorem hok50 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] hc50 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 3, none⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] 1 3 hc51 hc52 (by decide) hok51 hok52

def hc48 : HCert := HCert.splitE 1 2 hc49 hc50
theorem hok48 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] hc48 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] 1 2 hc49 hc50 (by decide) hok49 hok50

def hc46 : HCert := HCert.splitE 0 3 hc47 hc48
theorem hok46 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] hc46 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] 0 3 hc47 hc48 (by decide) hok47 hok48

def hc44 : HCert := HCert.splitE 0 2 hc45 hc46
theorem hok44 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] hc44 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] 0 2 hc45 hc46 (by decide) hok45 hok46

def hc42 : HCert := HCert.splitE 1 1 hc43 hc44
theorem hok42 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] hc42 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 2, none⟩, ⟨130, none, 1, none⟩] 1 1 hc43 hc44 (by decide) hok43 hok44

def hc40 : HCert := HCert.splitE 4 1 hc41 hc42
theorem hok40 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 1, none⟩, ⟨130, none, 1, none⟩] hc40 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 2, none⟩, ⟨126, (some 126), 1, none⟩, ⟨130, none, 1, none⟩] 4 1 hc41 hc42 (by decide) hok41 hok42

def hc38 : HCert := HCert.splitE 3 1 hc39 hc40
theorem hok38 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨130, none, 1, none⟩] hc38 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 2, none⟩, ⟨82, (some 82), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨130, none, 1, none⟩] 3 1 hc39 hc40 (by decide) hok39 hok40

def hc36 : HCert := HCert.splitE 2 1 hc37 hc38
theorem hok36 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨130, none, 1, none⟩] hc36 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨130, none, 1, none⟩] 2 1 hc37 hc38 (by decide) hok37 hok38

def hc34 : HCert := HCert.splitE 0 1 hc35 hc36
theorem hok34 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨130, none, 1, none⟩] hc34 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨130, none, 1, none⟩] 0 1 hc35 hc36 (by decide) hok35 hok36

def hc32 : HCert := HCert.splitP 5 129 hc33 hc34
theorem hok32 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨127, none, 1, none⟩] hc32 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨127, none, 1, none⟩] 5 129 hc33 hc34 (by decide) hok33 hok34

def hc31 : HCert := HCert.tight 4 hc32
theorem hok31 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨84, none, 1, none⟩] hc31 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨84, none, 1, none⟩] 4 hc32 (by decide) hok32

def hc30 : HCert := HCert.splitP 4 126 hc31 hc229
theorem hok30 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨126, none, 1, none⟩, ⟨84, none, 1, none⟩] hc30 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨126, none, 1, none⟩, ⟨84, none, 1, none⟩] 4 126 hc31 hc229 (by decide) hok31 hok229

def hc28 : HCert := HCert.splitP 4 125 hc29 hc30
theorem hok28 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨113, none, 1, none⟩, ⟨84, none, 1, none⟩] hc28 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨113, none, 1, none⟩, ⟨84, none, 1, none⟩] 4 125 hc29 hc30 (by decide) hok29 hok30

def hc26 : HCert := HCert.splitP 4 112 hc27 hc28
theorem hok26 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨112, none, 1, none⟩, ⟨84, none, 1, none⟩] hc26 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨112, none, 1, none⟩, ⟨84, none, 1, none⟩] 4 112 hc27 hc28 (by decide) hok27 hok28

def hc24 : HCert := HCert.splitP 4 111 hc25 hc26
theorem hok24 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨109, none, 1, none⟩, ⟨84, none, 1, none⟩] hc24 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨109, none, 1, none⟩, ⟨84, none, 1, none⟩] 4 111 hc25 hc26 (by decide) hok25 hok26

def hc22 : HCert := HCert.splitP 4 108 hc23 hc24
theorem hok22 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨108, none, 1, none⟩, ⟨84, none, 1, none⟩] hc22 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨108, none, 1, none⟩, ⟨84, none, 1, none⟩] 4 108 hc23 hc24 (by decide) hok23 hok24

def hc20 : HCert := HCert.splitP 4 107 hc21 hc22
theorem hok20 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨107, none, 1, none⟩, ⟨84, none, 1, none⟩] hc20 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨107, none, 1, none⟩, ⟨84, none, 1, none⟩] 4 107 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 4 106 hc19 hc20
theorem hok18 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨106, none, 1, none⟩, ⟨84, none, 1, none⟩] hc18 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨106, none, 1, none⟩, ⟨84, none, 1, none⟩] 4 106 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 4 105 hc17 hc18
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨103, none, 1, none⟩, ⟨84, none, 1, none⟩] hc16 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨103, none, 1, none⟩, ⟨84, none, 1, none⟩] 4 105 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 4 102 hc15 hc16
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨102, none, 1, none⟩, ⟨84, none, 1, none⟩] hc14 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨102, none, 1, none⟩, ⟨84, none, 1, none⟩] 4 102 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 4 101 hc13 hc14
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨101, none, 1, none⟩, ⟨84, none, 1, none⟩] hc12 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨101, none, 1, none⟩, ⟨84, none, 1, none⟩] 4 101 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 4 100 hc11 hc12
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨100, none, 1, none⟩, ⟨84, none, 1, none⟩] hc10 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨100, none, 1, none⟩, ⟨84, none, 1, none⟩] 4 100 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 4 99 hc9 hc10
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨97, none, 1, none⟩, ⟨84, none, 1, none⟩] hc8 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨97, none, 1, none⟩, ⟨84, none, 1, none⟩] 4 99 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 4 96 hc7 hc8
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨96, none, 1, none⟩, ⟨84, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨96, none, 1, none⟩, ⟨84, none, 1, none⟩] 4 96 hc7 hc8 (by decide) hok7 hok8

def hc4 : HCert := HCert.splitP 4 95 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨89, none, 1, none⟩, ⟨84, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨89, none, 1, none⟩, ⟨84, none, 1, none⟩] 4 95 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 4 88 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨88, none, 1, none⟩, ⟨84, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨88, none, 1, none⟩, ⟨84, none, 1, none⟩] 4 88 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 4 87 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨83, none, 1, none⟩, ⟨84, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨83, none, 1, none⟩, ⟨84, none, 1, none⟩] 4 87 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨83, none, 1, none⟩, ⟨84, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R62Box

#print axioms LibAOmega6Q5R62Box.cert_ok

#print axioms LibAOmega6Q5R62Box.hok1
#print axioms LibAOmega6Q5R62Box.hok3
#print axioms LibAOmega6Q5R62Box.hok5
#print axioms LibAOmega6Q5R62Box.hok7
#print axioms LibAOmega6Q5R62Box.hok9
#print axioms LibAOmega6Q5R62Box.hok11
#print axioms LibAOmega6Q5R62Box.hok13
#print axioms LibAOmega6Q5R62Box.hok15
#print axioms LibAOmega6Q5R62Box.hok17
#print axioms LibAOmega6Q5R62Box.hok19
#print axioms LibAOmega6Q5R62Box.hok21
#print axioms LibAOmega6Q5R62Box.hok23
#print axioms LibAOmega6Q5R62Box.hok25
#print axioms LibAOmega6Q5R62Box.hok27
#print axioms LibAOmega6Q5R62Box.hok29
#print axioms LibAOmega6Q5R62Box.hok33
#print axioms LibAOmega6Q5R62Box.hok35
#print axioms LibAOmega6Q5R62Box.hok37
#print axioms LibAOmega6Q5R62Box.hok39
#print axioms LibAOmega6Q5R62Box.hok41
#print axioms LibAOmega6Q5R62Box.hok43
#print axioms LibAOmega6Q5R62Box.hok45
#print axioms LibAOmega6Q5R62Box.hok47
#print axioms LibAOmega6Q5R62Box.hok49
#print axioms LibAOmega6Q5R62Box.hok51
#print axioms LibAOmega6Q5R62Box.hok53
#print axioms LibAOmega6Q5R62Box.hok55
#print axioms LibAOmega6Q5R62Box.hok57
#print axioms LibAOmega6Q5R62Box.hok59
#print axioms LibAOmega6Q5R62Box.hok61
#print axioms LibAOmega6Q5R62Box.hok63
#print axioms LibAOmega6Q5R62Box.hok65
#print axioms LibAOmega6Q5R62Box.hok67
#print axioms LibAOmega6Q5R62Box.hok69
#print axioms LibAOmega6Q5R62Box.hok71
#print axioms LibAOmega6Q5R62Box.hok73
#print axioms LibAOmega6Q5R62Box.hok76
#print axioms LibAOmega6Q5R62Box.hok78
#print axioms LibAOmega6Q5R62Box.hok80
#print axioms LibAOmega6Q5R62Box.hok82
#print axioms LibAOmega6Q5R62Box.hok84
#print axioms LibAOmega6Q5R62Box.hok86
#print axioms LibAOmega6Q5R62Box.hok88
#print axioms LibAOmega6Q5R62Box.hok90
#print axioms LibAOmega6Q5R62Box.hok92
#print axioms LibAOmega6Q5R62Box.hok94
#print axioms LibAOmega6Q5R62Box.hok96
#print axioms LibAOmega6Q5R62Box.hok98
#print axioms LibAOmega6Q5R62Box.hok100
#print axioms LibAOmega6Q5R62Box.hok102
#print axioms LibAOmega6Q5R62Box.hok104
#print axioms LibAOmega6Q5R62Box.hok106
#print axioms LibAOmega6Q5R62Box.hok108
#print axioms LibAOmega6Q5R62Box.hok110
#print axioms LibAOmega6Q5R62Box.hok112
#print axioms LibAOmega6Q5R62Box.hok114
#print axioms LibAOmega6Q5R62Box.hok116
#print axioms LibAOmega6Q5R62Box.hok118
#print axioms LibAOmega6Q5R62Box.hok122
#print axioms LibAOmega6Q5R62Box.hok123
#print axioms LibAOmega6Q5R62Box.hok124
#print axioms LibAOmega6Q5R62Box.hok125
#print axioms LibAOmega6Q5R62Box.hok127
#print axioms LibAOmega6Q5R62Box.hok130
#print axioms LibAOmega6Q5R62Box.hok132
#print axioms LibAOmega6Q5R62Box.hok134
#print axioms LibAOmega6Q5R62Box.hok136
#print axioms LibAOmega6Q5R62Box.hok138
#print axioms LibAOmega6Q5R62Box.hok140
#print axioms LibAOmega6Q5R62Box.hok142
#print axioms LibAOmega6Q5R62Box.hok144
#print axioms LibAOmega6Q5R62Box.hok146
#print axioms LibAOmega6Q5R62Box.hok148
#print axioms LibAOmega6Q5R62Box.hok150
#print axioms LibAOmega6Q5R62Box.hok152
#print axioms LibAOmega6Q5R62Box.hok154
#print axioms LibAOmega6Q5R62Box.hok156
#print axioms LibAOmega6Q5R62Box.hok158
#print axioms LibAOmega6Q5R62Box.hok160
#print axioms LibAOmega6Q5R62Box.hok162
#print axioms LibAOmega6Q5R62Box.hok164
#print axioms LibAOmega6Q5R62Box.hok166
#print axioms LibAOmega6Q5R62Box.hok168
#print axioms LibAOmega6Q5R62Box.hok172
#print axioms LibAOmega6Q5R62Box.hok173
#print axioms LibAOmega6Q5R62Box.hok174
#print axioms LibAOmega6Q5R62Box.hok175
#print axioms LibAOmega6Q5R62Box.hok177
#print axioms LibAOmega6Q5R62Box.hok179
#print axioms LibAOmega6Q5R62Box.hok181
#print axioms LibAOmega6Q5R62Box.hok183
#print axioms LibAOmega6Q5R62Box.hok185
#print axioms LibAOmega6Q5R62Box.hok187
#print axioms LibAOmega6Q5R62Box.hok189
#print axioms LibAOmega6Q5R62Box.hok191
#print axioms LibAOmega6Q5R62Box.hok193
#print axioms LibAOmega6Q5R62Box.hok195
#print axioms LibAOmega6Q5R62Box.hok197
#print axioms LibAOmega6Q5R62Box.hok199
#print axioms LibAOmega6Q5R62Box.hok201
#print axioms LibAOmega6Q5R62Box.hok203
#print axioms LibAOmega6Q5R62Box.hok205
#print axioms LibAOmega6Q5R62Box.hok207
#print axioms LibAOmega6Q5R62Box.hok209
#print axioms LibAOmega6Q5R62Box.hok211
#print axioms LibAOmega6Q5R62Box.hok213
#print axioms LibAOmega6Q5R62Box.hok215
#print axioms LibAOmega6Q5R62Box.hok217
#print axioms LibAOmega6Q5R62Box.hok219
#print axioms LibAOmega6Q5R62Box.hok221
#print axioms LibAOmega6Q5R62Box.hok225
#print axioms LibAOmega6Q5R62Box.hok226
#print axioms LibAOmega6Q5R62Box.hok227
#print axioms LibAOmega6Q5R62Box.hok228
#print axioms LibAOmega6Q5R62Box.hok229
#print axioms LibAOmega6Q5R62Box.hok121
#print axioms LibAOmega6Q5R62Box.hok120
#print axioms LibAOmega6Q5R62Box.hok119
#print axioms LibAOmega6Q5R62Box.hok117
#print axioms LibAOmega6Q5R62Box.hok115
#print axioms LibAOmega6Q5R62Box.hok113
#print axioms LibAOmega6Q5R62Box.hok111
#print axioms LibAOmega6Q5R62Box.hok109
#print axioms LibAOmega6Q5R62Box.hok107
#print axioms LibAOmega6Q5R62Box.hok105
#print axioms LibAOmega6Q5R62Box.hok103
#print axioms LibAOmega6Q5R62Box.hok101
#print axioms LibAOmega6Q5R62Box.hok99
#print axioms LibAOmega6Q5R62Box.hok97
#print axioms LibAOmega6Q5R62Box.hok95
#print axioms LibAOmega6Q5R62Box.hok93
#print axioms LibAOmega6Q5R62Box.hok91
#print axioms LibAOmega6Q5R62Box.hok89
#print axioms LibAOmega6Q5R62Box.hok87
#print axioms LibAOmega6Q5R62Box.hok85
#print axioms LibAOmega6Q5R62Box.hok83
#print axioms LibAOmega6Q5R62Box.hok81
#print axioms LibAOmega6Q5R62Box.hok79
#print axioms LibAOmega6Q5R62Box.hok77
#print axioms LibAOmega6Q5R62Box.hok75
#print axioms LibAOmega6Q5R62Box.hok171
#print axioms LibAOmega6Q5R62Box.hok170
#print axioms LibAOmega6Q5R62Box.hok169
#print axioms LibAOmega6Q5R62Box.hok167
#print axioms LibAOmega6Q5R62Box.hok165
#print axioms LibAOmega6Q5R62Box.hok163
#print axioms LibAOmega6Q5R62Box.hok161
#print axioms LibAOmega6Q5R62Box.hok159
#print axioms LibAOmega6Q5R62Box.hok157
#print axioms LibAOmega6Q5R62Box.hok155
#print axioms LibAOmega6Q5R62Box.hok153
#print axioms LibAOmega6Q5R62Box.hok151
#print axioms LibAOmega6Q5R62Box.hok149
#print axioms LibAOmega6Q5R62Box.hok147
#print axioms LibAOmega6Q5R62Box.hok145
#print axioms LibAOmega6Q5R62Box.hok143
#print axioms LibAOmega6Q5R62Box.hok141
#print axioms LibAOmega6Q5R62Box.hok139
#print axioms LibAOmega6Q5R62Box.hok137
#print axioms LibAOmega6Q5R62Box.hok135
#print axioms LibAOmega6Q5R62Box.hok133
#print axioms LibAOmega6Q5R62Box.hok131
#print axioms LibAOmega6Q5R62Box.hok129
#print axioms LibAOmega6Q5R62Box.hok224
#print axioms LibAOmega6Q5R62Box.hok223
#print axioms LibAOmega6Q5R62Box.hok222
#print axioms LibAOmega6Q5R62Box.hok220
#print axioms LibAOmega6Q5R62Box.hok218
#print axioms LibAOmega6Q5R62Box.hok216
#print axioms LibAOmega6Q5R62Box.hok214
#print axioms LibAOmega6Q5R62Box.hok212
#print axioms LibAOmega6Q5R62Box.hok210
#print axioms LibAOmega6Q5R62Box.hok208
#print axioms LibAOmega6Q5R62Box.hok206
#print axioms LibAOmega6Q5R62Box.hok204
#print axioms LibAOmega6Q5R62Box.hok202
#print axioms LibAOmega6Q5R62Box.hok200
#print axioms LibAOmega6Q5R62Box.hok198
#print axioms LibAOmega6Q5R62Box.hok196
#print axioms LibAOmega6Q5R62Box.hok194
#print axioms LibAOmega6Q5R62Box.hok192
#print axioms LibAOmega6Q5R62Box.hok190
#print axioms LibAOmega6Q5R62Box.hok188
#print axioms LibAOmega6Q5R62Box.hok186
#print axioms LibAOmega6Q5R62Box.hok184
#print axioms LibAOmega6Q5R62Box.hok182
#print axioms LibAOmega6Q5R62Box.hok180
#print axioms LibAOmega6Q5R62Box.hok178
#print axioms LibAOmega6Q5R62Box.hok176
#print axioms LibAOmega6Q5R62Box.hok128
#print axioms LibAOmega6Q5R62Box.hok126
#print axioms LibAOmega6Q5R62Box.hok74
#print axioms LibAOmega6Q5R62Box.hok72
#print axioms LibAOmega6Q5R62Box.hok70
#print axioms LibAOmega6Q5R62Box.hok68
#print axioms LibAOmega6Q5R62Box.hok66
#print axioms LibAOmega6Q5R62Box.hok64
#print axioms LibAOmega6Q5R62Box.hok62
#print axioms LibAOmega6Q5R62Box.hok60
#print axioms LibAOmega6Q5R62Box.hok58
#print axioms LibAOmega6Q5R62Box.hok56
#print axioms LibAOmega6Q5R62Box.hok54
#print axioms LibAOmega6Q5R62Box.hok52
#print axioms LibAOmega6Q5R62Box.hok50
#print axioms LibAOmega6Q5R62Box.hok48
#print axioms LibAOmega6Q5R62Box.hok46
#print axioms LibAOmega6Q5R62Box.hok44
#print axioms LibAOmega6Q5R62Box.hok42
#print axioms LibAOmega6Q5R62Box.hok40
#print axioms LibAOmega6Q5R62Box.hok38
#print axioms LibAOmega6Q5R62Box.hok36
#print axioms LibAOmega6Q5R62Box.hok34
#print axioms LibAOmega6Q5R62Box.hok32
#print axioms LibAOmega6Q5R62Box.hok31
#print axioms LibAOmega6Q5R62Box.hok30
#print axioms LibAOmega6Q5R62Box.hok28
#print axioms LibAOmega6Q5R62Box.hok26
#print axioms LibAOmega6Q5R62Box.hok24
#print axioms LibAOmega6Q5R62Box.hok22
#print axioms LibAOmega6Q5R62Box.hok20
#print axioms LibAOmega6Q5R62Box.hok18
#print axioms LibAOmega6Q5R62Box.hok16
#print axioms LibAOmega6Q5R62Box.hok14
#print axioms LibAOmega6Q5R62Box.hok12
#print axioms LibAOmega6Q5R62Box.hok10
#print axioms LibAOmega6Q5R62Box.hok8
#print axioms LibAOmega6Q5R62Box.hok6
#print axioms LibAOmega6Q5R62Box.hok4
#print axioms LibAOmega6Q5R62Box.hok2
#print axioms LibAOmega6Q5R62Box.hok0
