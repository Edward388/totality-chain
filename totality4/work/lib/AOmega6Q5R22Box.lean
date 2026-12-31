/-
  lib/AOmega6Q5R22Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R22 above the chunks (149 inner nodes, 1 holes, 147 chunks in 7 modules, 116135 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R22C00
import lib.AOmega6Q5R22C01
import lib.AOmega6Q5R22C02
import lib.AOmega6Q5R22C03
import lib.AOmega6Q5R22C04
import lib.AOmega6Q5R22C05
import lib.AOmega6Q5R22C06

set_option maxRecDepth 100000

namespace LibAOmega6Q5R22Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R22C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, (some 57), 1, none⟩, ⟨54, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R22C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R22C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨54, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R22C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R22C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨59, (some 59), 1, none⟩, ⟨54, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R22C00.ok5

def hc7 : HCert := HCert.base LibAOmega6Q5R22C00.c7
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨54, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q5R22C00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q5R22C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨61, (some 65), 1, none⟩, ⟨54, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R22C00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q5R22C00.c11
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨66, (some 66), 1, none⟩, ⟨54, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5R22C00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5R22C00.c13
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨67, (some 69), 1, none⟩, ⟨54, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5R22C00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q5R22C00.c15
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨54, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q5R22C00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q5R22C00.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨71, (some 71), 1, none⟩, ⟨54, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R22C00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q5R22C00.c19
theorem hok19 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨54, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q5R22C00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q5R22C00.c21
theorem hok21 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨73, (some 77), 1, none⟩, ⟨54, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q5R22C00.ok21

def hc23 : HCert := HCert.base LibAOmega6Q5R22C00.c23
theorem hok23 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨54, none, 1, none⟩] hc23 = true := base_okH LibAOmega6Q5R22C00.ok23

def hc25 : HCert := HCert.base LibAOmega6Q5R22C00.c25
theorem hok25 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨79, (some 81), 1, none⟩, ⟨54, none, 1, none⟩] hc25 = true := base_okH LibAOmega6Q5R22C00.ok25

def hc27 : HCert := HCert.base LibAOmega6Q5R22C00.c27
theorem hok27 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨54, none, 1, none⟩] hc27 = true := base_okH LibAOmega6Q5R22C00.ok27

def hc29 : HCert := HCert.base LibAOmega6Q5R22C00.c29
theorem hok29 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨83, (some 87), 1, none⟩, ⟨54, none, 1, none⟩] hc29 = true := base_okH LibAOmega6Q5R22C00.ok29

def hc31 : HCert := HCert.base LibAOmega6Q5R22C00.c31
theorem hok31 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨54, none, 1, none⟩] hc31 = true := base_okH LibAOmega6Q5R22C00.ok31

def hc33 : HCert := HCert.base LibAOmega6Q5R22C00.c33
theorem hok33 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨89, (some 95), 1, none⟩, ⟨54, none, 1, none⟩] hc33 = true := base_okH LibAOmega6Q5R22C00.ok33

def hc35 : HCert := HCert.base LibAOmega6Q5R22C00.c35
theorem hok35 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨54, none, 1, none⟩] hc35 = true := base_okH LibAOmega6Q5R22C00.ok35

def hc37 : HCert := HCert.base LibAOmega6Q5R22C00.c37
theorem hok37 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨97, (some 99), 1, none⟩, ⟨54, none, 1, none⟩] hc37 = true := base_okH LibAOmega6Q5R22C00.ok37

def hc39 : HCert := HCert.base LibAOmega6Q5R22C00.c39
theorem hok39 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨54, none, 1, none⟩] hc39 = true := base_okH LibAOmega6Q5R22C00.ok39

def hc41 : HCert := HCert.base LibAOmega6Q5R22C00.c41
theorem hok41 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨101, (some 101), 1, none⟩, ⟨54, none, 1, none⟩] hc41 = true := base_okH LibAOmega6Q5R22C00.ok41

def hc43 : HCert := HCert.base LibAOmega6Q5R22C00.c43
theorem hok43 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨54, none, 1, none⟩] hc43 = true := base_okH LibAOmega6Q5R22C00.ok43

def hc45 : HCert := HCert.base LibAOmega6Q5R22C00.c45
theorem hok45 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨103, (some 105), 1, none⟩, ⟨54, none, 1, none⟩] hc45 = true := base_okH LibAOmega6Q5R22C00.ok45

def hc47 : HCert := HCert.base LibAOmega6Q5R22C00.c47
theorem hok47 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨54, none, 1, none⟩] hc47 = true := base_okH LibAOmega6Q5R22C00.ok47

def hc49 : HCert := HCert.base LibAOmega6Q5R22C00.c49
theorem hok49 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨107, (some 107), 1, none⟩, ⟨54, none, 1, none⟩] hc49 = true := base_okH LibAOmega6Q5R22C00.ok49

def hc51 : HCert := HCert.base LibAOmega6Q5R22C00.c51
theorem hok51 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨54, none, 1, none⟩] hc51 = true := base_okH LibAOmega6Q5R22C00.ok51

def hc53 : HCert := HCert.base LibAOmega6Q5R22C00.c53
theorem hok53 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨109, (some 111), 1, none⟩, ⟨54, none, 1, none⟩] hc53 = true := base_okH LibAOmega6Q5R22C00.ok53

def hc55 : HCert := HCert.base LibAOmega6Q5R22C00.c55
theorem hok55 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨54, none, 1, none⟩] hc55 = true := base_okH LibAOmega6Q5R22C00.ok55

def hc57 : HCert := HCert.base LibAOmega6Q5R22C00.c57
theorem hok57 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨113, (some 125), 1, none⟩, ⟨54, none, 1, none⟩] hc57 = true := base_okH LibAOmega6Q5R22C00.ok57

def hc59 : HCert := HCert.base LibAOmega6Q5R22C00.c59
theorem hok59 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨54, none, 1, none⟩] hc59 = true := base_okH LibAOmega6Q5R22C00.ok59

def hc61 : HCert := HCert.base LibAOmega6Q5R22C00.c61
theorem hok61 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨127, (some 129), 1, none⟩, ⟨54, none, 1, none⟩] hc61 = true := base_okH LibAOmega6Q5R22C00.ok61

def hc63 : HCert := HCert.base LibAOmega6Q5R22C00.c63
theorem hok63 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨54, none, 1, none⟩] hc63 = true := base_okH LibAOmega6Q5R22C00.ok63

def hc65 : HCert := HCert.base LibAOmega6Q5R22C00.c65
theorem hok65 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨131, (some 135), 1, none⟩, ⟨54, none, 1, none⟩] hc65 = true := base_okH LibAOmega6Q5R22C00.ok65

def hc67 : HCert := HCert.base LibAOmega6Q5R22C00.c67
theorem hok67 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨54, none, 1, none⟩] hc67 = true := base_okH LibAOmega6Q5R22C00.ok67

def hc69 : HCert := HCert.base LibAOmega6Q5R22C00.c69
theorem hok69 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨137, (some 137), 1, none⟩, ⟨54, none, 1, none⟩] hc69 = true := base_okH LibAOmega6Q5R22C00.ok69

def hc71 : HCert := HCert.base LibAOmega6Q5R22C00.c71
theorem hok71 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨54, none, 1, none⟩] hc71 = true := base_okH LibAOmega6Q5R22C00.ok71

def hc73 : HCert := HCert.base LibAOmega6Q5R22C00.c73
theorem hok73 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨139, (some 147), 1, none⟩, ⟨54, none, 1, none⟩] hc73 = true := base_okH LibAOmega6Q5R22C00.ok73

def hc75 : HCert := HCert.base LibAOmega6Q5R22C00.c75
theorem hok75 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨54, none, 1, none⟩] hc75 = true := base_okH LibAOmega6Q5R22C00.ok75

def hc77 : HCert := HCert.base LibAOmega6Q5R22C00.c77
theorem hok77 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨149, (some 149), 1, none⟩, ⟨54, none, 1, none⟩] hc77 = true := base_okH LibAOmega6Q5R22C00.ok77

def hc82 : HCert := HCert.base LibAOmega6Q5R22C00.c82
theorem hok82 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨151, (some 155), 1, none⟩, ⟨54, none, 1, none⟩] hc82 = true := base_okH LibAOmega6Q5R22C00.ok82

def hc84 : HCert := HCert.base LibAOmega6Q5R22C00.c84
theorem hok84 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨54, none, 1, none⟩] hc84 = true := base_okH LibAOmega6Q5R22C00.ok84

def hc86 : HCert := HCert.base LibAOmega6Q5R22C00.c86
theorem hok86 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨157, (some 161), 1, none⟩, ⟨54, none, 1, none⟩] hc86 = true := base_okH LibAOmega6Q5R22C00.ok86

def hc88 : HCert := HCert.base LibAOmega6Q5R22C00.c88
theorem hok88 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨54, none, 1, none⟩] hc88 = true := base_okH LibAOmega6Q5R22C00.ok88

def hc90 : HCert := HCert.base LibAOmega6Q5R22C00.c90
theorem hok90 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨163, (some 165), 1, none⟩, ⟨54, none, 1, none⟩] hc90 = true := base_okH LibAOmega6Q5R22C00.ok90

def hc92 : HCert := HCert.base LibAOmega6Q5R22C01.c92
theorem hok92 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨54, none, 1, none⟩] hc92 = true := base_okH LibAOmega6Q5R22C01.ok92

def hc94 : HCert := HCert.base LibAOmega6Q5R22C01.c94
theorem hok94 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨167, (some 171), 1, none⟩, ⟨54, none, 1, none⟩] hc94 = true := base_okH LibAOmega6Q5R22C01.ok94

def hc96 : HCert := HCert.base LibAOmega6Q5R22C01.c96
theorem hok96 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨54, none, 1, none⟩] hc96 = true := base_okH LibAOmega6Q5R22C01.ok96

def hc98 : HCert := HCert.base LibAOmega6Q5R22C01.c98
theorem hok98 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨173, (some 177), 1, none⟩, ⟨54, none, 1, none⟩] hc98 = true := base_okH LibAOmega6Q5R22C01.ok98

def hc100 : HCert := HCert.base LibAOmega6Q5R22C01.c100
theorem hok100 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨54, none, 1, none⟩] hc100 = true := base_okH LibAOmega6Q5R22C01.ok100

def hc102 : HCert := HCert.base LibAOmega6Q5R22C01.c102
theorem hok102 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨179, (some 179), 1, none⟩, ⟨54, none, 1, none⟩] hc102 = true := base_okH LibAOmega6Q5R22C01.ok102

def hc104 : HCert := HCert.base LibAOmega6Q5R22C01.c104
theorem hok104 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨54, none, 1, none⟩] hc104 = true := base_okH LibAOmega6Q5R22C01.ok104

def hc106 : HCert := HCert.base LibAOmega6Q5R22C01.c106
theorem hok106 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨181, (some 189), 1, none⟩, ⟨54, none, 1, none⟩] hc106 = true := base_okH LibAOmega6Q5R22C01.ok106

def hc108 : HCert := HCert.base LibAOmega6Q5R22C01.c108
theorem hok108 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨54, none, 1, none⟩] hc108 = true := base_okH LibAOmega6Q5R22C01.ok108

def hc110 : HCert := HCert.base LibAOmega6Q5R22C01.c110
theorem hok110 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨54, none, 1, none⟩] hc110 = true := base_okH LibAOmega6Q5R22C01.ok110

def hc112 : HCert := HCert.base LibAOmega6Q5R22C01.c112
theorem hok112 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨54, none, 1, none⟩] hc112 = true := base_okH LibAOmega6Q5R22C01.ok112

def hc114 : HCert := HCert.base LibAOmega6Q5R22C01.c114
theorem hok114 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨54, none, 1, none⟩] hc114 = true := base_okH LibAOmega6Q5R22C01.ok114

def hc116 : HCert := HCert.base LibAOmega6Q5R22C01.c116
theorem hok116 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨54, none, 1, none⟩] hc116 = true := base_okH LibAOmega6Q5R22C01.ok116

def hc118 : HCert := HCert.base LibAOmega6Q5R22C01.c118
theorem hok118 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨197, (some 197), 1, none⟩, ⟨54, none, 1, none⟩] hc118 = true := base_okH LibAOmega6Q5R22C01.ok118

def hc120 : HCert := HCert.base LibAOmega6Q5R22C01.c120
theorem hok120 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨54, none, 1, none⟩] hc120 = true := base_okH LibAOmega6Q5R22C01.ok120

def hc122 : HCert := HCert.base LibAOmega6Q5R22C01.c122
theorem hok122 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨199, (some 209), 1, none⟩, ⟨54, none, 1, none⟩] hc122 = true := base_okH LibAOmega6Q5R22C01.ok122

def hc124 : HCert := HCert.base LibAOmega6Q5R22C01.c124
theorem hok124 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨210, (some 210), 1, none⟩, ⟨54, none, 1, none⟩] hc124 = true := base_okH LibAOmega6Q5R22C01.ok124

def hc126 : HCert := HCert.base LibAOmega6Q5R22C01.c126
theorem hok126 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨211, (some 221), 1, none⟩, ⟨54, none, 1, none⟩] hc126 = true := base_okH LibAOmega6Q5R22C01.ok126

def hc128 : HCert := HCert.base LibAOmega6Q5R22C01.c128
theorem hok128 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨222, (some 222), 1, none⟩, ⟨54, none, 1, none⟩] hc128 = true := base_okH LibAOmega6Q5R22C01.ok128

def hc130 : HCert := HCert.base LibAOmega6Q5R22C01.c130
theorem hok130 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨223, (some 225), 1, none⟩, ⟨54, none, 1, none⟩] hc130 = true := base_okH LibAOmega6Q5R22C01.ok130

def hc132 : HCert := HCert.base LibAOmega6Q5R22C01.c132
theorem hok132 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨54, none, 1, none⟩] hc132 = true := base_okH LibAOmega6Q5R22C01.ok132

def hc134 : HCert := HCert.base LibAOmega6Q5R22C01.c134
theorem hok134 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨227, (some 227), 1, none⟩, ⟨54, none, 1, none⟩] hc134 = true := base_okH LibAOmega6Q5R22C01.ok134

def hc136 : HCert := HCert.base LibAOmega6Q5R22C01.c136
theorem hok136 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨228, (some 228), 1, none⟩, ⟨54, none, 1, none⟩] hc136 = true := base_okH LibAOmega6Q5R22C01.ok136

def hc138 : HCert := HCert.base LibAOmega6Q5R22C01.c138
theorem hok138 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨229, (some 231), 1, none⟩, ⟨54, none, 1, none⟩] hc138 = true := base_okH LibAOmega6Q5R22C01.ok138

def hc140 : HCert := HCert.base LibAOmega6Q5R22C01.c140
theorem hok140 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨54, none, 1, none⟩] hc140 = true := base_okH LibAOmega6Q5R22C01.ok140

def hc142 : HCert := HCert.base LibAOmega6Q5R22C01.c142
theorem hok142 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨233, (some 237), 1, none⟩, ⟨54, none, 1, none⟩] hc142 = true := base_okH LibAOmega6Q5R22C01.ok142

def hc144 : HCert := HCert.base LibAOmega6Q5R22C01.c144
theorem hok144 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨54, none, 1, none⟩] hc144 = true := base_okH LibAOmega6Q5R22C01.ok144

def hc146 : HCert := HCert.base LibAOmega6Q5R22C01.c146
theorem hok146 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨239, (some 239), 1, none⟩, ⟨54, none, 1, none⟩] hc146 = true := base_okH LibAOmega6Q5R22C01.ok146

def hc148 : HCert := HCert.base LibAOmega6Q5R22C01.c148
theorem hok148 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨54, none, 1, none⟩] hc148 = true := base_okH LibAOmega6Q5R22C01.ok148

def hc150 : HCert := HCert.base LibAOmega6Q5R22C01.c150
theorem hok150 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨241, (some 249), 1, none⟩, ⟨54, none, 1, none⟩] hc150 = true := base_okH LibAOmega6Q5R22C01.ok150

def hc152 : HCert := HCert.base LibAOmega6Q5R22C01.c152
theorem hok152 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨54, none, 1, none⟩] hc152 = true := base_okH LibAOmega6Q5R22C01.ok152

def hc154 : HCert := HCert.base LibAOmega6Q5R22C01.c154
theorem hok154 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨251, (some 255), 1, none⟩, ⟨54, none, 1, none⟩] hc154 = true := base_okH LibAOmega6Q5R22C01.ok154

def hc156 : HCert := HCert.base LibAOmega6Q5R22C01.c156
theorem hok156 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨256, (some 256), 1, none⟩, ⟨54, none, 1, none⟩] hc156 = true := base_okH LibAOmega6Q5R22C01.ok156

def hc158 : HCert := HCert.base LibAOmega6Q5R22C01.c158
theorem hok158 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨257, (some 261), 1, none⟩, ⟨54, none, 1, none⟩] hc158 = true := base_okH LibAOmega6Q5R22C01.ok158

def hc160 : HCert := HCert.base LibAOmega6Q5R22C01.c160
theorem hok160 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨54, none, 1, none⟩] hc160 = true := base_okH LibAOmega6Q5R22C01.ok160

def hc162 : HCert := HCert.base LibAOmega6Q5R22C01.c162
theorem hok162 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨263, (some 267), 1, none⟩, ⟨54, none, 1, none⟩] hc162 = true := base_okH LibAOmega6Q5R22C01.ok162

def hc164 : HCert := HCert.base LibAOmega6Q5R22C01.c164
theorem hok164 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨54, none, 1, none⟩] hc164 = true := base_okH LibAOmega6Q5R22C01.ok164

def hc166 : HCert := HCert.base LibAOmega6Q5R22C01.c166
theorem hok166 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨269, (some 269), 1, none⟩, ⟨54, none, 1, none⟩] hc166 = true := base_okH LibAOmega6Q5R22C01.ok166

def hc168 : HCert := HCert.base LibAOmega6Q5R22C01.c168
theorem hok168 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨270, (some 270), 1, none⟩, ⟨54, none, 1, none⟩] hc168 = true := base_okH LibAOmega6Q5R22C01.ok168

def hc170 : HCert := HCert.base LibAOmega6Q5R22C01.c170
theorem hok170 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨271, (some 275), 1, none⟩, ⟨54, none, 1, none⟩] hc170 = true := base_okH LibAOmega6Q5R22C01.ok170

def hc172 : HCert := HCert.base LibAOmega6Q5R22C01.c172
theorem hok172 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨276, (some 276), 1, none⟩, ⟨54, none, 1, none⟩] hc172 = true := base_okH LibAOmega6Q5R22C01.ok172

def hc174 : HCert := HCert.base LibAOmega6Q5R22C01.c174
theorem hok174 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨277, (some 279), 1, none⟩, ⟨54, none, 1, none⟩] hc174 = true := base_okH LibAOmega6Q5R22C01.ok174

def hc176 : HCert := HCert.base LibAOmega6Q5R22C01.c176
theorem hok176 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨280, (some 280), 1, none⟩, ⟨54, none, 1, none⟩] hc176 = true := base_okH LibAOmega6Q5R22C01.ok176

def hc178 : HCert := HCert.base LibAOmega6Q5R22C01.c178
theorem hok178 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨281, (some 281), 1, none⟩, ⟨54, none, 1, none⟩] hc178 = true := base_okH LibAOmega6Q5R22C01.ok178

def hc182 : HCert := HCert.base LibAOmega6Q5R22C01.c182
theorem hok182 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨282, (some 282), 1, none⟩, ⟨283, (some 291), 1, none⟩] hc182 = true := base_okH LibAOmega6Q5R22C01.ok182

def hc184 : HCert := HCert.base LibAOmega6Q5R22C01.c184
theorem hok184 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨282, (some 282), 1, none⟩, ⟨292, none, 1, none⟩] hc184 = true := base_okH LibAOmega6Q5R22C01.ok184

def hc186 : HCert := HCert.base LibAOmega6Q5R22C01.c186
theorem hok186 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨282, (some 282), 1, (some 1)⟩, ⟨292, none, 1, none⟩] hc186 = true := base_okH LibAOmega6Q5R22C01.ok186

def hc188 : HCert := HCert.base LibAOmega6Q5R22C01.c188
theorem hok188 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] hc188 = true := base_okH LibAOmega6Q5R22C01.ok188

def hc190 : HCert := HCert.base LibAOmega6Q5R22C01.c190
theorem hok190 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨52, (some 52), 1, none⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] hc190 = true := base_okH LibAOmega6Q5R22C01.ok190

def hc194 : HCert := HCert.base LibAOmega6Q5R22C01.c194
theorem hok194 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨12, (some 12), 2, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] hc194 = true := base_okH LibAOmega6Q5R22C01.ok194

def hc196 : HCert := HCert.base LibAOmega6Q5R22C01.c196
theorem hok196 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 3, (some 3)⟩, ⟨12, (some 12), 2, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] hc196 = true := base_okH LibAOmega6Q5R22C01.ok196

def hc198 : HCert := HCert.base LibAOmega6Q5R22C01.c198
theorem hok198 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] hc198 = true := base_okH LibAOmega6Q5R22C01.ok198

def hc200 : HCert := HCert.base LibAOmega6Q5R22C01.c200
theorem hok200 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 3, (some 3)⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] hc200 = true := base_okH LibAOmega6Q5R22C01.ok200

def hc202 : HCert := HCert.base LibAOmega6Q5R22C01.c202
theorem hok202 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 4, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 2, (some 2)⟩, ⟨292, none, 1, none⟩] hc202 = true := base_okH LibAOmega6Q5R22C01.ok202

def hc204 : HCert := HCert.base LibAOmega6Q5R22C01.c204
theorem hok204 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 4, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 3, (some 3)⟩, ⟨292, none, 1, none⟩] hc204 = true := base_okH LibAOmega6Q5R22C01.ok204

def hc206 : HCert := HCert.base LibAOmega6Q5R22C01.c206
theorem hok206 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, (some 4)⟩, ⟨12, (some 12), 4, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 4, none⟩, ⟨292, none, 1, none⟩] hc206 = true := base_okH LibAOmega6Q5R22C01.ok206

def hc208 : HCert := HCert.base LibAOmega6Q5R22C01.c208
theorem hok208 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 4, (some 4)⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 4, none⟩, ⟨292, none, 1, none⟩] hc208 = true := base_okH LibAOmega6Q5R22C01.ok208

def hc210 : HCert := HCert.base LibAOmega6Q5R22C01.c210
theorem hok210 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 5, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 4, (some 4)⟩, ⟨292, none, 1, none⟩] hc210 = true := base_okH LibAOmega6Q5R22C01.ok210

def hc212 : HCert := HCert.base LibAOmega6Q5R22C01.c212
theorem hok212 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 5, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 5, (some 5)⟩, ⟨292, none, 1, none⟩] hc212 = true := base_okH LibAOmega6Q5R22C01.ok212

def hc214 : HCert := HCert.base LibAOmega6Q5R22C01.c214
theorem hok214 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨12, (some 12), 5, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 6, none⟩, ⟨292, none, 1, none⟩] hc214 = true := base_okH LibAOmega6Q5R22C01.ok214

def hc216 : HCert := HCert.base LibAOmega6Q5R22C01.c216
theorem hok216 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 6, none⟩, ⟨12, (some 12), 5, (some 5)⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 6, none⟩, ⟨292, none, 1, none⟩] hc216 = true := base_okH LibAOmega6Q5R22C01.ok216

def hc218 : HCert := HCert.base LibAOmega6Q5R22C01.c218
theorem hok218 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨12, (some 12), 6, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 6, none⟩, ⟨292, none, 1, none⟩] hc218 = true := base_okH LibAOmega6Q5R22C01.ok218

def hc220 : HCert := HCert.base LibAOmega6Q5R22C01.c220
theorem hok220 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨12, (some 12), 6, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 6, none⟩, ⟨292, none, 1, none⟩] hc220 = true := base_okH LibAOmega6Q5R22C01.ok220

def hc222 : HCert := HCert.base LibAOmega6Q5R22C01.c222
theorem hok222 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 6, (some 6)⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 6, none⟩, ⟨292, none, 1, none⟩] hc222 = true := base_okH LibAOmega6Q5R22C01.ok222

def hc224 : HCert := HCert.base LibAOmega6Q5R22C01.c224
theorem hok224 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 7, (some 7)⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 6, none⟩, ⟨292, none, 1, none⟩] hc224 = true := base_okH LibAOmega6Q5R22C01.ok224

def hc226 : HCert := HCert.base LibAOmega6Q5R22C01.c226
theorem hok226 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 6, (some 6)⟩, ⟨292, none, 1, none⟩] hc226 = true := base_okH LibAOmega6Q5R22C01.ok226

def hc228 : HCert := HCert.base LibAOmega6Q5R22C01.c228
theorem hok228 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 7, (some 7)⟩, ⟨292, none, 1, none⟩] hc228 = true := base_okH LibAOmega6Q5R22C01.ok228

def hc230 : HCert := HCert.base LibAOmega6Q5R22C01.c230
theorem hok230 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨292, (some 585), 1, none⟩] hc230 = true := base_okH LibAOmega6Q5R22C01.ok230

def hc232 : HCert := HCert.base LibAOmega6Q5R22C01.c232
theorem hok232 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨586, (some 1173), 1, none⟩] hc232 = true := base_okH LibAOmega6Q5R22C01.ok232

def hc234 : HCert := HCert.base LibAOmega6Q5R22C01.c234
theorem hok234 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨1174, (some 1179), 1, none⟩] hc234 = true := base_okH LibAOmega6Q5R22C01.ok234

def hc236 : HCert := HCert.base LibAOmega6Q5R22C01.c236
theorem hok236 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨1180, (some 2361), 1, none⟩] hc236 = true := base_okH LibAOmega6Q5R22C01.ok236

def hc238 : HCert := HCert.base LibAOmega6Q5R22C01.c238
theorem hok238 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨2362, (some 2369), 1, none⟩] hc238 = true := base_okH LibAOmega6Q5R22C01.ok238

def hc240 : HCert := HCert.base LibAOmega6Q5R22C01.c240
theorem hok240 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨2370, (some 4741), 1, none⟩] hc240 = true := base_okH LibAOmega6Q5R22C01.ok240

def hc242 : HCert := HCert.base LibAOmega6Q5R22C01.c242
theorem hok242 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨4742, (some 4749), 1, none⟩] hc242 = true := base_okH LibAOmega6Q5R22C01.ok242

def hc244 : HCert := HCert.base LibAOmega6Q5R22C01.c244
theorem hok244 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨4750, (some 9501), 1, none⟩] hc244 = true := base_okH LibAOmega6Q5R22C01.ok244

def hc246 : HCert := HCert.base LibAOmega6Q5R22C01.c246
theorem hok246 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨9502, (some 9509), 1, none⟩] hc246 = true := base_okH LibAOmega6Q5R22C01.ok246

def hc248 : HCert := HCert.base LibAOmega6Q5R22C01.c248
theorem hok248 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨9510, (some 19021), 1, none⟩] hc248 = true := base_okH LibAOmega6Q5R22C01.ok248

def hc250 : HCert := HCert.base LibAOmega6Q5R22C01.c250
theorem hok250 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨19022, (some 19029), 1, none⟩] hc250 = true := base_okH LibAOmega6Q5R22C01.ok250

def hc252 : HCert := HCert.base LibAOmega6Q5R22C01.c252
theorem hok252 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨19030, (some 38061), 1, none⟩] hc252 = true := base_okH LibAOmega6Q5R22C01.ok252

def hc254 : HCert := HCert.base LibAOmega6Q5R22C01.c254
theorem hok254 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨38062, (some 38067), 1, none⟩] hc254 = true := base_okH LibAOmega6Q5R22C01.ok254

def hc256 : HCert := HCert.base LibAOmega6Q5R22C01.c256
theorem hok256 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨38068, (some 76137), 1, none⟩] hc256 = true := base_okH LibAOmega6Q5R22C01.ok256

def hc258 : HCert := HCert.base LibAOmega6Q5R22C01.c258
theorem hok258 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨76138, (some 76145), 1, none⟩] hc258 = true := base_okH LibAOmega6Q5R22C01.ok258

def hc260 : HCert := HCert.base LibAOmega6Q5R22C01.c260
theorem hok260 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨76146, (some 152293), 1, none⟩] hc260 = true := base_okH LibAOmega6Q5R22C01.ok260

def hc262 : HCert := HCert.base LibAOmega6Q5R22C01.c262
theorem hok262 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨152294, (some 152295), 1, none⟩] hc262 = true := base_okH LibAOmega6Q5R22C01.ok262

def hc268 : HCert := HCert.base LibAOmega6Q5R22C01.c268
theorem hok268 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨152296, (some 190361), 1, none⟩] hc268 = true := base_okH LibAOmega6Q5R22C01.ok268

def hc270 : HCert := HCert.base LibAOmega6Q5R22C01.c270
theorem hok270 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨190362, (some 190365), 1, none⟩] hc270 = true := base_okH LibAOmega6Q5R22C01.ok270

def hc272 : HCert := HCert.base LibAOmega6Q5R22C01.c272
theorem hok272 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨190366, (some 209396), 1, none⟩] hc272 = true := base_okH LibAOmega6Q5R22C01.ok272

def hc274 : HCert := HCert.base LibAOmega6Q5R22C01.c274
theorem hok274 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨209397, (some 209399), 1, none⟩] hc274 = true := base_okH LibAOmega6Q5R22C01.ok274

def hc276 : HCert := HCert.base LibAOmega6Q5R22C02.c276
theorem hok276 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨209400, (some 218913), 1, none⟩] hc276 = true := base_okH LibAOmega6Q5R22C02.ok276

def hc277 : HCert := HCert.base LibAOmega6Q5R22C03.c277
theorem hok277 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨218914, (some 228426), 1, none⟩] hc277 = true := base_okH LibAOmega6Q5R22C03.ok277

def hc278 : HCert := HCert.base LibAOmega6Q5R22C03.c278
theorem hok278 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨228427, (some 228428), 1, none⟩] hc278 = true := base_okH LibAOmega6Q5R22C03.ok278

def hc280 : HCert := HCert.base LibAOmega6Q5R22C03.c280
theorem hok280 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨228429, (some 228441), 1, none⟩] hc280 = true := base_okH LibAOmega6Q5R22C03.ok280

def hc286 : HCert := HCert.base LibAOmega6Q5R22C04.c286
theorem hok286 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨228442, (some 237952), 1, none⟩] hc286 = true := base_okH LibAOmega6Q5R22C04.ok286

def hc287 : HCert := HCert.base LibAOmega6Q5R22C05.c287
theorem hok287 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨237953, (some 247462), 1, none⟩] hc287 = true := base_okH LibAOmega6Q5R22C05.ok287

def hc288 : HCert := HCert.base LibAOmega6Q5R22C05.c288
theorem hok288 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨247463, (some 247466), 1, none⟩] hc288 = true := base_okH LibAOmega6Q5R22C05.ok288

def hc289 : HCert := HCert.base LibAOmega6Q5R22C05.c289
theorem hok289 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨247467, (some 266490), 1, none⟩] hc289 = true := base_okH LibAOmega6Q5R22C05.ok289

def hc290 : HCert := HCert.base LibAOmega6Q5R22C05.c290
theorem hok290 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨266491, (some 266501), 1, none⟩] hc290 = true := base_okH LibAOmega6Q5R22C05.ok290

def hc291 : HCert := HCert.base LibAOmega6Q5R22C05.c291
theorem hok291 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨266502, (some 304560), 1, none⟩] hc291 = true := base_okH LibAOmega6Q5R22C05.ok291

def hc292 : HCert := HCert.base LibAOmega6Q5R22C05.c292
theorem hok292 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨304561, (some 304593), 1, none⟩] hc292 = true := base_okH LibAOmega6Q5R22C05.ok292

def hc293 : HCert := HCert.base LibAOmega6Q5R22C05.c293
theorem hok293 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨304594, none, 1, none⟩] hc293 = true := base_okH LibAOmega6Q5R22C05.ok293

def hc294 : HCert := HCert.base LibAOmega6Q5R22C05.c294
theorem hok294 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] hc294 = true := base_okH LibAOmega6Q5R22C05.ok294

def hc295 : HCert := HCert.base LibAOmega6Q5R22C05.c295
theorem hok295 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨52, (some 52), 2, none⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] hc295 = true := base_okH LibAOmega6Q5R22C05.ok295

def hc296 : HCert := HCert.base LibAOmega6Q5R22C06.c296
theorem hok296 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨283, none, 1, none⟩, ⟨54, none, 1, none⟩] hc296 = true := base_okH LibAOmega6Q5R22C06.ok296

def hc80 : HCert := HCert.hole
theorem hok80 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨151, none, 1, none⟩] hc80 = true := hole_okH (by decide)

def hc79 : HCert := HCert.tight 4 hc80
theorem hok79 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨54, none, 1, none⟩] hc79 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨54, none, 1, none⟩] 4 hc80 (by decide) hok80

def hc275 : HCert := HCert.splitP 5 218913 hc276 hc277
theorem hok275 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨209400, (some 228426), 1, none⟩] hc275 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨209400, (some 228426), 1, none⟩] 5 218913 hc276 hc277 (by decide) hok276 hok277

def hc273 : HCert := HCert.splitP 5 209399 hc274 hc275
theorem hok273 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨209397, (some 228426), 1, none⟩] hc273 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨209397, (some 228426), 1, none⟩] 5 209399 hc274 hc275 (by decide) hok274 hok275

def hc271 : HCert := HCert.splitP 5 209396 hc272 hc273
theorem hok271 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨190366, (some 228426), 1, none⟩] hc271 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨190366, (some 228426), 1, none⟩] 5 209396 hc272 hc273 (by decide) hok272 hok273

def hc269 : HCert := HCert.splitP 5 190365 hc270 hc271
theorem hok269 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨190362, (some 228426), 1, none⟩] hc269 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨190362, (some 228426), 1, none⟩] 5 190365 hc270 hc271 (by decide) hok270 hok271

def hc267 : HCert := HCert.splitP 5 190361 hc268 hc269
theorem hok267 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨152296, (some 228426), 1, none⟩] hc267 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨152296, (some 228426), 1, none⟩] 5 190361 hc268 hc269 (by decide) hok268 hok269

def hc266 : HCert := HCert.splitP 5 228426 hc267 hc278
theorem hok266 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨152296, (some 228428), 1, none⟩] hc266 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨152296, (some 228428), 1, none⟩] 5 228426 hc267 hc278 (by decide) hok267 hok278

def hc285 : HCert := HCert.splitP 5 237952 hc286 hc287
theorem hok285 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨228442, (some 247462), 1, none⟩] hc285 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨228442, (some 247462), 1, none⟩] 5 237952 hc286 hc287 (by decide) hok286 hok287

def hc284 : HCert := HCert.splitP 5 247462 hc285 hc288
theorem hok284 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨228442, (some 247466), 1, none⟩] hc284 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨228442, (some 247466), 1, none⟩] 5 247462 hc285 hc288 (by decide) hok285 hok288

def hc283 : HCert := HCert.splitP 5 247466 hc284 hc289
theorem hok283 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨228442, (some 266490), 1, none⟩] hc283 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨228442, (some 266490), 1, none⟩] 5 247466 hc284 hc289 (by decide) hok284 hok289

def hc282 : HCert := HCert.splitP 5 266490 hc283 hc290
theorem hok282 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨228442, (some 266501), 1, none⟩] hc282 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨228442, (some 266501), 1, none⟩] 5 266490 hc283 hc290 (by decide) hok283 hok290

def hc281 : HCert := HCert.splitP 5 266501 hc282 hc291
theorem hok281 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨228442, (some 304560), 1, none⟩] hc281 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨228442, (some 304560), 1, none⟩] 5 266501 hc282 hc291 (by decide) hok282 hok291

def hc279 : HCert := HCert.splitP 5 228441 hc280 hc281
theorem hok279 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨228429, (some 304560), 1, none⟩] hc279 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨228429, (some 304560), 1, none⟩] 5 228441 hc280 hc281 (by decide) hok280 hok281

def hc265 : HCert := HCert.splitP 5 228428 hc266 hc279
theorem hok265 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨152296, (some 304560), 1, none⟩] hc265 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨152296, (some 304560), 1, none⟩] 5 228428 hc266 hc279 (by decide) hok266 hok279

def hc264 : HCert := HCert.splitP 5 304560 hc265 hc292
theorem hok264 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨152296, (some 304593), 1, none⟩] hc264 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨152296, (some 304593), 1, none⟩] 5 304560 hc265 hc292 (by decide) hok265 hok292

def hc263 : HCert := HCert.splitP 5 304593 hc264 hc293
theorem hok263 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨152296, none, 1, none⟩] hc263 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨152296, none, 1, none⟩] 5 304593 hc264 hc293 (by decide) hok264 hok293

def hc261 : HCert := HCert.splitP 5 152295 hc262 hc263
theorem hok261 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨152294, none, 1, none⟩] hc261 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨152294, none, 1, none⟩] 5 152295 hc262 hc263 (by decide) hok262 hok263

def hc259 : HCert := HCert.splitP 5 152293 hc260 hc261
theorem hok259 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨76146, none, 1, none⟩] hc259 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨76146, none, 1, none⟩] 5 152293 hc260 hc261 (by decide) hok260 hok261

def hc257 : HCert := HCert.splitP 5 76145 hc258 hc259
theorem hok257 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨76138, none, 1, none⟩] hc257 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨76138, none, 1, none⟩] 5 76145 hc258 hc259 (by decide) hok258 hok259

def hc255 : HCert := HCert.splitP 5 76137 hc256 hc257
theorem hok255 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨38068, none, 1, none⟩] hc255 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨38068, none, 1, none⟩] 5 76137 hc256 hc257 (by decide) hok256 hok257

def hc253 : HCert := HCert.splitP 5 38067 hc254 hc255
theorem hok253 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨38062, none, 1, none⟩] hc253 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨38062, none, 1, none⟩] 5 38067 hc254 hc255 (by decide) hok254 hok255

def hc251 : HCert := HCert.splitP 5 38061 hc252 hc253
theorem hok251 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨19030, none, 1, none⟩] hc251 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨19030, none, 1, none⟩] 5 38061 hc252 hc253 (by decide) hok252 hok253

def hc249 : HCert := HCert.splitP 5 19029 hc250 hc251
theorem hok249 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨19022, none, 1, none⟩] hc249 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨19022, none, 1, none⟩] 5 19029 hc250 hc251 (by decide) hok250 hok251

def hc247 : HCert := HCert.splitP 5 19021 hc248 hc249
theorem hok247 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨9510, none, 1, none⟩] hc247 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨9510, none, 1, none⟩] 5 19021 hc248 hc249 (by decide) hok248 hok249

def hc245 : HCert := HCert.splitP 5 9509 hc246 hc247
theorem hok245 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨9502, none, 1, none⟩] hc245 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨9502, none, 1, none⟩] 5 9509 hc246 hc247 (by decide) hok246 hok247

def hc243 : HCert := HCert.splitP 5 9501 hc244 hc245
theorem hok243 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨4750, none, 1, none⟩] hc243 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨4750, none, 1, none⟩] 5 9501 hc244 hc245 (by decide) hok244 hok245

def hc241 : HCert := HCert.splitP 5 4749 hc242 hc243
theorem hok241 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨4742, none, 1, none⟩] hc241 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨4742, none, 1, none⟩] 5 4749 hc242 hc243 (by decide) hok242 hok243

def hc239 : HCert := HCert.splitP 5 4741 hc240 hc241
theorem hok239 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨2370, none, 1, none⟩] hc239 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨2370, none, 1, none⟩] 5 4741 hc240 hc241 (by decide) hok240 hok241

def hc237 : HCert := HCert.splitP 5 2369 hc238 hc239
theorem hok237 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨2362, none, 1, none⟩] hc237 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨2362, none, 1, none⟩] 5 2369 hc238 hc239 (by decide) hok238 hok239

def hc235 : HCert := HCert.splitP 5 2361 hc236 hc237
theorem hok235 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨1180, none, 1, none⟩] hc235 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨1180, none, 1, none⟩] 5 2361 hc236 hc237 (by decide) hok236 hok237

def hc233 : HCert := HCert.splitP 5 1179 hc234 hc235
theorem hok233 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨1174, none, 1, none⟩] hc233 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨1174, none, 1, none⟩] 5 1179 hc234 hc235 (by decide) hok234 hok235

def hc231 : HCert := HCert.splitP 5 1173 hc232 hc233
theorem hok231 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨586, none, 1, none⟩] hc231 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨586, none, 1, none⟩] 5 1173 hc232 hc233 (by decide) hok232 hok233

def hc229 : HCert := HCert.splitP 5 585 hc230 hc231
theorem hok229 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨292, none, 1, none⟩] hc229 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 8, none⟩, ⟨292, none, 1, none⟩] 5 585 hc230 hc231 (by decide) hok230 hok231

def hc227 : HCert := HCert.splitE 4 7 hc228 hc229
theorem hok227 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 7, none⟩, ⟨292, none, 1, none⟩] hc227 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 7, none⟩, ⟨292, none, 1, none⟩] 4 7 hc228 hc229 (by decide) hok228 hok229

def hc225 : HCert := HCert.splitE 4 6 hc226 hc227
theorem hok225 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 6, none⟩, ⟨292, none, 1, none⟩] hc225 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 8, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 6, none⟩, ⟨292, none, 1, none⟩] 4 6 hc226 hc227 (by decide) hok226 hok227

def hc223 : HCert := HCert.splitE 2 7 hc224 hc225
theorem hok223 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 7, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 6, none⟩, ⟨292, none, 1, none⟩] hc223 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 7, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 6, none⟩, ⟨292, none, 1, none⟩] 2 7 hc224 hc225 (by decide) hok224 hok225

def hc221 : HCert := HCert.splitE 2 6 hc222 hc223
theorem hok221 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 6, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 6, none⟩, ⟨292, none, 1, none⟩] hc221 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 6, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 6, none⟩, ⟨292, none, 1, none⟩] 2 6 hc222 hc223 (by decide) hok222 hok223

def hc219 : HCert := HCert.splitE 1 7 hc220 hc221
theorem hok219 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 7, none⟩, ⟨12, (some 12), 6, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 6, none⟩, ⟨292, none, 1, none⟩] hc219 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 7, none⟩, ⟨12, (some 12), 6, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 6, none⟩, ⟨292, none, 1, none⟩] 1 7 hc220 hc221 (by decide) hok220 hok221

def hc217 : HCert := HCert.splitE 1 6 hc218 hc219
theorem hok217 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 6, none⟩, ⟨12, (some 12), 6, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 6, none⟩, ⟨292, none, 1, none⟩] hc217 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 6, none⟩, ⟨12, (some 12), 6, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 6, none⟩, ⟨292, none, 1, none⟩] 1 6 hc218 hc219 (by decide) hok218 hok219

def hc215 : HCert := HCert.splitE 2 5 hc216 hc217
theorem hok215 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 6, none⟩, ⟨12, (some 12), 5, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 6, none⟩, ⟨292, none, 1, none⟩] hc215 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 6, none⟩, ⟨12, (some 12), 5, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 6, none⟩, ⟨292, none, 1, none⟩] 2 5 hc216 hc217 (by decide) hok216 hok217

def hc213 : HCert := HCert.splitE 1 5 hc214 hc215
theorem hok213 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 5, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 6, none⟩, ⟨292, none, 1, none⟩] hc213 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 5, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 6, none⟩, ⟨292, none, 1, none⟩] 1 5 hc214 hc215 (by decide) hok214 hok215

def hc211 : HCert := HCert.splitE 4 5 hc212 hc213
theorem hok211 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 5, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 5, none⟩, ⟨292, none, 1, none⟩] hc211 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 5, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 5, none⟩, ⟨292, none, 1, none⟩] 4 5 hc212 hc213 (by decide) hok212 hok213

def hc209 : HCert := HCert.splitE 4 4 hc210 hc211
theorem hok209 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 5, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 4, none⟩, ⟨292, none, 1, none⟩] hc209 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 5, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 4, none⟩, ⟨292, none, 1, none⟩] 4 4 hc210 hc211 (by decide) hok210 hok211

def hc207 : HCert := HCert.splitE 2 4 hc208 hc209
theorem hok207 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 4, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 4, none⟩, ⟨292, none, 1, none⟩] hc207 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 4, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 4, none⟩, ⟨292, none, 1, none⟩] 2 4 hc208 hc209 (by decide) hok208 hok209

def hc205 : HCert := HCert.splitE 1 4 hc206 hc207
theorem hok205 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 4, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 4, none⟩, ⟨292, none, 1, none⟩] hc205 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 4, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 4, none⟩, ⟨292, none, 1, none⟩] 1 4 hc206 hc207 (by decide) hok206 hok207

def hc203 : HCert := HCert.splitE 4 3 hc204 hc205
theorem hok203 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 4, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 3, none⟩, ⟨292, none, 1, none⟩] hc203 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 4, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 3, none⟩, ⟨292, none, 1, none⟩] 4 3 hc204 hc205 (by decide) hok204 hok205

def hc201 : HCert := HCert.splitE 4 2 hc202 hc203
theorem hok201 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 4, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] hc201 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 4, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] 4 2 hc202 hc203 (by decide) hok202 hok203

def hc199 : HCert := HCert.splitE 2 3 hc200 hc201
theorem hok199 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 3, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] hc199 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 3, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] 2 3 hc200 hc201 (by decide) hok200 hok201

def hc197 : HCert := HCert.splitE 2 2 hc198 hc199
theorem hok197 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 2, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] hc197 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 2, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] 2 2 hc198 hc199 (by decide) hok198 hok199

def hc195 : HCert := HCert.splitE 1 3 hc196 hc197
theorem hok195 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 3, none⟩, ⟨12, (some 12), 2, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] hc195 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 3, none⟩, ⟨12, (some 12), 2, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] 1 3 hc196 hc197 (by decide) hok196 hok197

def hc193 : HCert := HCert.splitE 1 2 hc194 hc195
theorem hok193 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] hc193 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] 1 2 hc194 hc195 (by decide) hok194 hok195

def hc192 : HCert := HCert.splitE 0 2 hc193 hc294
theorem hok192 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] hc192 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨52, (some 52), 1, (some 1)⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] 0 2 hc193 hc294 (by decide) hok193 hok294

def hc191 : HCert := HCert.splitE 3 1 hc192 hc295
theorem hok191 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨52, (some 52), 1, none⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] hc191 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨52, (some 52), 1, none⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] 3 1 hc192 hc295 (by decide) hok192 hok295

def hc189 : HCert := HCert.splitE 2 1 hc190 hc191
theorem hok189 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] hc189 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] 2 1 hc190 hc191 (by decide) hok190 hok191

def hc187 : HCert := HCert.splitE 1 1 hc188 hc189
theorem hok187 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] hc187 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨282, (some 282), 2, none⟩, ⟨292, none, 1, none⟩] 1 1 hc188 hc189 (by decide) hok188 hok189

def hc185 : HCert := HCert.splitE 4 1 hc186 hc187
theorem hok185 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨282, (some 282), 1, none⟩, ⟨292, none, 1, none⟩] hc185 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨282, (some 282), 1, none⟩, ⟨292, none, 1, none⟩] 4 1 hc186 hc187 (by decide) hok186 hok187

def hc183 : HCert := HCert.splitE 0 1 hc184 hc185
theorem hok183 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨282, (some 282), 1, none⟩, ⟨292, none, 1, none⟩] hc183 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨282, (some 282), 1, none⟩, ⟨292, none, 1, none⟩] 0 1 hc184 hc185 (by decide) hok184 hok185

def hc181 : HCert := HCert.splitP 5 291 hc182 hc183
theorem hok181 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨282, (some 282), 1, none⟩, ⟨283, none, 1, none⟩] hc181 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨282, (some 282), 1, none⟩, ⟨283, none, 1, none⟩] 5 291 hc182 hc183 (by decide) hok182 hok183

def hc180 : HCert := HCert.tight 4 hc181
theorem hok180 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨282, (some 282), 1, none⟩, ⟨54, none, 1, none⟩] hc180 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨282, (some 282), 1, none⟩, ⟨54, none, 1, none⟩] 4 hc181 (by decide) hok181

def hc179 : HCert := HCert.splitP 4 282 hc180 hc296
theorem hok179 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨282, none, 1, none⟩, ⟨54, none, 1, none⟩] hc179 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨282, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 282 hc180 hc296 (by decide) hok180 hok296

def hc177 : HCert := HCert.splitP 4 281 hc178 hc179
theorem hok177 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨281, none, 1, none⟩, ⟨54, none, 1, none⟩] hc177 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨281, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 281 hc178 hc179 (by decide) hok178 hok179

def hc175 : HCert := HCert.splitP 4 280 hc176 hc177
theorem hok175 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨280, none, 1, none⟩, ⟨54, none, 1, none⟩] hc175 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨280, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 280 hc176 hc177 (by decide) hok176 hok177

def hc173 : HCert := HCert.splitP 4 279 hc174 hc175
theorem hok173 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨277, none, 1, none⟩, ⟨54, none, 1, none⟩] hc173 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨277, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 279 hc174 hc175 (by decide) hok174 hok175

def hc171 : HCert := HCert.splitP 4 276 hc172 hc173
theorem hok171 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨276, none, 1, none⟩, ⟨54, none, 1, none⟩] hc171 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨276, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 276 hc172 hc173 (by decide) hok172 hok173

def hc169 : HCert := HCert.splitP 4 275 hc170 hc171
theorem hok169 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨271, none, 1, none⟩, ⟨54, none, 1, none⟩] hc169 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨271, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 275 hc170 hc171 (by decide) hok170 hok171

def hc167 : HCert := HCert.splitP 4 270 hc168 hc169
theorem hok167 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨270, none, 1, none⟩, ⟨54, none, 1, none⟩] hc167 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨270, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 270 hc168 hc169 (by decide) hok168 hok169

def hc165 : HCert := HCert.splitP 4 269 hc166 hc167
theorem hok165 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨269, none, 1, none⟩, ⟨54, none, 1, none⟩] hc165 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨269, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 269 hc166 hc167 (by decide) hok166 hok167

def hc163 : HCert := HCert.splitP 4 268 hc164 hc165
theorem hok163 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨268, none, 1, none⟩, ⟨54, none, 1, none⟩] hc163 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨268, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 268 hc164 hc165 (by decide) hok164 hok165

def hc161 : HCert := HCert.splitP 4 267 hc162 hc163
theorem hok161 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨263, none, 1, none⟩, ⟨54, none, 1, none⟩] hc161 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨263, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 267 hc162 hc163 (by decide) hok162 hok163

def hc159 : HCert := HCert.splitP 4 262 hc160 hc161
theorem hok159 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨262, none, 1, none⟩, ⟨54, none, 1, none⟩] hc159 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨262, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 262 hc160 hc161 (by decide) hok160 hok161

def hc157 : HCert := HCert.splitP 4 261 hc158 hc159
theorem hok157 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨257, none, 1, none⟩, ⟨54, none, 1, none⟩] hc157 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨257, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 261 hc158 hc159 (by decide) hok158 hok159

def hc155 : HCert := HCert.splitP 4 256 hc156 hc157
theorem hok155 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨256, none, 1, none⟩, ⟨54, none, 1, none⟩] hc155 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨256, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 256 hc156 hc157 (by decide) hok156 hok157

def hc153 : HCert := HCert.splitP 4 255 hc154 hc155
theorem hok153 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨251, none, 1, none⟩, ⟨54, none, 1, none⟩] hc153 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨251, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 255 hc154 hc155 (by decide) hok154 hok155

def hc151 : HCert := HCert.splitP 4 250 hc152 hc153
theorem hok151 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨250, none, 1, none⟩, ⟨54, none, 1, none⟩] hc151 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨250, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 250 hc152 hc153 (by decide) hok152 hok153

def hc149 : HCert := HCert.splitP 4 249 hc150 hc151
theorem hok149 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨241, none, 1, none⟩, ⟨54, none, 1, none⟩] hc149 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨241, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 249 hc150 hc151 (by decide) hok150 hok151

def hc147 : HCert := HCert.splitP 4 240 hc148 hc149
theorem hok147 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨240, none, 1, none⟩, ⟨54, none, 1, none⟩] hc147 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨240, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 240 hc148 hc149 (by decide) hok148 hok149

def hc145 : HCert := HCert.splitP 4 239 hc146 hc147
theorem hok145 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨239, none, 1, none⟩, ⟨54, none, 1, none⟩] hc145 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨239, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 239 hc146 hc147 (by decide) hok146 hok147

def hc143 : HCert := HCert.splitP 4 238 hc144 hc145
theorem hok143 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨238, none, 1, none⟩, ⟨54, none, 1, none⟩] hc143 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨238, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 238 hc144 hc145 (by decide) hok144 hok145

def hc141 : HCert := HCert.splitP 4 237 hc142 hc143
theorem hok141 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨233, none, 1, none⟩, ⟨54, none, 1, none⟩] hc141 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨233, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 237 hc142 hc143 (by decide) hok142 hok143

def hc139 : HCert := HCert.splitP 4 232 hc140 hc141
theorem hok139 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨232, none, 1, none⟩, ⟨54, none, 1, none⟩] hc139 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨232, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 232 hc140 hc141 (by decide) hok140 hok141

def hc137 : HCert := HCert.splitP 4 231 hc138 hc139
theorem hok137 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨229, none, 1, none⟩, ⟨54, none, 1, none⟩] hc137 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨229, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 231 hc138 hc139 (by decide) hok138 hok139

def hc135 : HCert := HCert.splitP 4 228 hc136 hc137
theorem hok135 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨228, none, 1, none⟩, ⟨54, none, 1, none⟩] hc135 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨228, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 228 hc136 hc137 (by decide) hok136 hok137

def hc133 : HCert := HCert.splitP 4 227 hc134 hc135
theorem hok133 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨227, none, 1, none⟩, ⟨54, none, 1, none⟩] hc133 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨227, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 227 hc134 hc135 (by decide) hok134 hok135

def hc131 : HCert := HCert.splitP 4 226 hc132 hc133
theorem hok131 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨226, none, 1, none⟩, ⟨54, none, 1, none⟩] hc131 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨226, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 226 hc132 hc133 (by decide) hok132 hok133

def hc129 : HCert := HCert.splitP 4 225 hc130 hc131
theorem hok129 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨223, none, 1, none⟩, ⟨54, none, 1, none⟩] hc129 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨223, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 225 hc130 hc131 (by decide) hok130 hok131

def hc127 : HCert := HCert.splitP 4 222 hc128 hc129
theorem hok127 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨222, none, 1, none⟩, ⟨54, none, 1, none⟩] hc127 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨222, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 222 hc128 hc129 (by decide) hok128 hok129

def hc125 : HCert := HCert.splitP 4 221 hc126 hc127
theorem hok125 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨211, none, 1, none⟩, ⟨54, none, 1, none⟩] hc125 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨211, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 221 hc126 hc127 (by decide) hok126 hok127

def hc123 : HCert := HCert.splitP 4 210 hc124 hc125
theorem hok123 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨210, none, 1, none⟩, ⟨54, none, 1, none⟩] hc123 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨210, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 210 hc124 hc125 (by decide) hok124 hok125

def hc121 : HCert := HCert.splitP 4 209 hc122 hc123
theorem hok121 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨199, none, 1, none⟩, ⟨54, none, 1, none⟩] hc121 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨199, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 209 hc122 hc123 (by decide) hok122 hok123

def hc119 : HCert := HCert.splitP 4 198 hc120 hc121
theorem hok119 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨198, none, 1, none⟩, ⟨54, none, 1, none⟩] hc119 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨198, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 198 hc120 hc121 (by decide) hok120 hok121

def hc117 : HCert := HCert.splitP 4 197 hc118 hc119
theorem hok117 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨197, none, 1, none⟩, ⟨54, none, 1, none⟩] hc117 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨197, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 197 hc118 hc119 (by decide) hok118 hok119

def hc115 : HCert := HCert.splitP 4 196 hc116 hc117
theorem hok115 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨196, none, 1, none⟩, ⟨54, none, 1, none⟩] hc115 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨196, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 196 hc116 hc117 (by decide) hok116 hok117

def hc113 : HCert := HCert.splitP 4 195 hc114 hc115
theorem hok113 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨193, none, 1, none⟩, ⟨54, none, 1, none⟩] hc113 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨193, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 195 hc114 hc115 (by decide) hok114 hok115

def hc111 : HCert := HCert.splitP 4 192 hc112 hc113
theorem hok111 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨192, none, 1, none⟩, ⟨54, none, 1, none⟩] hc111 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨192, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 192 hc112 hc113 (by decide) hok112 hok113

def hc109 : HCert := HCert.splitP 4 191 hc110 hc111
theorem hok109 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨191, none, 1, none⟩, ⟨54, none, 1, none⟩] hc109 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨191, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 191 hc110 hc111 (by decide) hok110 hok111

def hc107 : HCert := HCert.splitP 4 190 hc108 hc109
theorem hok107 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨190, none, 1, none⟩, ⟨54, none, 1, none⟩] hc107 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨190, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 190 hc108 hc109 (by decide) hok108 hok109

def hc105 : HCert := HCert.splitP 4 189 hc106 hc107
theorem hok105 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨181, none, 1, none⟩, ⟨54, none, 1, none⟩] hc105 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨181, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 189 hc106 hc107 (by decide) hok106 hok107

def hc103 : HCert := HCert.splitP 4 180 hc104 hc105
theorem hok103 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨180, none, 1, none⟩, ⟨54, none, 1, none⟩] hc103 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨180, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 180 hc104 hc105 (by decide) hok104 hok105

def hc101 : HCert := HCert.splitP 4 179 hc102 hc103
theorem hok101 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨179, none, 1, none⟩, ⟨54, none, 1, none⟩] hc101 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨179, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 179 hc102 hc103 (by decide) hok102 hok103

def hc99 : HCert := HCert.splitP 4 178 hc100 hc101
theorem hok99 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨178, none, 1, none⟩, ⟨54, none, 1, none⟩] hc99 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨178, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 178 hc100 hc101 (by decide) hok100 hok101

def hc97 : HCert := HCert.splitP 4 177 hc98 hc99
theorem hok97 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨173, none, 1, none⟩, ⟨54, none, 1, none⟩] hc97 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨173, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 177 hc98 hc99 (by decide) hok98 hok99

def hc95 : HCert := HCert.splitP 4 172 hc96 hc97
theorem hok95 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨172, none, 1, none⟩, ⟨54, none, 1, none⟩] hc95 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨172, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 172 hc96 hc97 (by decide) hok96 hok97

def hc93 : HCert := HCert.splitP 4 171 hc94 hc95
theorem hok93 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨167, none, 1, none⟩, ⟨54, none, 1, none⟩] hc93 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨167, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 171 hc94 hc95 (by decide) hok94 hok95

def hc91 : HCert := HCert.splitP 4 166 hc92 hc93
theorem hok91 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨166, none, 1, none⟩, ⟨54, none, 1, none⟩] hc91 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨166, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 166 hc92 hc93 (by decide) hok92 hok93

def hc89 : HCert := HCert.splitP 4 165 hc90 hc91
theorem hok89 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨163, none, 1, none⟩, ⟨54, none, 1, none⟩] hc89 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨163, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 165 hc90 hc91 (by decide) hok90 hok91

def hc87 : HCert := HCert.splitP 4 162 hc88 hc89
theorem hok87 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨162, none, 1, none⟩, ⟨54, none, 1, none⟩] hc87 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨162, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 162 hc88 hc89 (by decide) hok88 hok89

def hc85 : HCert := HCert.splitP 4 161 hc86 hc87
theorem hok85 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨157, none, 1, none⟩, ⟨54, none, 1, none⟩] hc85 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨157, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 161 hc86 hc87 (by decide) hok86 hok87

def hc83 : HCert := HCert.splitP 4 156 hc84 hc85
theorem hok83 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨156, none, 1, none⟩, ⟨54, none, 1, none⟩] hc83 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨156, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 156 hc84 hc85 (by decide) hok84 hok85

def hc81 : HCert := HCert.splitP 4 155 hc82 hc83
theorem hok81 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨151, none, 1, none⟩, ⟨54, none, 1, none⟩] hc81 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨151, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 155 hc82 hc83 (by decide) hok82 hok83

def hc78 : HCert := HCert.splitP 4 150 hc79 hc81
theorem hok78 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨150, none, 1, none⟩, ⟨54, none, 1, none⟩] hc78 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨150, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 150 hc79 hc81 (by decide) hok79 hok81

def hc76 : HCert := HCert.splitP 4 149 hc77 hc78
theorem hok76 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨149, none, 1, none⟩, ⟨54, none, 1, none⟩] hc76 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨149, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 149 hc77 hc78 (by decide) hok77 hok78

def hc74 : HCert := HCert.splitP 4 148 hc75 hc76
theorem hok74 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨148, none, 1, none⟩, ⟨54, none, 1, none⟩] hc74 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨148, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 148 hc75 hc76 (by decide) hok75 hok76

def hc72 : HCert := HCert.splitP 4 147 hc73 hc74
theorem hok72 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨139, none, 1, none⟩, ⟨54, none, 1, none⟩] hc72 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨139, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 147 hc73 hc74 (by decide) hok73 hok74

def hc70 : HCert := HCert.splitP 4 138 hc71 hc72
theorem hok70 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨138, none, 1, none⟩, ⟨54, none, 1, none⟩] hc70 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨138, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 138 hc71 hc72 (by decide) hok71 hok72

def hc68 : HCert := HCert.splitP 4 137 hc69 hc70
theorem hok68 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨137, none, 1, none⟩, ⟨54, none, 1, none⟩] hc68 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨137, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 137 hc69 hc70 (by decide) hok69 hok70

def hc66 : HCert := HCert.splitP 4 136 hc67 hc68
theorem hok66 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨136, none, 1, none⟩, ⟨54, none, 1, none⟩] hc66 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨136, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 136 hc67 hc68 (by decide) hok67 hok68

def hc64 : HCert := HCert.splitP 4 135 hc65 hc66
theorem hok64 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨131, none, 1, none⟩, ⟨54, none, 1, none⟩] hc64 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨131, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 135 hc65 hc66 (by decide) hok65 hok66

def hc62 : HCert := HCert.splitP 4 130 hc63 hc64
theorem hok62 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨130, none, 1, none⟩, ⟨54, none, 1, none⟩] hc62 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨130, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 130 hc63 hc64 (by decide) hok63 hok64

def hc60 : HCert := HCert.splitP 4 129 hc61 hc62
theorem hok60 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨127, none, 1, none⟩, ⟨54, none, 1, none⟩] hc60 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨127, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 129 hc61 hc62 (by decide) hok61 hok62

def hc58 : HCert := HCert.splitP 4 126 hc59 hc60
theorem hok58 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨126, none, 1, none⟩, ⟨54, none, 1, none⟩] hc58 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨126, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 126 hc59 hc60 (by decide) hok59 hok60

def hc56 : HCert := HCert.splitP 4 125 hc57 hc58
theorem hok56 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨113, none, 1, none⟩, ⟨54, none, 1, none⟩] hc56 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨113, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 125 hc57 hc58 (by decide) hok57 hok58

def hc54 : HCert := HCert.splitP 4 112 hc55 hc56
theorem hok54 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨112, none, 1, none⟩, ⟨54, none, 1, none⟩] hc54 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨112, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 112 hc55 hc56 (by decide) hok55 hok56

def hc52 : HCert := HCert.splitP 4 111 hc53 hc54
theorem hok52 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨109, none, 1, none⟩, ⟨54, none, 1, none⟩] hc52 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨109, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 111 hc53 hc54 (by decide) hok53 hok54

def hc50 : HCert := HCert.splitP 4 108 hc51 hc52
theorem hok50 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨108, none, 1, none⟩, ⟨54, none, 1, none⟩] hc50 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨108, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 108 hc51 hc52 (by decide) hok51 hok52

def hc48 : HCert := HCert.splitP 4 107 hc49 hc50
theorem hok48 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨107, none, 1, none⟩, ⟨54, none, 1, none⟩] hc48 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨107, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 107 hc49 hc50 (by decide) hok49 hok50

def hc46 : HCert := HCert.splitP 4 106 hc47 hc48
theorem hok46 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨106, none, 1, none⟩, ⟨54, none, 1, none⟩] hc46 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨106, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 106 hc47 hc48 (by decide) hok47 hok48

def hc44 : HCert := HCert.splitP 4 105 hc45 hc46
theorem hok44 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨103, none, 1, none⟩, ⟨54, none, 1, none⟩] hc44 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨103, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 105 hc45 hc46 (by decide) hok45 hok46

def hc42 : HCert := HCert.splitP 4 102 hc43 hc44
theorem hok42 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨102, none, 1, none⟩, ⟨54, none, 1, none⟩] hc42 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨102, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 102 hc43 hc44 (by decide) hok43 hok44

def hc40 : HCert := HCert.splitP 4 101 hc41 hc42
theorem hok40 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨101, none, 1, none⟩, ⟨54, none, 1, none⟩] hc40 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨101, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 101 hc41 hc42 (by decide) hok41 hok42

def hc38 : HCert := HCert.splitP 4 100 hc39 hc40
theorem hok38 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨100, none, 1, none⟩, ⟨54, none, 1, none⟩] hc38 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨100, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 100 hc39 hc40 (by decide) hok39 hok40

def hc36 : HCert := HCert.splitP 4 99 hc37 hc38
theorem hok36 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨97, none, 1, none⟩, ⟨54, none, 1, none⟩] hc36 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨97, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 99 hc37 hc38 (by decide) hok37 hok38

def hc34 : HCert := HCert.splitP 4 96 hc35 hc36
theorem hok34 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨96, none, 1, none⟩, ⟨54, none, 1, none⟩] hc34 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨96, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 96 hc35 hc36 (by decide) hok35 hok36

def hc32 : HCert := HCert.splitP 4 95 hc33 hc34
theorem hok32 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨89, none, 1, none⟩, ⟨54, none, 1, none⟩] hc32 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨89, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 95 hc33 hc34 (by decide) hok33 hok34

def hc30 : HCert := HCert.splitP 4 88 hc31 hc32
theorem hok30 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨88, none, 1, none⟩, ⟨54, none, 1, none⟩] hc30 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨88, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 88 hc31 hc32 (by decide) hok31 hok32

def hc28 : HCert := HCert.splitP 4 87 hc29 hc30
theorem hok28 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨83, none, 1, none⟩, ⟨54, none, 1, none⟩] hc28 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨83, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 87 hc29 hc30 (by decide) hok29 hok30

def hc26 : HCert := HCert.splitP 4 82 hc27 hc28
theorem hok26 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨82, none, 1, none⟩, ⟨54, none, 1, none⟩] hc26 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨82, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 82 hc27 hc28 (by decide) hok27 hok28

def hc24 : HCert := HCert.splitP 4 81 hc25 hc26
theorem hok24 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨79, none, 1, none⟩, ⟨54, none, 1, none⟩] hc24 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨79, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 81 hc25 hc26 (by decide) hok25 hok26

def hc22 : HCert := HCert.splitP 4 78 hc23 hc24
theorem hok22 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨78, none, 1, none⟩, ⟨54, none, 1, none⟩] hc22 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨78, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 78 hc23 hc24 (by decide) hok23 hok24

def hc20 : HCert := HCert.splitP 4 77 hc21 hc22
theorem hok20 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨73, none, 1, none⟩, ⟨54, none, 1, none⟩] hc20 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨73, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 77 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 4 72 hc19 hc20
theorem hok18 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨72, none, 1, none⟩, ⟨54, none, 1, none⟩] hc18 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨72, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 72 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 4 71 hc17 hc18
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨71, none, 1, none⟩, ⟨54, none, 1, none⟩] hc16 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨71, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 71 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 4 70 hc15 hc16
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨70, none, 1, none⟩, ⟨54, none, 1, none⟩] hc14 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨70, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 70 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 4 69 hc13 hc14
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨67, none, 1, none⟩, ⟨54, none, 1, none⟩] hc12 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨67, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 69 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 4 66 hc11 hc12
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨66, none, 1, none⟩, ⟨54, none, 1, none⟩] hc10 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨66, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 66 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 4 65 hc9 hc10
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨61, none, 1, none⟩, ⟨54, none, 1, none⟩] hc8 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨61, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 65 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 4 60 hc7 hc8
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨60, none, 1, none⟩, ⟨54, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨60, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 60 hc7 hc8 (by decide) hok7 hok8

def hc4 : HCert := HCert.splitP 4 59 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨59, none, 1, none⟩, ⟨54, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨59, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 59 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 4 58 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨58, none, 1, none⟩, ⟨54, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨58, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 58 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 4 57 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨54, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 57 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨54, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R22Box

#print axioms LibAOmega6Q5R22Box.cert_ok

#print axioms LibAOmega6Q5R22Box.hok1
#print axioms LibAOmega6Q5R22Box.hok3
#print axioms LibAOmega6Q5R22Box.hok5
#print axioms LibAOmega6Q5R22Box.hok7
#print axioms LibAOmega6Q5R22Box.hok9
#print axioms LibAOmega6Q5R22Box.hok11
#print axioms LibAOmega6Q5R22Box.hok13
#print axioms LibAOmega6Q5R22Box.hok15
#print axioms LibAOmega6Q5R22Box.hok17
#print axioms LibAOmega6Q5R22Box.hok19
#print axioms LibAOmega6Q5R22Box.hok21
#print axioms LibAOmega6Q5R22Box.hok23
#print axioms LibAOmega6Q5R22Box.hok25
#print axioms LibAOmega6Q5R22Box.hok27
#print axioms LibAOmega6Q5R22Box.hok29
#print axioms LibAOmega6Q5R22Box.hok31
#print axioms LibAOmega6Q5R22Box.hok33
#print axioms LibAOmega6Q5R22Box.hok35
#print axioms LibAOmega6Q5R22Box.hok37
#print axioms LibAOmega6Q5R22Box.hok39
#print axioms LibAOmega6Q5R22Box.hok41
#print axioms LibAOmega6Q5R22Box.hok43
#print axioms LibAOmega6Q5R22Box.hok45
#print axioms LibAOmega6Q5R22Box.hok47
#print axioms LibAOmega6Q5R22Box.hok49
#print axioms LibAOmega6Q5R22Box.hok51
#print axioms LibAOmega6Q5R22Box.hok53
#print axioms LibAOmega6Q5R22Box.hok55
#print axioms LibAOmega6Q5R22Box.hok57
#print axioms LibAOmega6Q5R22Box.hok59
#print axioms LibAOmega6Q5R22Box.hok61
#print axioms LibAOmega6Q5R22Box.hok63
#print axioms LibAOmega6Q5R22Box.hok65
#print axioms LibAOmega6Q5R22Box.hok67
#print axioms LibAOmega6Q5R22Box.hok69
#print axioms LibAOmega6Q5R22Box.hok71
#print axioms LibAOmega6Q5R22Box.hok73
#print axioms LibAOmega6Q5R22Box.hok75
#print axioms LibAOmega6Q5R22Box.hok77
#print axioms LibAOmega6Q5R22Box.hok82
#print axioms LibAOmega6Q5R22Box.hok84
#print axioms LibAOmega6Q5R22Box.hok86
#print axioms LibAOmega6Q5R22Box.hok88
#print axioms LibAOmega6Q5R22Box.hok90
#print axioms LibAOmega6Q5R22Box.hok92
#print axioms LibAOmega6Q5R22Box.hok94
#print axioms LibAOmega6Q5R22Box.hok96
#print axioms LibAOmega6Q5R22Box.hok98
#print axioms LibAOmega6Q5R22Box.hok100
#print axioms LibAOmega6Q5R22Box.hok102
#print axioms LibAOmega6Q5R22Box.hok104
#print axioms LibAOmega6Q5R22Box.hok106
#print axioms LibAOmega6Q5R22Box.hok108
#print axioms LibAOmega6Q5R22Box.hok110
#print axioms LibAOmega6Q5R22Box.hok112
#print axioms LibAOmega6Q5R22Box.hok114
#print axioms LibAOmega6Q5R22Box.hok116
#print axioms LibAOmega6Q5R22Box.hok118
#print axioms LibAOmega6Q5R22Box.hok120
#print axioms LibAOmega6Q5R22Box.hok122
#print axioms LibAOmega6Q5R22Box.hok124
#print axioms LibAOmega6Q5R22Box.hok126
#print axioms LibAOmega6Q5R22Box.hok128
#print axioms LibAOmega6Q5R22Box.hok130
#print axioms LibAOmega6Q5R22Box.hok132
#print axioms LibAOmega6Q5R22Box.hok134
#print axioms LibAOmega6Q5R22Box.hok136
#print axioms LibAOmega6Q5R22Box.hok138
#print axioms LibAOmega6Q5R22Box.hok140
#print axioms LibAOmega6Q5R22Box.hok142
#print axioms LibAOmega6Q5R22Box.hok144
#print axioms LibAOmega6Q5R22Box.hok146
#print axioms LibAOmega6Q5R22Box.hok148
#print axioms LibAOmega6Q5R22Box.hok150
#print axioms LibAOmega6Q5R22Box.hok152
#print axioms LibAOmega6Q5R22Box.hok154
#print axioms LibAOmega6Q5R22Box.hok156
#print axioms LibAOmega6Q5R22Box.hok158
#print axioms LibAOmega6Q5R22Box.hok160
#print axioms LibAOmega6Q5R22Box.hok162
#print axioms LibAOmega6Q5R22Box.hok164
#print axioms LibAOmega6Q5R22Box.hok166
#print axioms LibAOmega6Q5R22Box.hok168
#print axioms LibAOmega6Q5R22Box.hok170
#print axioms LibAOmega6Q5R22Box.hok172
#print axioms LibAOmega6Q5R22Box.hok174
#print axioms LibAOmega6Q5R22Box.hok176
#print axioms LibAOmega6Q5R22Box.hok178
#print axioms LibAOmega6Q5R22Box.hok182
#print axioms LibAOmega6Q5R22Box.hok184
#print axioms LibAOmega6Q5R22Box.hok186
#print axioms LibAOmega6Q5R22Box.hok188
#print axioms LibAOmega6Q5R22Box.hok190
#print axioms LibAOmega6Q5R22Box.hok194
#print axioms LibAOmega6Q5R22Box.hok196
#print axioms LibAOmega6Q5R22Box.hok198
#print axioms LibAOmega6Q5R22Box.hok200
#print axioms LibAOmega6Q5R22Box.hok202
#print axioms LibAOmega6Q5R22Box.hok204
#print axioms LibAOmega6Q5R22Box.hok206
#print axioms LibAOmega6Q5R22Box.hok208
#print axioms LibAOmega6Q5R22Box.hok210
#print axioms LibAOmega6Q5R22Box.hok212
#print axioms LibAOmega6Q5R22Box.hok214
#print axioms LibAOmega6Q5R22Box.hok216
#print axioms LibAOmega6Q5R22Box.hok218
#print axioms LibAOmega6Q5R22Box.hok220
#print axioms LibAOmega6Q5R22Box.hok222
#print axioms LibAOmega6Q5R22Box.hok224
#print axioms LibAOmega6Q5R22Box.hok226
#print axioms LibAOmega6Q5R22Box.hok228
#print axioms LibAOmega6Q5R22Box.hok230
#print axioms LibAOmega6Q5R22Box.hok232
#print axioms LibAOmega6Q5R22Box.hok234
#print axioms LibAOmega6Q5R22Box.hok236
#print axioms LibAOmega6Q5R22Box.hok238
#print axioms LibAOmega6Q5R22Box.hok240
#print axioms LibAOmega6Q5R22Box.hok242
#print axioms LibAOmega6Q5R22Box.hok244
#print axioms LibAOmega6Q5R22Box.hok246
#print axioms LibAOmega6Q5R22Box.hok248
#print axioms LibAOmega6Q5R22Box.hok250
#print axioms LibAOmega6Q5R22Box.hok252
#print axioms LibAOmega6Q5R22Box.hok254
#print axioms LibAOmega6Q5R22Box.hok256
#print axioms LibAOmega6Q5R22Box.hok258
#print axioms LibAOmega6Q5R22Box.hok260
#print axioms LibAOmega6Q5R22Box.hok262
#print axioms LibAOmega6Q5R22Box.hok268
#print axioms LibAOmega6Q5R22Box.hok270
#print axioms LibAOmega6Q5R22Box.hok272
#print axioms LibAOmega6Q5R22Box.hok274
#print axioms LibAOmega6Q5R22Box.hok276
#print axioms LibAOmega6Q5R22Box.hok277
#print axioms LibAOmega6Q5R22Box.hok278
#print axioms LibAOmega6Q5R22Box.hok280
#print axioms LibAOmega6Q5R22Box.hok286
#print axioms LibAOmega6Q5R22Box.hok287
#print axioms LibAOmega6Q5R22Box.hok288
#print axioms LibAOmega6Q5R22Box.hok289
#print axioms LibAOmega6Q5R22Box.hok290
#print axioms LibAOmega6Q5R22Box.hok291
#print axioms LibAOmega6Q5R22Box.hok292
#print axioms LibAOmega6Q5R22Box.hok293
#print axioms LibAOmega6Q5R22Box.hok294
#print axioms LibAOmega6Q5R22Box.hok295
#print axioms LibAOmega6Q5R22Box.hok296
#print axioms LibAOmega6Q5R22Box.hok80
#print axioms LibAOmega6Q5R22Box.hok79
#print axioms LibAOmega6Q5R22Box.hok275
#print axioms LibAOmega6Q5R22Box.hok273
#print axioms LibAOmega6Q5R22Box.hok271
#print axioms LibAOmega6Q5R22Box.hok269
#print axioms LibAOmega6Q5R22Box.hok267
#print axioms LibAOmega6Q5R22Box.hok266
#print axioms LibAOmega6Q5R22Box.hok285
#print axioms LibAOmega6Q5R22Box.hok284
#print axioms LibAOmega6Q5R22Box.hok283
#print axioms LibAOmega6Q5R22Box.hok282
#print axioms LibAOmega6Q5R22Box.hok281
#print axioms LibAOmega6Q5R22Box.hok279
#print axioms LibAOmega6Q5R22Box.hok265
#print axioms LibAOmega6Q5R22Box.hok264
#print axioms LibAOmega6Q5R22Box.hok263
#print axioms LibAOmega6Q5R22Box.hok261
#print axioms LibAOmega6Q5R22Box.hok259
#print axioms LibAOmega6Q5R22Box.hok257
#print axioms LibAOmega6Q5R22Box.hok255
#print axioms LibAOmega6Q5R22Box.hok253
#print axioms LibAOmega6Q5R22Box.hok251
#print axioms LibAOmega6Q5R22Box.hok249
#print axioms LibAOmega6Q5R22Box.hok247
#print axioms LibAOmega6Q5R22Box.hok245
#print axioms LibAOmega6Q5R22Box.hok243
#print axioms LibAOmega6Q5R22Box.hok241
#print axioms LibAOmega6Q5R22Box.hok239
#print axioms LibAOmega6Q5R22Box.hok237
#print axioms LibAOmega6Q5R22Box.hok235
#print axioms LibAOmega6Q5R22Box.hok233
#print axioms LibAOmega6Q5R22Box.hok231
#print axioms LibAOmega6Q5R22Box.hok229
#print axioms LibAOmega6Q5R22Box.hok227
#print axioms LibAOmega6Q5R22Box.hok225
#print axioms LibAOmega6Q5R22Box.hok223
#print axioms LibAOmega6Q5R22Box.hok221
#print axioms LibAOmega6Q5R22Box.hok219
#print axioms LibAOmega6Q5R22Box.hok217
#print axioms LibAOmega6Q5R22Box.hok215
#print axioms LibAOmega6Q5R22Box.hok213
#print axioms LibAOmega6Q5R22Box.hok211
#print axioms LibAOmega6Q5R22Box.hok209
#print axioms LibAOmega6Q5R22Box.hok207
#print axioms LibAOmega6Q5R22Box.hok205
#print axioms LibAOmega6Q5R22Box.hok203
#print axioms LibAOmega6Q5R22Box.hok201
#print axioms LibAOmega6Q5R22Box.hok199
#print axioms LibAOmega6Q5R22Box.hok197
#print axioms LibAOmega6Q5R22Box.hok195
#print axioms LibAOmega6Q5R22Box.hok193
#print axioms LibAOmega6Q5R22Box.hok192
#print axioms LibAOmega6Q5R22Box.hok191
#print axioms LibAOmega6Q5R22Box.hok189
#print axioms LibAOmega6Q5R22Box.hok187
#print axioms LibAOmega6Q5R22Box.hok185
#print axioms LibAOmega6Q5R22Box.hok183
#print axioms LibAOmega6Q5R22Box.hok181
#print axioms LibAOmega6Q5R22Box.hok180
#print axioms LibAOmega6Q5R22Box.hok179
#print axioms LibAOmega6Q5R22Box.hok177
#print axioms LibAOmega6Q5R22Box.hok175
#print axioms LibAOmega6Q5R22Box.hok173
#print axioms LibAOmega6Q5R22Box.hok171
#print axioms LibAOmega6Q5R22Box.hok169
#print axioms LibAOmega6Q5R22Box.hok167
#print axioms LibAOmega6Q5R22Box.hok165
#print axioms LibAOmega6Q5R22Box.hok163
#print axioms LibAOmega6Q5R22Box.hok161
#print axioms LibAOmega6Q5R22Box.hok159
#print axioms LibAOmega6Q5R22Box.hok157
#print axioms LibAOmega6Q5R22Box.hok155
#print axioms LibAOmega6Q5R22Box.hok153
#print axioms LibAOmega6Q5R22Box.hok151
#print axioms LibAOmega6Q5R22Box.hok149
#print axioms LibAOmega6Q5R22Box.hok147
#print axioms LibAOmega6Q5R22Box.hok145
#print axioms LibAOmega6Q5R22Box.hok143
#print axioms LibAOmega6Q5R22Box.hok141
#print axioms LibAOmega6Q5R22Box.hok139
#print axioms LibAOmega6Q5R22Box.hok137
#print axioms LibAOmega6Q5R22Box.hok135
#print axioms LibAOmega6Q5R22Box.hok133
#print axioms LibAOmega6Q5R22Box.hok131
#print axioms LibAOmega6Q5R22Box.hok129
#print axioms LibAOmega6Q5R22Box.hok127
#print axioms LibAOmega6Q5R22Box.hok125
#print axioms LibAOmega6Q5R22Box.hok123
#print axioms LibAOmega6Q5R22Box.hok121
#print axioms LibAOmega6Q5R22Box.hok119
#print axioms LibAOmega6Q5R22Box.hok117
#print axioms LibAOmega6Q5R22Box.hok115
#print axioms LibAOmega6Q5R22Box.hok113
#print axioms LibAOmega6Q5R22Box.hok111
#print axioms LibAOmega6Q5R22Box.hok109
#print axioms LibAOmega6Q5R22Box.hok107
#print axioms LibAOmega6Q5R22Box.hok105
#print axioms LibAOmega6Q5R22Box.hok103
#print axioms LibAOmega6Q5R22Box.hok101
#print axioms LibAOmega6Q5R22Box.hok99
#print axioms LibAOmega6Q5R22Box.hok97
#print axioms LibAOmega6Q5R22Box.hok95
#print axioms LibAOmega6Q5R22Box.hok93
#print axioms LibAOmega6Q5R22Box.hok91
#print axioms LibAOmega6Q5R22Box.hok89
#print axioms LibAOmega6Q5R22Box.hok87
#print axioms LibAOmega6Q5R22Box.hok85
#print axioms LibAOmega6Q5R22Box.hok83
#print axioms LibAOmega6Q5R22Box.hok81
#print axioms LibAOmega6Q5R22Box.hok78
#print axioms LibAOmega6Q5R22Box.hok76
#print axioms LibAOmega6Q5R22Box.hok74
#print axioms LibAOmega6Q5R22Box.hok72
#print axioms LibAOmega6Q5R22Box.hok70
#print axioms LibAOmega6Q5R22Box.hok68
#print axioms LibAOmega6Q5R22Box.hok66
#print axioms LibAOmega6Q5R22Box.hok64
#print axioms LibAOmega6Q5R22Box.hok62
#print axioms LibAOmega6Q5R22Box.hok60
#print axioms LibAOmega6Q5R22Box.hok58
#print axioms LibAOmega6Q5R22Box.hok56
#print axioms LibAOmega6Q5R22Box.hok54
#print axioms LibAOmega6Q5R22Box.hok52
#print axioms LibAOmega6Q5R22Box.hok50
#print axioms LibAOmega6Q5R22Box.hok48
#print axioms LibAOmega6Q5R22Box.hok46
#print axioms LibAOmega6Q5R22Box.hok44
#print axioms LibAOmega6Q5R22Box.hok42
#print axioms LibAOmega6Q5R22Box.hok40
#print axioms LibAOmega6Q5R22Box.hok38
#print axioms LibAOmega6Q5R22Box.hok36
#print axioms LibAOmega6Q5R22Box.hok34
#print axioms LibAOmega6Q5R22Box.hok32
#print axioms LibAOmega6Q5R22Box.hok30
#print axioms LibAOmega6Q5R22Box.hok28
#print axioms LibAOmega6Q5R22Box.hok26
#print axioms LibAOmega6Q5R22Box.hok24
#print axioms LibAOmega6Q5R22Box.hok22
#print axioms LibAOmega6Q5R22Box.hok20
#print axioms LibAOmega6Q5R22Box.hok18
#print axioms LibAOmega6Q5R22Box.hok16
#print axioms LibAOmega6Q5R22Box.hok14
#print axioms LibAOmega6Q5R22Box.hok12
#print axioms LibAOmega6Q5R22Box.hok10
#print axioms LibAOmega6Q5R22Box.hok8
#print axioms LibAOmega6Q5R22Box.hok6
#print axioms LibAOmega6Q5R22Box.hok4
#print axioms LibAOmega6Q5R22Box.hok2
#print axioms LibAOmega6Q5R22Box.hok0
