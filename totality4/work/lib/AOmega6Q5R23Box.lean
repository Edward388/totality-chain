/-
  lib/AOmega6Q5R23Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R23 above the chunks (143 inner nodes, 0 holes, 142 chunks in 14 modules, 241511 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R23C00
import lib.AOmega6Q5R23C01
import lib.AOmega6Q5R23C02
import lib.AOmega6Q5R23C03
import lib.AOmega6Q5R23C04
import lib.AOmega6Q5R23C05
import lib.AOmega6Q5R23C06
import lib.AOmega6Q5R23C07
import lib.AOmega6Q5R23C08
import lib.AOmega6Q5R23C09
import lib.AOmega6Q5R23C10
import lib.AOmega6Q5R23C11
import lib.AOmega6Q5R23C12
import lib.AOmega6Q5R23C13

set_option maxRecDepth 100000

namespace LibAOmega6Q5R23Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R23C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, (some 65), 1, none⟩, ⟨62, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R23C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R23C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, (some 66), 1, none⟩, ⟨62, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R23C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R23C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨67, (some 69), 1, none⟩, ⟨62, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R23C00.ok5

def hc7 : HCert := HCert.base LibAOmega6Q5R23C00.c7
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨62, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q5R23C00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q5R23C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨71, (some 71), 1, none⟩, ⟨62, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R23C00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q5R23C00.c11
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨62, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5R23C00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5R23C00.c13
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨73, (some 77), 1, none⟩, ⟨62, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5R23C00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q5R23C00.c15
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨62, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q5R23C00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q5R23C00.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨79, (some 81), 1, none⟩, ⟨62, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R23C00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q5R23C00.c19
theorem hok19 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨62, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q5R23C00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q5R23C00.c21
theorem hok21 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨83, (some 87), 1, none⟩, ⟨62, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q5R23C00.ok21

def hc23 : HCert := HCert.base LibAOmega6Q5R23C00.c23
theorem hok23 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨62, none, 1, none⟩] hc23 = true := base_okH LibAOmega6Q5R23C00.ok23

def hc25 : HCert := HCert.base LibAOmega6Q5R23C00.c25
theorem hok25 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨89, (some 95), 1, none⟩, ⟨62, none, 1, none⟩] hc25 = true := base_okH LibAOmega6Q5R23C00.ok25

def hc27 : HCert := HCert.base LibAOmega6Q5R23C00.c27
theorem hok27 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨62, none, 1, none⟩] hc27 = true := base_okH LibAOmega6Q5R23C00.ok27

def hc29 : HCert := HCert.base LibAOmega6Q5R23C00.c29
theorem hok29 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨97, (some 99), 1, none⟩, ⟨62, none, 1, none⟩] hc29 = true := base_okH LibAOmega6Q5R23C00.ok29

def hc31 : HCert := HCert.base LibAOmega6Q5R23C00.c31
theorem hok31 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨62, none, 1, none⟩] hc31 = true := base_okH LibAOmega6Q5R23C00.ok31

def hc33 : HCert := HCert.base LibAOmega6Q5R23C00.c33
theorem hok33 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨101, (some 101), 1, none⟩, ⟨62, none, 1, none⟩] hc33 = true := base_okH LibAOmega6Q5R23C00.ok33

def hc35 : HCert := HCert.base LibAOmega6Q5R23C00.c35
theorem hok35 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨62, none, 1, none⟩] hc35 = true := base_okH LibAOmega6Q5R23C00.ok35

def hc37 : HCert := HCert.base LibAOmega6Q5R23C00.c37
theorem hok37 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨103, (some 105), 1, none⟩, ⟨62, none, 1, none⟩] hc37 = true := base_okH LibAOmega6Q5R23C00.ok37

def hc39 : HCert := HCert.base LibAOmega6Q5R23C00.c39
theorem hok39 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨62, none, 1, none⟩] hc39 = true := base_okH LibAOmega6Q5R23C00.ok39

def hc41 : HCert := HCert.base LibAOmega6Q5R23C00.c41
theorem hok41 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨107, (some 107), 1, none⟩, ⟨62, none, 1, none⟩] hc41 = true := base_okH LibAOmega6Q5R23C00.ok41

def hc45 : HCert := HCert.base LibAOmega6Q5R23C00.c45
theorem hok45 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨109, (some 111), 1, none⟩] hc45 = true := base_okH LibAOmega6Q5R23C00.ok45

def hc47 : HCert := HCert.base LibAOmega6Q5R23C00.c47
theorem hok47 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨112, none, 1, none⟩] hc47 = true := base_okH LibAOmega6Q5R23C00.ok47

def hc50 : HCert := HCert.base LibAOmega6Q5R23C00.c50
theorem hok50 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨60, (some 60), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨112, none, 1, none⟩] hc50 = true := base_okH LibAOmega6Q5R23C00.ok50

def hc52 : HCert := HCert.base LibAOmega6Q5R23C00.c52
theorem hok52 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 1, (some 1)⟩, ⟨108, (some 108), 1, none⟩, ⟨112, none, 1, none⟩] hc52 = true := base_okH LibAOmega6Q5R23C00.ok52

def hc54 : HCert := HCert.base LibAOmega6Q5R23C00.c54
theorem hok54 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨108, (some 108), 1, (some 1)⟩, ⟨112, none, 1, none⟩] hc54 = true := base_okH LibAOmega6Q5R23C00.ok54

def hc56 : HCert := HCert.base LibAOmega6Q5R23C00.c56
theorem hok56 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨108, (some 108), 2, none⟩, ⟨112, none, 1, none⟩] hc56 = true := base_okH LibAOmega6Q5R23C00.ok56

def hc58 : HCert := HCert.base LibAOmega6Q5R23C00.c58
theorem hok58 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, (some 3)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨108, (some 108), 2, none⟩, ⟨112, none, 1, none⟩] hc58 = true := base_okH LibAOmega6Q5R23C00.ok58

def hc61 : HCert := HCert.base LibAOmega6Q5R23C00.c61
theorem hok61 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 2, (some 2)⟩, ⟨108, (some 108), 2, none⟩, ⟨112, none, 1, none⟩] hc61 = true := base_okH LibAOmega6Q5R23C00.ok61

def hc63 : HCert := HCert.base LibAOmega6Q5R23C00.c63
theorem hok63 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 3, (some 3)⟩, ⟨108, (some 108), 2, none⟩, ⟨112, none, 1, none⟩] hc63 = true := base_okH LibAOmega6Q5R23C00.ok63

def hc65 : HCert := HCert.base LibAOmega6Q5R23C00.c65
theorem hok65 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨108, (some 108), 2, (some 2)⟩, ⟨112, none, 1, none⟩] hc65 = true := base_okH LibAOmega6Q5R23C00.ok65

def hc67 : HCert := HCert.base LibAOmega6Q5R23C00.c67
theorem hok67 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨108, (some 108), 3, (some 3)⟩, ⟨112, none, 1, none⟩] hc67 = true := base_okH LibAOmega6Q5R23C00.ok67

def hc69 : HCert := HCert.base LibAOmega6Q5R23C00.c69
theorem hok69 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, (some 4)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨108, (some 108), 4, none⟩, ⟨112, none, 1, none⟩] hc69 = true := base_okH LibAOmega6Q5R23C00.ok69

def hc71 : HCert := HCert.base LibAOmega6Q5R23C00.c71
theorem hok71 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, (some 5)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨108, (some 108), 4, none⟩, ⟨112, none, 1, none⟩] hc71 = true := base_okH LibAOmega6Q5R23C00.ok71

def hc73 : HCert := HCert.base LibAOmega6Q5R23C00.c73
theorem hok73 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, (some 4)⟩, ⟨108, (some 108), 4, none⟩, ⟨112, none, 1, none⟩] hc73 = true := base_okH LibAOmega6Q5R23C00.ok73

def hc75 : HCert := HCert.base LibAOmega6Q5R23C00.c75
theorem hok75 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 5, none⟩, ⟨108, (some 108), 4, (some 4)⟩, ⟨112, none, 1, none⟩] hc75 = true := base_okH LibAOmega6Q5R23C00.ok75

def hc77 : HCert := HCert.base LibAOmega6Q5R23C00.c77
theorem hok77 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 5, (some 5)⟩, ⟨108, (some 108), 5, none⟩, ⟨112, none, 1, none⟩] hc77 = true := base_okH LibAOmega6Q5R23C00.ok77

def hc79 : HCert := HCert.base LibAOmega6Q5R23C00.c79
theorem hok79 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, none⟩, ⟨108, (some 108), 5, (some 5)⟩, ⟨112, none, 1, none⟩] hc79 = true := base_okH LibAOmega6Q5R23C00.ok79

def hc81 : HCert := HCert.base LibAOmega6Q5R23C00.c81
theorem hok81 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, none⟩, ⟨108, (some 108), 6, none⟩, ⟨112, none, 1, none⟩] hc81 = true := base_okH LibAOmega6Q5R23C00.ok81

def hc83 : HCert := HCert.base LibAOmega6Q5R23C00.c83
theorem hok83 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, (some 7)⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, none⟩, ⟨108, (some 108), 6, none⟩, ⟨112, none, 1, none⟩] hc83 = true := base_okH LibAOmega6Q5R23C00.ok83

def hc86 : HCert := HCert.base LibAOmega6Q5R23C00.c86
theorem hok86 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 6, (some 6)⟩, ⟨112, none, 1, none⟩] hc86 = true := base_okH LibAOmega6Q5R23C00.ok86

def hc88 : HCert := HCert.base LibAOmega6Q5R23C00.c88
theorem hok88 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 7, (some 7)⟩, ⟨112, none, 1, none⟩] hc88 = true := base_okH LibAOmega6Q5R23C00.ok88

def hc90 : HCert := HCert.base LibAOmega6Q5R23C00.c90
theorem hok90 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨112, (some 225), 1, none⟩] hc90 = true := base_okH LibAOmega6Q5R23C00.ok90

def hc92 : HCert := HCert.base LibAOmega6Q5R23C00.c92
theorem hok92 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨226, (some 453), 1, none⟩] hc92 = true := base_okH LibAOmega6Q5R23C00.ok92

def hc94 : HCert := HCert.base LibAOmega6Q5R23C00.c94
theorem hok94 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨454, (some 455), 1, none⟩] hc94 = true := base_okH LibAOmega6Q5R23C00.ok94

def hc96 : HCert := HCert.base LibAOmega6Q5R23C00.c96
theorem hok96 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨456, (some 913), 1, none⟩] hc96 = true := base_okH LibAOmega6Q5R23C00.ok96

def hc98 : HCert := HCert.base LibAOmega6Q5R23C00.c98
theorem hok98 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨914, (some 917), 1, none⟩] hc98 = true := base_okH LibAOmega6Q5R23C00.ok98

def hc100 : HCert := HCert.base LibAOmega6Q5R23C00.c100
theorem hok100 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨918, (some 1837), 1, none⟩] hc100 = true := base_okH LibAOmega6Q5R23C00.ok100

def hc102 : HCert := HCert.base LibAOmega6Q5R23C00.c102
theorem hok102 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨1838, (some 1845), 1, none⟩] hc102 = true := base_okH LibAOmega6Q5R23C00.ok102

def hc104 : HCert := HCert.base LibAOmega6Q5R23C00.c104
theorem hok104 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨1846, (some 3693), 1, none⟩] hc104 = true := base_okH LibAOmega6Q5R23C00.ok104

def hc106 : HCert := HCert.base LibAOmega6Q5R23C00.c106
theorem hok106 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨3694, (some 3695), 1, none⟩] hc106 = true := base_okH LibAOmega6Q5R23C00.ok106

def hc108 : HCert := HCert.base LibAOmega6Q5R23C00.c108
theorem hok108 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨3696, (some 7393), 1, none⟩] hc108 = true := base_okH LibAOmega6Q5R23C00.ok108

def hc110 : HCert := HCert.base LibAOmega6Q5R23C00.c110
theorem hok110 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨7394, (some 7409), 1, none⟩] hc110 = true := base_okH LibAOmega6Q5R23C00.ok110

def hc112 : HCert := HCert.base LibAOmega6Q5R23C00.c112
theorem hok112 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨7410, (some 14821), 1, none⟩] hc112 = true := base_okH LibAOmega6Q5R23C00.ok112

def hc114 : HCert := HCert.base LibAOmega6Q5R23C00.c114
theorem hok114 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨14822, (some 14825), 1, none⟩] hc114 = true := base_okH LibAOmega6Q5R23C00.ok114

def hc118 : HCert := HCert.base LibAOmega6Q5R23C01.c118
theorem hok118 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨14826, (some 22233), 1, none⟩] hc118 = true := base_okH LibAOmega6Q5R23C01.ok118

def hc119 : HCert := HCert.base LibAOmega6Q5R23C02.c119
theorem hok119 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨22234, (some 29640), 1, none⟩] hc119 = true := base_okH LibAOmega6Q5R23C02.ok119

def hc120 : HCert := HCert.base LibAOmega6Q5R23C02.c120
theorem hok120 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨29641, (some 29653), 1, none⟩] hc120 = true := base_okH LibAOmega6Q5R23C02.ok120

def hc122 : HCert := HCert.base LibAOmega6Q5R23C02.c122
theorem hok122 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨29654, (some 29661), 1, none⟩] hc122 = true := base_okH LibAOmega6Q5R23C02.ok122

def hc130 : HCert := HCert.base LibAOmega6Q5R23C03.c130
theorem hok130 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 33359), 1, none⟩] hc130 = true := base_okH LibAOmega6Q5R23C03.ok130

def hc131 : HCert := HCert.base LibAOmega6Q5R23C04.c131
theorem hok131 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨33360, (some 37056), 1, none⟩] hc131 = true := base_okH LibAOmega6Q5R23C04.ok131

def hc132 : HCert := HCert.base LibAOmega6Q5R23C04.c132
theorem hok132 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨37057, (some 37057), 1, none⟩] hc132 = true := base_okH LibAOmega6Q5R23C04.ok132

def hc133 : HCert := HCert.base LibAOmega6Q5R23C04.c133
theorem hok133 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨37058, (some 44452), 1, none⟩] hc133 = true := base_okH LibAOmega6Q5R23C04.ok133

def hc134 : HCert := HCert.base LibAOmega6Q5R23C04.c134
theorem hok134 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨44453, (some 44471), 1, none⟩] hc134 = true := base_okH LibAOmega6Q5R23C04.ok134

def hc135 : HCert := HCert.base LibAOmega6Q5R23C04.c135
theorem hok135 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨44472, (some 59280), 1, none⟩] hc135 = true := base_okH LibAOmega6Q5R23C04.ok135

def hc136 : HCert := HCert.base LibAOmega6Q5R23C04.c136
theorem hok136 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨59281, (some 59325), 1, none⟩] hc136 = true := base_okH LibAOmega6Q5R23C04.ok136

def hc137 : HCert := HCert.base LibAOmega6Q5R23C04.c137
theorem hok137 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨59326, none, 1, none⟩] hc137 = true := base_okH LibAOmega6Q5R23C04.ok137

def hc139 : HCert := HCert.base LibAOmega6Q5R23C04.c139
theorem hok139 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 7, (some 7)⟩, ⟨108, (some 108), 6, none⟩, ⟨112, none, 1, none⟩] hc139 = true := base_okH LibAOmega6Q5R23C04.ok139

def hc141 : HCert := HCert.base LibAOmega6Q5R23C04.c141
theorem hok141 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 6, (some 6)⟩, ⟨112, none, 1, none⟩] hc141 = true := base_okH LibAOmega6Q5R23C04.ok141

def hc143 : HCert := HCert.base LibAOmega6Q5R23C04.c143
theorem hok143 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 7, (some 7)⟩, ⟨112, none, 1, none⟩] hc143 = true := base_okH LibAOmega6Q5R23C04.ok143

def hc145 : HCert := HCert.base LibAOmega6Q5R23C04.c145
theorem hok145 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨112, (some 225), 1, none⟩] hc145 = true := base_okH LibAOmega6Q5R23C04.ok145

def hc147 : HCert := HCert.base LibAOmega6Q5R23C04.c147
theorem hok147 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨226, (some 453), 1, none⟩] hc147 = true := base_okH LibAOmega6Q5R23C04.ok147

def hc149 : HCert := HCert.base LibAOmega6Q5R23C04.c149
theorem hok149 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨454, (some 455), 1, none⟩] hc149 = true := base_okH LibAOmega6Q5R23C04.ok149

def hc151 : HCert := HCert.base LibAOmega6Q5R23C04.c151
theorem hok151 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨456, (some 913), 1, none⟩] hc151 = true := base_okH LibAOmega6Q5R23C04.ok151

def hc153 : HCert := HCert.base LibAOmega6Q5R23C04.c153
theorem hok153 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨914, (some 917), 1, none⟩] hc153 = true := base_okH LibAOmega6Q5R23C04.ok153

def hc155 : HCert := HCert.base LibAOmega6Q5R23C04.c155
theorem hok155 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨918, (some 1837), 1, none⟩] hc155 = true := base_okH LibAOmega6Q5R23C04.ok155

def hc157 : HCert := HCert.base LibAOmega6Q5R23C04.c157
theorem hok157 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨1838, (some 1845), 1, none⟩] hc157 = true := base_okH LibAOmega6Q5R23C04.ok157

def hc159 : HCert := HCert.base LibAOmega6Q5R23C04.c159
theorem hok159 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨1846, (some 3693), 1, none⟩] hc159 = true := base_okH LibAOmega6Q5R23C04.ok159

def hc161 : HCert := HCert.base LibAOmega6Q5R23C04.c161
theorem hok161 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨3694, (some 3695), 1, none⟩] hc161 = true := base_okH LibAOmega6Q5R23C04.ok161

def hc163 : HCert := HCert.base LibAOmega6Q5R23C04.c163
theorem hok163 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨3696, (some 7393), 1, none⟩] hc163 = true := base_okH LibAOmega6Q5R23C04.ok163

def hc165 : HCert := HCert.base LibAOmega6Q5R23C04.c165
theorem hok165 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨7394, (some 7409), 1, none⟩] hc165 = true := base_okH LibAOmega6Q5R23C04.ok165

def hc167 : HCert := HCert.base LibAOmega6Q5R23C04.c167
theorem hok167 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨7410, (some 14821), 1, none⟩] hc167 = true := base_okH LibAOmega6Q5R23C04.ok167

def hc169 : HCert := HCert.base LibAOmega6Q5R23C04.c169
theorem hok169 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨14822, (some 14825), 1, none⟩] hc169 = true := base_okH LibAOmega6Q5R23C04.ok169

def hc173 : HCert := HCert.base LibAOmega6Q5R23C05.c173
theorem hok173 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨14826, (some 22233), 1, none⟩] hc173 = true := base_okH LibAOmega6Q5R23C05.ok173

def hc174 : HCert := HCert.base LibAOmega6Q5R23C06.c174
theorem hok174 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨22234, (some 29640), 1, none⟩] hc174 = true := base_okH LibAOmega6Q5R23C06.ok174

def hc175 : HCert := HCert.base LibAOmega6Q5R23C06.c175
theorem hok175 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨29641, (some 29653), 1, none⟩] hc175 = true := base_okH LibAOmega6Q5R23C06.ok175

def hc177 : HCert := HCert.base LibAOmega6Q5R23C06.c177
theorem hok177 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨29654, (some 29661), 1, none⟩] hc177 = true := base_okH LibAOmega6Q5R23C06.ok177

def hc185 : HCert := HCert.base LibAOmega6Q5R23C07.c185
theorem hok185 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 33359), 1, none⟩] hc185 = true := base_okH LibAOmega6Q5R23C07.ok185

def hc186 : HCert := HCert.base LibAOmega6Q5R23C08.c186
theorem hok186 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨33360, (some 37056), 1, none⟩] hc186 = true := base_okH LibAOmega6Q5R23C08.ok186

def hc187 : HCert := HCert.base LibAOmega6Q5R23C08.c187
theorem hok187 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨37057, (some 37057), 1, none⟩] hc187 = true := base_okH LibAOmega6Q5R23C08.ok187

def hc188 : HCert := HCert.base LibAOmega6Q5R23C08.c188
theorem hok188 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨37058, (some 44452), 1, none⟩] hc188 = true := base_okH LibAOmega6Q5R23C08.ok188

def hc189 : HCert := HCert.base LibAOmega6Q5R23C08.c189
theorem hok189 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨44453, (some 44471), 1, none⟩] hc189 = true := base_okH LibAOmega6Q5R23C08.ok189

def hc190 : HCert := HCert.base LibAOmega6Q5R23C08.c190
theorem hok190 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨44472, (some 59280), 1, none⟩] hc190 = true := base_okH LibAOmega6Q5R23C08.ok190

def hc191 : HCert := HCert.base LibAOmega6Q5R23C08.c191
theorem hok191 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨59281, (some 59325), 1, none⟩] hc191 = true := base_okH LibAOmega6Q5R23C08.ok191

def hc192 : HCert := HCert.base LibAOmega6Q5R23C08.c192
theorem hok192 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨59326, none, 1, none⟩] hc192 = true := base_okH LibAOmega6Q5R23C08.ok192

def hc193 : HCert := HCert.base LibAOmega6Q5R23C08.c193
theorem hok193 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 3, none⟩, ⟨60, (some 60), 2, none⟩, ⟨108, (some 108), 2, none⟩, ⟨112, none, 1, none⟩] hc193 = true := base_okH LibAOmega6Q5R23C08.ok193

def hc194 : HCert := HCert.base LibAOmega6Q5R23C08.c194
theorem hok194 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨112, none, 1, none⟩] hc194 = true := base_okH LibAOmega6Q5R23C08.ok194

def hc196 : HCert := HCert.base LibAOmega6Q5R23C08.c196
theorem hok196 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨109, (some 111), 1, none⟩, ⟨62, none, 1, none⟩] hc196 = true := base_okH LibAOmega6Q5R23C08.ok196

def hc198 : HCert := HCert.base LibAOmega6Q5R23C08.c198
theorem hok198 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨62, none, 1, none⟩] hc198 = true := base_okH LibAOmega6Q5R23C08.ok198

def hc200 : HCert := HCert.base LibAOmega6Q5R23C08.c200
theorem hok200 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨113, (some 125), 1, none⟩, ⟨62, none, 1, none⟩] hc200 = true := base_okH LibAOmega6Q5R23C08.ok200

def hc202 : HCert := HCert.base LibAOmega6Q5R23C08.c202
theorem hok202 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨62, none, 1, none⟩] hc202 = true := base_okH LibAOmega6Q5R23C08.ok202

def hc204 : HCert := HCert.base LibAOmega6Q5R23C08.c204
theorem hok204 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨127, (some 129), 1, none⟩, ⟨62, none, 1, none⟩] hc204 = true := base_okH LibAOmega6Q5R23C08.ok204

def hc206 : HCert := HCert.base LibAOmega6Q5R23C08.c206
theorem hok206 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨62, none, 1, none⟩] hc206 = true := base_okH LibAOmega6Q5R23C08.ok206

def hc208 : HCert := HCert.base LibAOmega6Q5R23C08.c208
theorem hok208 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨131, (some 135), 1, none⟩, ⟨62, none, 1, none⟩] hc208 = true := base_okH LibAOmega6Q5R23C08.ok208

def hc210 : HCert := HCert.base LibAOmega6Q5R23C08.c210
theorem hok210 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨62, none, 1, none⟩] hc210 = true := base_okH LibAOmega6Q5R23C08.ok210

def hc212 : HCert := HCert.base LibAOmega6Q5R23C08.c212
theorem hok212 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨137, (some 137), 1, none⟩, ⟨62, none, 1, none⟩] hc212 = true := base_okH LibAOmega6Q5R23C08.ok212

def hc214 : HCert := HCert.base LibAOmega6Q5R23C09.c214
theorem hok214 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨62, none, 1, none⟩] hc214 = true := base_okH LibAOmega6Q5R23C09.ok214

def hc216 : HCert := HCert.base LibAOmega6Q5R23C09.c216
theorem hok216 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨139, (some 147), 1, none⟩, ⟨62, none, 1, none⟩] hc216 = true := base_okH LibAOmega6Q5R23C09.ok216

def hc218 : HCert := HCert.base LibAOmega6Q5R23C09.c218
theorem hok218 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨62, none, 1, none⟩] hc218 = true := base_okH LibAOmega6Q5R23C09.ok218

def hc220 : HCert := HCert.base LibAOmega6Q5R23C09.c220
theorem hok220 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨149, (some 149), 1, none⟩, ⟨62, none, 1, none⟩] hc220 = true := base_okH LibAOmega6Q5R23C09.ok220

def hc222 : HCert := HCert.base LibAOmega6Q5R23C09.c222
theorem hok222 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨62, none, 1, none⟩] hc222 = true := base_okH LibAOmega6Q5R23C09.ok222

def hc224 : HCert := HCert.base LibAOmega6Q5R23C09.c224
theorem hok224 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨151, (some 155), 1, none⟩, ⟨62, none, 1, none⟩] hc224 = true := base_okH LibAOmega6Q5R23C09.ok224

def hc226 : HCert := HCert.base LibAOmega6Q5R23C09.c226
theorem hok226 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨62, none, 1, none⟩] hc226 = true := base_okH LibAOmega6Q5R23C09.ok226

def hc228 : HCert := HCert.base LibAOmega6Q5R23C09.c228
theorem hok228 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨157, (some 161), 1, none⟩, ⟨62, none, 1, none⟩] hc228 = true := base_okH LibAOmega6Q5R23C09.ok228

def hc232 : HCert := HCert.base LibAOmega6Q5R23C09.c232
theorem hok232 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨163, (some 165), 1, none⟩] hc232 = true := base_okH LibAOmega6Q5R23C09.ok232

def hc234 : HCert := HCert.base LibAOmega6Q5R23C09.c234
theorem hok234 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, (some 1)⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨166, none, 1, none⟩] hc234 = true := base_okH LibAOmega6Q5R23C09.ok234

def hc236 : HCert := HCert.base LibAOmega6Q5R23C09.c236
theorem hok236 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨162, (some 162), 1, (some 1)⟩, ⟨166, none, 1, none⟩] hc236 = true := base_okH LibAOmega6Q5R23C09.ok236

def hc238 : HCert := HCert.base LibAOmega6Q5R23C09.c238
theorem hok238 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] hc238 = true := base_okH LibAOmega6Q5R23C09.ok238

def hc240 : HCert := HCert.base LibAOmega6Q5R23C09.c240
theorem hok240 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨60, (some 60), 1, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] hc240 = true := base_okH LibAOmega6Q5R23C09.ok240

def hc242 : HCert := HCert.base LibAOmega6Q5R23C09.c242
theorem hok242 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 1, (some 1)⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] hc242 = true := base_okH LibAOmega6Q5R23C09.ok242

def hc245 : HCert := HCert.base LibAOmega6Q5R23C09.c245
theorem hok245 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, (some 2)⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] hc245 = true := base_okH LibAOmega6Q5R23C09.ok245

def hc247 : HCert := HCert.base LibAOmega6Q5R23C09.c247
theorem hok247 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 3, (some 3)⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] hc247 = true := base_okH LibAOmega6Q5R23C09.ok247

def hc250 : HCert := HCert.base LibAOmega6Q5R23C09.c250
theorem hok250 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 2, (some 2)⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] hc250 = true := base_okH LibAOmega6Q5R23C09.ok250

def hc252 : HCert := HCert.base LibAOmega6Q5R23C09.c252
theorem hok252 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 3, (some 3)⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] hc252 = true := base_okH LibAOmega6Q5R23C09.ok252

def hc254 : HCert := HCert.base LibAOmega6Q5R23C09.c254
theorem hok254 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨162, (some 162), 2, (some 2)⟩, ⟨166, none, 1, none⟩] hc254 = true := base_okH LibAOmega6Q5R23C09.ok254

def hc256 : HCert := HCert.base LibAOmega6Q5R23C09.c256
theorem hok256 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨162, (some 162), 3, (some 3)⟩, ⟨166, none, 1, none⟩] hc256 = true := base_okH LibAOmega6Q5R23C09.ok256

def hc258 : HCert := HCert.base LibAOmega6Q5R23C09.c258
theorem hok258 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, (some 4)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨162, (some 162), 4, none⟩, ⟨166, none, 1, none⟩] hc258 = true := base_okH LibAOmega6Q5R23C09.ok258

def hc260 : HCert := HCert.base LibAOmega6Q5R23C09.c260
theorem hok260 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, (some 4)⟩, ⟨162, (some 162), 4, none⟩, ⟨166, none, 1, none⟩] hc260 = true := base_okH LibAOmega6Q5R23C09.ok260

def hc262 : HCert := HCert.base LibAOmega6Q5R23C09.c262
theorem hok262 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 5, none⟩, ⟨162, (some 162), 4, (some 4)⟩, ⟨166, none, 1, none⟩] hc262 = true := base_okH LibAOmega6Q5R23C09.ok262

def hc264 : HCert := HCert.base LibAOmega6Q5R23C09.c264
theorem hok264 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 5, none⟩, ⟨162, (some 162), 5, (some 5)⟩, ⟨166, none, 1, none⟩] hc264 = true := base_okH LibAOmega6Q5R23C09.ok264

def hc266 : HCert := HCert.base LibAOmega6Q5R23C09.c266
theorem hok266 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, (some 5)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 5, none⟩, ⟨162, (some 162), 6, none⟩, ⟨166, none, 1, none⟩] hc266 = true := base_okH LibAOmega6Q5R23C09.ok266

def hc268 : HCert := HCert.base LibAOmega6Q5R23C09.c268
theorem hok268 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 6, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 5, (some 5)⟩, ⟨162, (some 162), 6, none⟩, ⟨166, none, 1, none⟩] hc268 = true := base_okH LibAOmega6Q5R23C09.ok268

def hc270 : HCert := HCert.base LibAOmega6Q5R23C09.c270
theorem hok270 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 6, (some 6)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨166, none, 1, none⟩] hc270 = true := base_okH LibAOmega6Q5R23C09.ok270

def hc272 : HCert := HCert.base LibAOmega6Q5R23C09.c272
theorem hok272 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 7, (some 7)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨166, none, 1, none⟩] hc272 = true := base_okH LibAOmega6Q5R23C09.ok272

def hc275 : HCert := HCert.base LibAOmega6Q5R23C09.c275
theorem hok275 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨162, (some 162), 6, (some 6)⟩, ⟨166, none, 1, none⟩] hc275 = true := base_okH LibAOmega6Q5R23C09.ok275

def hc276 : HCert := HCert.base LibAOmega6Q5R23C10.c276
theorem hok276 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨162, (some 162), 7, none⟩, ⟨166, none, 1, none⟩] hc276 = true := base_okH LibAOmega6Q5R23C10.ok276

def hc278 : HCert := HCert.base LibAOmega6Q5R23C10.c278
theorem hok278 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 7, (some 7)⟩, ⟨162, (some 162), 6, none⟩, ⟨166, none, 1, none⟩] hc278 = true := base_okH LibAOmega6Q5R23C10.ok278

def hc280 : HCert := HCert.base LibAOmega6Q5R23C11.c280
theorem hok280 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨162, (some 162), 6, (some 6)⟩, ⟨166, none, 1, none⟩] hc280 = true := base_okH LibAOmega6Q5R23C11.ok280

def hc281 : HCert := HCert.base LibAOmega6Q5R23C12.c281
theorem hok281 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨162, (some 162), 7, none⟩, ⟨166, none, 1, none⟩] hc281 = true := base_okH LibAOmega6Q5R23C12.ok281

def hc282 : HCert := HCert.base LibAOmega6Q5R23C12.c282
theorem hok282 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 3, none⟩, ⟨60, (some 60), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] hc282 = true := base_okH LibAOmega6Q5R23C12.ok282

def hc283 : HCert := HCert.base LibAOmega6Q5R23C12.c283
theorem hok283 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] hc283 = true := base_okH LibAOmega6Q5R23C12.ok283

def hc284 : HCert := HCert.base LibAOmega6Q5R23C13.c284
theorem hok284 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨163, none, 1, none⟩, ⟨62, none, 1, none⟩] hc284 = true := base_okH LibAOmega6Q5R23C13.ok284

def hc117 : HCert := HCert.splitP 5 22233 hc118 hc119
theorem hok117 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨14826, (some 29640), 1, none⟩] hc117 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨14826, (some 29640), 1, none⟩] 5 22233 hc118 hc119 (by decide) hok118 hok119

def hc116 : HCert := HCert.splitP 5 29640 hc117 hc120
theorem hok116 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨14826, (some 29653), 1, none⟩] hc116 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨14826, (some 29653), 1, none⟩] 5 29640 hc117 hc120 (by decide) hok117 hok120

def hc129 : HCert := HCert.splitP 5 33359 hc130 hc131
theorem hok129 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 37056), 1, none⟩] hc129 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 37056), 1, none⟩] 5 33359 hc130 hc131 (by decide) hok130 hok131

def hc128 : HCert := HCert.splitP 5 37056 hc129 hc132
theorem hok128 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 37057), 1, none⟩] hc128 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 37057), 1, none⟩] 5 37056 hc129 hc132 (by decide) hok129 hok132

def hc127 : HCert := HCert.splitP 5 37057 hc128 hc133
theorem hok127 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 44452), 1, none⟩] hc127 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 44452), 1, none⟩] 5 37057 hc128 hc133 (by decide) hok128 hok133

def hc126 : HCert := HCert.splitP 5 44452 hc127 hc134
theorem hok126 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 44471), 1, none⟩] hc126 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 44471), 1, none⟩] 5 44452 hc127 hc134 (by decide) hok127 hok134

def hc125 : HCert := HCert.splitP 5 44471 hc126 hc135
theorem hok125 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 59280), 1, none⟩] hc125 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 59280), 1, none⟩] 5 44471 hc126 hc135 (by decide) hok126 hok135

def hc124 : HCert := HCert.splitP 5 59280 hc125 hc136
theorem hok124 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 59325), 1, none⟩] hc124 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 59325), 1, none⟩] 5 59280 hc125 hc136 (by decide) hok125 hok136

def hc123 : HCert := HCert.splitP 5 59325 hc124 hc137
theorem hok123 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, none, 1, none⟩] hc123 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, none, 1, none⟩] 5 59325 hc124 hc137 (by decide) hok124 hok137

def hc121 : HCert := HCert.splitP 5 29661 hc122 hc123
theorem hok121 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨29654, none, 1, none⟩] hc121 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨29654, none, 1, none⟩] 5 29661 hc122 hc123 (by decide) hok122 hok123

def hc115 : HCert := HCert.splitP 5 29653 hc116 hc121
theorem hok115 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨14826, none, 1, none⟩] hc115 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨14826, none, 1, none⟩] 5 29653 hc116 hc121 (by decide) hok116 hok121

def hc113 : HCert := HCert.splitP 5 14825 hc114 hc115
theorem hok113 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨14822, none, 1, none⟩] hc113 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨14822, none, 1, none⟩] 5 14825 hc114 hc115 (by decide) hok114 hok115

def hc111 : HCert := HCert.splitP 5 14821 hc112 hc113
theorem hok111 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨7410, none, 1, none⟩] hc111 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨7410, none, 1, none⟩] 5 14821 hc112 hc113 (by decide) hok112 hok113

def hc109 : HCert := HCert.splitP 5 7409 hc110 hc111
theorem hok109 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨7394, none, 1, none⟩] hc109 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨7394, none, 1, none⟩] 5 7409 hc110 hc111 (by decide) hok110 hok111

def hc107 : HCert := HCert.splitP 5 7393 hc108 hc109
theorem hok107 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨3696, none, 1, none⟩] hc107 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨3696, none, 1, none⟩] 5 7393 hc108 hc109 (by decide) hok108 hok109

def hc105 : HCert := HCert.splitP 5 3695 hc106 hc107
theorem hok105 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨3694, none, 1, none⟩] hc105 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨3694, none, 1, none⟩] 5 3695 hc106 hc107 (by decide) hok106 hok107

def hc103 : HCert := HCert.splitP 5 3693 hc104 hc105
theorem hok103 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨1846, none, 1, none⟩] hc103 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨1846, none, 1, none⟩] 5 3693 hc104 hc105 (by decide) hok104 hok105

def hc101 : HCert := HCert.splitP 5 1845 hc102 hc103
theorem hok101 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨1838, none, 1, none⟩] hc101 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨1838, none, 1, none⟩] 5 1845 hc102 hc103 (by decide) hok102 hok103

def hc99 : HCert := HCert.splitP 5 1837 hc100 hc101
theorem hok99 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨918, none, 1, none⟩] hc99 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨918, none, 1, none⟩] 5 1837 hc100 hc101 (by decide) hok100 hok101

def hc97 : HCert := HCert.splitP 5 917 hc98 hc99
theorem hok97 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨914, none, 1, none⟩] hc97 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨914, none, 1, none⟩] 5 917 hc98 hc99 (by decide) hok98 hok99

def hc95 : HCert := HCert.splitP 5 913 hc96 hc97
theorem hok95 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨456, none, 1, none⟩] hc95 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨456, none, 1, none⟩] 5 913 hc96 hc97 (by decide) hok96 hok97

def hc93 : HCert := HCert.splitP 5 455 hc94 hc95
theorem hok93 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨454, none, 1, none⟩] hc93 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨454, none, 1, none⟩] 5 455 hc94 hc95 (by decide) hok94 hok95

def hc91 : HCert := HCert.splitP 5 453 hc92 hc93
theorem hok91 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨226, none, 1, none⟩] hc91 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨226, none, 1, none⟩] 5 453 hc92 hc93 (by decide) hok92 hok93

def hc89 : HCert := HCert.splitP 5 225 hc90 hc91
theorem hok89 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨112, none, 1, none⟩] hc89 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 8, none⟩, ⟨112, none, 1, none⟩] 5 225 hc90 hc91 (by decide) hok90 hok91

def hc87 : HCert := HCert.splitE 4 7 hc88 hc89
theorem hok87 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 7, none⟩, ⟨112, none, 1, none⟩] hc87 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 7, none⟩, ⟨112, none, 1, none⟩] 4 7 hc88 hc89 (by decide) hok88 hok89

def hc85 : HCert := HCert.splitE 4 6 hc86 hc87
theorem hok85 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 6, none⟩, ⟨112, none, 1, none⟩] hc85 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨108, (some 108), 6, none⟩, ⟨112, none, 1, none⟩] 4 6 hc86 hc87 (by decide) hok86 hok87

def hc172 : HCert := HCert.splitP 5 22233 hc173 hc174
theorem hok172 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨14826, (some 29640), 1, none⟩] hc172 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨14826, (some 29640), 1, none⟩] 5 22233 hc173 hc174 (by decide) hok173 hok174

def hc171 : HCert := HCert.splitP 5 29640 hc172 hc175
theorem hok171 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨14826, (some 29653), 1, none⟩] hc171 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨14826, (some 29653), 1, none⟩] 5 29640 hc172 hc175 (by decide) hok172 hok175

def hc184 : HCert := HCert.splitP 5 33359 hc185 hc186
theorem hok184 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 37056), 1, none⟩] hc184 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 37056), 1, none⟩] 5 33359 hc185 hc186 (by decide) hok185 hok186

def hc183 : HCert := HCert.splitP 5 37056 hc184 hc187
theorem hok183 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 37057), 1, none⟩] hc183 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 37057), 1, none⟩] 5 37056 hc184 hc187 (by decide) hok184 hok187

def hc182 : HCert := HCert.splitP 5 37057 hc183 hc188
theorem hok182 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 44452), 1, none⟩] hc182 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 44452), 1, none⟩] 5 37057 hc183 hc188 (by decide) hok183 hok188

def hc181 : HCert := HCert.splitP 5 44452 hc182 hc189
theorem hok181 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 44471), 1, none⟩] hc181 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 44471), 1, none⟩] 5 44452 hc182 hc189 (by decide) hok182 hok189

def hc180 : HCert := HCert.splitP 5 44471 hc181 hc190
theorem hok180 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 59280), 1, none⟩] hc180 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 59280), 1, none⟩] 5 44471 hc181 hc190 (by decide) hok181 hok190

def hc179 : HCert := HCert.splitP 5 59280 hc180 hc191
theorem hok179 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 59325), 1, none⟩] hc179 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, (some 59325), 1, none⟩] 5 59280 hc180 hc191 (by decide) hok180 hok191

def hc178 : HCert := HCert.splitP 5 59325 hc179 hc192
theorem hok178 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, none, 1, none⟩] hc178 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨29662, none, 1, none⟩] 5 59325 hc179 hc192 (by decide) hok179 hok192

def hc176 : HCert := HCert.splitP 5 29661 hc177 hc178
theorem hok176 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨29654, none, 1, none⟩] hc176 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨29654, none, 1, none⟩] 5 29661 hc177 hc178 (by decide) hok177 hok178

def hc170 : HCert := HCert.splitP 5 29653 hc171 hc176
theorem hok170 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨14826, none, 1, none⟩] hc170 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨14826, none, 1, none⟩] 5 29653 hc171 hc176 (by decide) hok171 hok176

def hc168 : HCert := HCert.splitP 5 14825 hc169 hc170
theorem hok168 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨14822, none, 1, none⟩] hc168 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨14822, none, 1, none⟩] 5 14825 hc169 hc170 (by decide) hok169 hok170

def hc166 : HCert := HCert.splitP 5 14821 hc167 hc168
theorem hok166 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨7410, none, 1, none⟩] hc166 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨7410, none, 1, none⟩] 5 14821 hc167 hc168 (by decide) hok167 hok168

def hc164 : HCert := HCert.splitP 5 7409 hc165 hc166
theorem hok164 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨7394, none, 1, none⟩] hc164 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨7394, none, 1, none⟩] 5 7409 hc165 hc166 (by decide) hok165 hok166

def hc162 : HCert := HCert.splitP 5 7393 hc163 hc164
theorem hok162 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨3696, none, 1, none⟩] hc162 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨3696, none, 1, none⟩] 5 7393 hc163 hc164 (by decide) hok163 hok164

def hc160 : HCert := HCert.splitP 5 3695 hc161 hc162
theorem hok160 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨3694, none, 1, none⟩] hc160 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨3694, none, 1, none⟩] 5 3695 hc161 hc162 (by decide) hok161 hok162

def hc158 : HCert := HCert.splitP 5 3693 hc159 hc160
theorem hok158 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨1846, none, 1, none⟩] hc158 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨1846, none, 1, none⟩] 5 3693 hc159 hc160 (by decide) hok159 hok160

def hc156 : HCert := HCert.splitP 5 1845 hc157 hc158
theorem hok156 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨1838, none, 1, none⟩] hc156 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨1838, none, 1, none⟩] 5 1845 hc157 hc158 (by decide) hok157 hok158

def hc154 : HCert := HCert.splitP 5 1837 hc155 hc156
theorem hok154 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨918, none, 1, none⟩] hc154 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨918, none, 1, none⟩] 5 1837 hc155 hc156 (by decide) hok155 hok156

def hc152 : HCert := HCert.splitP 5 917 hc153 hc154
theorem hok152 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨914, none, 1, none⟩] hc152 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨914, none, 1, none⟩] 5 917 hc153 hc154 (by decide) hok153 hok154

def hc150 : HCert := HCert.splitP 5 913 hc151 hc152
theorem hok150 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨456, none, 1, none⟩] hc150 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨456, none, 1, none⟩] 5 913 hc151 hc152 (by decide) hok151 hok152

def hc148 : HCert := HCert.splitP 5 455 hc149 hc150
theorem hok148 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨454, none, 1, none⟩] hc148 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨454, none, 1, none⟩] 5 455 hc149 hc150 (by decide) hok149 hok150

def hc146 : HCert := HCert.splitP 5 453 hc147 hc148
theorem hok146 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨226, none, 1, none⟩] hc146 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨226, none, 1, none⟩] 5 453 hc147 hc148 (by decide) hok147 hok148

def hc144 : HCert := HCert.splitP 5 225 hc145 hc146
theorem hok144 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨112, none, 1, none⟩] hc144 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 8, none⟩, ⟨112, none, 1, none⟩] 5 225 hc145 hc146 (by decide) hok145 hok146

def hc142 : HCert := HCert.splitE 4 7 hc143 hc144
theorem hok142 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 7, none⟩, ⟨112, none, 1, none⟩] hc142 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 7, none⟩, ⟨112, none, 1, none⟩] 4 7 hc143 hc144 (by decide) hok143 hok144

def hc140 : HCert := HCert.splitE 4 6 hc141 hc142
theorem hok140 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 6, none⟩, ⟨112, none, 1, none⟩] hc140 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨108, (some 108), 6, none⟩, ⟨112, none, 1, none⟩] 4 6 hc141 hc142 (by decide) hok141 hok142

def hc138 : HCert := HCert.splitE 3 7 hc139 hc140
theorem hok138 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 7, none⟩, ⟨108, (some 108), 6, none⟩, ⟨112, none, 1, none⟩] hc138 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 7, none⟩, ⟨108, (some 108), 6, none⟩, ⟨112, none, 1, none⟩] 3 7 hc139 hc140 (by decide) hok139 hok140

def hc84 : HCert := HCert.splitE 3 6 hc85 hc138
theorem hok84 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, none⟩, ⟨108, (some 108), 6, none⟩, ⟨112, none, 1, none⟩] hc84 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, none⟩, ⟨108, (some 108), 6, none⟩, ⟨112, none, 1, none⟩] 3 6 hc85 hc138 (by decide) hok85 hok138

def hc82 : HCert := HCert.splitE 0 7 hc83 hc84
theorem hok82 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, none⟩, ⟨108, (some 108), 6, none⟩, ⟨112, none, 1, none⟩] hc82 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 7, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, none⟩, ⟨108, (some 108), 6, none⟩, ⟨112, none, 1, none⟩] 0 7 hc83 hc84 (by decide) hok83 hok84

def hc80 : HCert := HCert.splitE 0 6 hc81 hc82
theorem hok80 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, none⟩, ⟨108, (some 108), 6, none⟩, ⟨112, none, 1, none⟩] hc80 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, none⟩, ⟨108, (some 108), 6, none⟩, ⟨112, none, 1, none⟩] 0 6 hc81 hc82 (by decide) hok81 hok82

def hc78 : HCert := HCert.splitE 4 5 hc79 hc80
theorem hok78 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, none⟩, ⟨108, (some 108), 5, none⟩, ⟨112, none, 1, none⟩] hc78 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, none⟩, ⟨108, (some 108), 5, none⟩, ⟨112, none, 1, none⟩] 4 5 hc79 hc80 (by decide) hok79 hok80

def hc76 : HCert := HCert.splitE 3 5 hc77 hc78
theorem hok76 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 5, none⟩, ⟨108, (some 108), 5, none⟩, ⟨112, none, 1, none⟩] hc76 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 5, none⟩, ⟨108, (some 108), 5, none⟩, ⟨112, none, 1, none⟩] 3 5 hc77 hc78 (by decide) hok77 hok78

def hc74 : HCert := HCert.splitE 4 4 hc75 hc76
theorem hok74 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 5, none⟩, ⟨108, (some 108), 4, none⟩, ⟨112, none, 1, none⟩] hc74 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 5, none⟩, ⟨108, (some 108), 4, none⟩, ⟨112, none, 1, none⟩] 4 4 hc75 hc76 (by decide) hok75 hok76

def hc72 : HCert := HCert.splitE 3 4 hc73 hc74
theorem hok72 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨108, (some 108), 4, none⟩, ⟨112, none, 1, none⟩] hc72 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 6, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨108, (some 108), 4, none⟩, ⟨112, none, 1, none⟩] 3 4 hc73 hc74 (by decide) hok73 hok74

def hc70 : HCert := HCert.splitE 0 5 hc71 hc72
theorem hok70 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨108, (some 108), 4, none⟩, ⟨112, none, 1, none⟩] hc70 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 5, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨108, (some 108), 4, none⟩, ⟨112, none, 1, none⟩] 0 5 hc71 hc72 (by decide) hok71 hok72

def hc68 : HCert := HCert.splitE 0 4 hc69 hc70
theorem hok68 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨108, (some 108), 4, none⟩, ⟨112, none, 1, none⟩] hc68 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨108, (some 108), 4, none⟩, ⟨112, none, 1, none⟩] 0 4 hc69 hc70 (by decide) hok69 hok70

def hc66 : HCert := HCert.splitE 4 3 hc67 hc68
theorem hok66 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨108, (some 108), 3, none⟩, ⟨112, none, 1, none⟩] hc66 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨108, (some 108), 3, none⟩, ⟨112, none, 1, none⟩] 4 3 hc67 hc68 (by decide) hok67 hok68

def hc64 : HCert := HCert.splitE 4 2 hc65 hc66
theorem hok64 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨108, (some 108), 2, none⟩, ⟨112, none, 1, none⟩] hc64 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨108, (some 108), 2, none⟩, ⟨112, none, 1, none⟩] 4 2 hc65 hc66 (by decide) hok65 hok66

def hc62 : HCert := HCert.splitE 3 3 hc63 hc64
theorem hok62 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 3, none⟩, ⟨108, (some 108), 2, none⟩, ⟨112, none, 1, none⟩] hc62 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 3, none⟩, ⟨108, (some 108), 2, none⟩, ⟨112, none, 1, none⟩] 3 3 hc63 hc64 (by decide) hok63 hok64

def hc60 : HCert := HCert.splitE 3 2 hc61 hc62
theorem hok60 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 2, none⟩, ⟨108, (some 108), 2, none⟩, ⟨112, none, 1, none⟩] hc60 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 2, none⟩, ⟨108, (some 108), 2, none⟩, ⟨112, none, 1, none⟩] 3 2 hc61 hc62 (by decide) hok61 hok62

def hc59 : HCert := HCert.splitE 2 2 hc60 hc193
theorem hok59 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨108, (some 108), 2, none⟩, ⟨112, none, 1, none⟩] hc59 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 4, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨108, (some 108), 2, none⟩, ⟨112, none, 1, none⟩] 2 2 hc60 hc193 (by decide) hok60 hok193

def hc57 : HCert := HCert.splitE 0 3 hc58 hc59
theorem hok57 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨108, (some 108), 2, none⟩, ⟨112, none, 1, none⟩] hc57 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 3, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨108, (some 108), 2, none⟩, ⟨112, none, 1, none⟩] 0 3 hc58 hc59 (by decide) hok58 hok59

def hc55 : HCert := HCert.splitE 0 2 hc56 hc57
theorem hok55 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨108, (some 108), 2, none⟩, ⟨112, none, 1, none⟩] hc55 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨108, (some 108), 2, none⟩, ⟨112, none, 1, none⟩] 0 2 hc56 hc57 (by decide) hok56 hok57

def hc53 : HCert := HCert.splitE 4 1 hc54 hc55
theorem hok53 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨108, (some 108), 1, none⟩, ⟨112, none, 1, none⟩] hc53 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨108, (some 108), 1, none⟩, ⟨112, none, 1, none⟩] 4 1 hc54 hc55 (by decide) hok54 hok55

def hc51 : HCert := HCert.splitE 3 1 hc52 hc53
theorem hok51 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨112, none, 1, none⟩] hc51 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨112, none, 1, none⟩] 3 1 hc52 hc53 (by decide) hok52 hok53

def hc49 : HCert := HCert.splitE 2 1 hc50 hc51
theorem hok49 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨112, none, 1, none⟩] hc49 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨112, none, 1, none⟩] 2 1 hc50 hc51 (by decide) hok50 hok51

def hc48 : HCert := HCert.splitE 1 1 hc49 hc194
theorem hok48 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨112, none, 1, none⟩] hc48 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨112, none, 1, none⟩] 1 1 hc49 hc194 (by decide) hok49 hok194

def hc46 : HCert := HCert.splitE 0 1 hc47 hc48
theorem hok46 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨112, none, 1, none⟩] hc46 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨112, none, 1, none⟩] 0 1 hc47 hc48 (by decide) hok47 hok48

def hc44 : HCert := HCert.splitP 5 111 hc45 hc46
theorem hok44 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨109, none, 1, none⟩] hc44 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨109, none, 1, none⟩] 5 111 hc45 hc46 (by decide) hok45 hok46

def hc43 : HCert := HCert.tight 4 hc44
theorem hok43 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨62, none, 1, none⟩] hc43 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨62, none, 1, none⟩] 4 hc44 (by decide) hok44

def hc274 : HCert := HCert.splitE 4 6 hc275 hc276
theorem hok274 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨162, (some 162), 6, none⟩, ⟨166, none, 1, none⟩] hc274 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, (some 6)⟩, ⟨162, (some 162), 6, none⟩, ⟨166, none, 1, none⟩] 4 6 hc275 hc276 (by decide) hok275 hok276

def hc279 : HCert := HCert.splitE 4 6 hc280 hc281
theorem hok279 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨162, (some 162), 6, none⟩, ⟨166, none, 1, none⟩] hc279 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 8, none⟩, ⟨162, (some 162), 6, none⟩, ⟨166, none, 1, none⟩] 4 6 hc280 hc281 (by decide) hok280 hok281

def hc277 : HCert := HCert.splitE 3 7 hc278 hc279
theorem hok277 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 7, none⟩, ⟨162, (some 162), 6, none⟩, ⟨166, none, 1, none⟩] hc277 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 7, none⟩, ⟨162, (some 162), 6, none⟩, ⟨166, none, 1, none⟩] 3 7 hc278 hc279 (by decide) hok278 hok279

def hc273 : HCert := HCert.splitE 3 6 hc274 hc277
theorem hok273 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨166, none, 1, none⟩] hc273 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 8, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨166, none, 1, none⟩] 3 6 hc274 hc277 (by decide) hok274 hok277

def hc271 : HCert := HCert.splitE 1 7 hc272 hc273
theorem hok271 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 7, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨166, none, 1, none⟩] hc271 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 7, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨166, none, 1, none⟩] 1 7 hc272 hc273 (by decide) hok272 hok273

def hc269 : HCert := HCert.splitE 1 6 hc270 hc271
theorem hok269 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 6, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨166, none, 1, none⟩] hc269 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 6, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 6, none⟩, ⟨162, (some 162), 6, none⟩, ⟨166, none, 1, none⟩] 1 6 hc270 hc271 (by decide) hok270 hok271

def hc267 : HCert := HCert.splitE 3 5 hc268 hc269
theorem hok267 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 6, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 5, none⟩, ⟨162, (some 162), 6, none⟩, ⟨166, none, 1, none⟩] hc267 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 6, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 5, none⟩, ⟨162, (some 162), 6, none⟩, ⟨166, none, 1, none⟩] 3 5 hc268 hc269 (by decide) hok268 hok269

def hc265 : HCert := HCert.splitE 1 5 hc266 hc267
theorem hok265 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 5, none⟩, ⟨162, (some 162), 6, none⟩, ⟨166, none, 1, none⟩] hc265 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 5, none⟩, ⟨162, (some 162), 6, none⟩, ⟨166, none, 1, none⟩] 1 5 hc266 hc267 (by decide) hok266 hok267

def hc263 : HCert := HCert.splitE 4 5 hc264 hc265
theorem hok263 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 5, none⟩, ⟨162, (some 162), 5, none⟩, ⟨166, none, 1, none⟩] hc263 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 5, none⟩, ⟨162, (some 162), 5, none⟩, ⟨166, none, 1, none⟩] 4 5 hc264 hc265 (by decide) hok264 hok265

def hc261 : HCert := HCert.splitE 4 4 hc262 hc263
theorem hok261 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 5, none⟩, ⟨162, (some 162), 4, none⟩, ⟨166, none, 1, none⟩] hc261 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 5, none⟩, ⟨162, (some 162), 4, none⟩, ⟨166, none, 1, none⟩] 4 4 hc262 hc263 (by decide) hok262 hok263

def hc259 : HCert := HCert.splitE 3 4 hc260 hc261
theorem hok259 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨162, (some 162), 4, none⟩, ⟨166, none, 1, none⟩] hc259 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 5, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨162, (some 162), 4, none⟩, ⟨166, none, 1, none⟩] 3 4 hc260 hc261 (by decide) hok260 hok261

def hc257 : HCert := HCert.splitE 1 4 hc258 hc259
theorem hok257 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨162, (some 162), 4, none⟩, ⟨166, none, 1, none⟩] hc257 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨162, (some 162), 4, none⟩, ⟨166, none, 1, none⟩] 1 4 hc258 hc259 (by decide) hok258 hok259

def hc255 : HCert := HCert.splitE 4 3 hc256 hc257
theorem hok255 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨162, (some 162), 3, none⟩, ⟨166, none, 1, none⟩] hc255 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨162, (some 162), 3, none⟩, ⟨166, none, 1, none⟩] 4 3 hc256 hc257 (by decide) hok256 hok257

def hc253 : HCert := HCert.splitE 4 2 hc254 hc255
theorem hok253 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] hc253 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 4, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] 4 2 hc254 hc255 (by decide) hok254 hok255

def hc251 : HCert := HCert.splitE 3 3 hc252 hc253
theorem hok251 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 3, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] hc251 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 3, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] 3 3 hc252 hc253 (by decide) hok252 hok253

def hc249 : HCert := HCert.splitE 3 2 hc250 hc251
theorem hok249 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] hc249 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨60, (some 60), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] 3 2 hc250 hc251 (by decide) hok250 hok251

def hc248 : HCert := HCert.splitE 2 2 hc249 hc282
theorem hok248 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] hc248 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 4, none⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] 2 2 hc249 hc282 (by decide) hok249 hok282

def hc246 : HCert := HCert.splitE 1 3 hc247 hc248
theorem hok246 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 3, none⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] hc246 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 3, none⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] 1 3 hc247 hc248 (by decide) hok247 hok248

def hc244 : HCert := HCert.splitE 1 2 hc245 hc246
theorem hok244 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] hc244 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] 1 2 hc245 hc246 (by decide) hok245 hok246

def hc243 : HCert := HCert.splitE 0 2 hc244 hc283
theorem hok243 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] hc243 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 2, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] 0 2 hc244 hc283 (by decide) hok244 hok283

def hc241 : HCert := HCert.splitE 3 1 hc242 hc243
theorem hok241 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 1, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] hc241 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨60, (some 60), 1, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] 3 1 hc242 hc243 (by decide) hok242 hok243

def hc239 : HCert := HCert.splitE 2 1 hc240 hc241
theorem hok239 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] hc239 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] 2 1 hc240 hc241 (by decide) hok240 hok241

def hc237 : HCert := HCert.splitE 1 1 hc238 hc239
theorem hok237 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] hc237 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨162, (some 162), 2, none⟩, ⟨166, none, 1, none⟩] 1 1 hc238 hc239 (by decide) hok238 hok239

def hc235 : HCert := HCert.splitE 4 1 hc236 hc237
theorem hok235 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨166, none, 1, none⟩] hc235 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 2, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨166, none, 1, none⟩] 4 1 hc236 hc237 (by decide) hok236 hok237

def hc233 : HCert := HCert.splitE 0 1 hc234 hc235
theorem hok233 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨166, none, 1, none⟩] hc233 = true :=
  @splitE_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨166, none, 1, none⟩] 0 1 hc234 hc235 (by decide) hok234 hok235

def hc231 : HCert := HCert.splitP 5 165 hc232 hc233
theorem hok231 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨163, none, 1, none⟩] hc231 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨163, none, 1, none⟩] 5 165 hc232 hc233 (by decide) hok232 hok233

def hc230 : HCert := HCert.tight 4 hc231
theorem hok230 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨62, none, 1, none⟩] hc230 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨62, none, 1, none⟩] 4 hc231 (by decide) hok231

def hc229 : HCert := HCert.splitP 4 162 hc230 hc284
theorem hok229 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨162, none, 1, none⟩, ⟨62, none, 1, none⟩] hc229 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨162, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 162 hc230 hc284 (by decide) hok230 hok284

def hc227 : HCert := HCert.splitP 4 161 hc228 hc229
theorem hok227 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨157, none, 1, none⟩, ⟨62, none, 1, none⟩] hc227 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨157, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 161 hc228 hc229 (by decide) hok228 hok229

def hc225 : HCert := HCert.splitP 4 156 hc226 hc227
theorem hok225 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨156, none, 1, none⟩, ⟨62, none, 1, none⟩] hc225 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨156, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 156 hc226 hc227 (by decide) hok226 hok227

def hc223 : HCert := HCert.splitP 4 155 hc224 hc225
theorem hok223 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨151, none, 1, none⟩, ⟨62, none, 1, none⟩] hc223 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨151, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 155 hc224 hc225 (by decide) hok224 hok225

def hc221 : HCert := HCert.splitP 4 150 hc222 hc223
theorem hok221 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨150, none, 1, none⟩, ⟨62, none, 1, none⟩] hc221 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨150, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 150 hc222 hc223 (by decide) hok222 hok223

def hc219 : HCert := HCert.splitP 4 149 hc220 hc221
theorem hok219 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨149, none, 1, none⟩, ⟨62, none, 1, none⟩] hc219 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨149, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 149 hc220 hc221 (by decide) hok220 hok221

def hc217 : HCert := HCert.splitP 4 148 hc218 hc219
theorem hok217 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨148, none, 1, none⟩, ⟨62, none, 1, none⟩] hc217 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨148, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 148 hc218 hc219 (by decide) hok218 hok219

def hc215 : HCert := HCert.splitP 4 147 hc216 hc217
theorem hok215 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨139, none, 1, none⟩, ⟨62, none, 1, none⟩] hc215 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨139, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 147 hc216 hc217 (by decide) hok216 hok217

def hc213 : HCert := HCert.splitP 4 138 hc214 hc215
theorem hok213 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨138, none, 1, none⟩, ⟨62, none, 1, none⟩] hc213 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨138, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 138 hc214 hc215 (by decide) hok214 hok215

def hc211 : HCert := HCert.splitP 4 137 hc212 hc213
theorem hok211 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨137, none, 1, none⟩, ⟨62, none, 1, none⟩] hc211 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨137, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 137 hc212 hc213 (by decide) hok212 hok213

def hc209 : HCert := HCert.splitP 4 136 hc210 hc211
theorem hok209 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨136, none, 1, none⟩, ⟨62, none, 1, none⟩] hc209 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨136, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 136 hc210 hc211 (by decide) hok210 hok211

def hc207 : HCert := HCert.splitP 4 135 hc208 hc209
theorem hok207 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨131, none, 1, none⟩, ⟨62, none, 1, none⟩] hc207 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨131, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 135 hc208 hc209 (by decide) hok208 hok209

def hc205 : HCert := HCert.splitP 4 130 hc206 hc207
theorem hok205 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨130, none, 1, none⟩, ⟨62, none, 1, none⟩] hc205 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨130, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 130 hc206 hc207 (by decide) hok206 hok207

def hc203 : HCert := HCert.splitP 4 129 hc204 hc205
theorem hok203 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨127, none, 1, none⟩, ⟨62, none, 1, none⟩] hc203 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨127, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 129 hc204 hc205 (by decide) hok204 hok205

def hc201 : HCert := HCert.splitP 4 126 hc202 hc203
theorem hok201 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨126, none, 1, none⟩, ⟨62, none, 1, none⟩] hc201 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨126, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 126 hc202 hc203 (by decide) hok202 hok203

def hc199 : HCert := HCert.splitP 4 125 hc200 hc201
theorem hok199 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨113, none, 1, none⟩, ⟨62, none, 1, none⟩] hc199 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨113, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 125 hc200 hc201 (by decide) hok200 hok201

def hc197 : HCert := HCert.splitP 4 112 hc198 hc199
theorem hok197 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨112, none, 1, none⟩, ⟨62, none, 1, none⟩] hc197 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨112, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 112 hc198 hc199 (by decide) hok198 hok199

def hc195 : HCert := HCert.splitP 4 111 hc196 hc197
theorem hok195 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨109, none, 1, none⟩, ⟨62, none, 1, none⟩] hc195 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨109, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 111 hc196 hc197 (by decide) hok196 hok197

def hc42 : HCert := HCert.splitP 4 108 hc43 hc195
theorem hok42 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨108, none, 1, none⟩, ⟨62, none, 1, none⟩] hc42 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨108, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 108 hc43 hc195 (by decide) hok43 hok195

def hc40 : HCert := HCert.splitP 4 107 hc41 hc42
theorem hok40 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨107, none, 1, none⟩, ⟨62, none, 1, none⟩] hc40 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨107, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 107 hc41 hc42 (by decide) hok41 hok42

def hc38 : HCert := HCert.splitP 4 106 hc39 hc40
theorem hok38 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨106, none, 1, none⟩, ⟨62, none, 1, none⟩] hc38 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨106, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 106 hc39 hc40 (by decide) hok39 hok40

def hc36 : HCert := HCert.splitP 4 105 hc37 hc38
theorem hok36 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨103, none, 1, none⟩, ⟨62, none, 1, none⟩] hc36 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨103, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 105 hc37 hc38 (by decide) hok37 hok38

def hc34 : HCert := HCert.splitP 4 102 hc35 hc36
theorem hok34 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨102, none, 1, none⟩, ⟨62, none, 1, none⟩] hc34 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨102, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 102 hc35 hc36 (by decide) hok35 hok36

def hc32 : HCert := HCert.splitP 4 101 hc33 hc34
theorem hok32 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨101, none, 1, none⟩, ⟨62, none, 1, none⟩] hc32 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨101, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 101 hc33 hc34 (by decide) hok33 hok34

def hc30 : HCert := HCert.splitP 4 100 hc31 hc32
theorem hok30 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨100, none, 1, none⟩, ⟨62, none, 1, none⟩] hc30 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨100, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 100 hc31 hc32 (by decide) hok31 hok32

def hc28 : HCert := HCert.splitP 4 99 hc29 hc30
theorem hok28 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨97, none, 1, none⟩, ⟨62, none, 1, none⟩] hc28 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨97, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 99 hc29 hc30 (by decide) hok29 hok30

def hc26 : HCert := HCert.splitP 4 96 hc27 hc28
theorem hok26 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨96, none, 1, none⟩, ⟨62, none, 1, none⟩] hc26 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨96, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 96 hc27 hc28 (by decide) hok27 hok28

def hc24 : HCert := HCert.splitP 4 95 hc25 hc26
theorem hok24 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨89, none, 1, none⟩, ⟨62, none, 1, none⟩] hc24 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨89, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 95 hc25 hc26 (by decide) hok25 hok26

def hc22 : HCert := HCert.splitP 4 88 hc23 hc24
theorem hok22 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨88, none, 1, none⟩, ⟨62, none, 1, none⟩] hc22 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨88, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 88 hc23 hc24 (by decide) hok23 hok24

def hc20 : HCert := HCert.splitP 4 87 hc21 hc22
theorem hok20 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨83, none, 1, none⟩, ⟨62, none, 1, none⟩] hc20 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨83, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 87 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 4 82 hc19 hc20
theorem hok18 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨82, none, 1, none⟩, ⟨62, none, 1, none⟩] hc18 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨82, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 82 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 4 81 hc17 hc18
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨79, none, 1, none⟩, ⟨62, none, 1, none⟩] hc16 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨79, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 81 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 4 78 hc15 hc16
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨78, none, 1, none⟩, ⟨62, none, 1, none⟩] hc14 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨78, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 78 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 4 77 hc13 hc14
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨73, none, 1, none⟩, ⟨62, none, 1, none⟩] hc12 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨73, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 77 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 4 72 hc11 hc12
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨72, none, 1, none⟩, ⟨62, none, 1, none⟩] hc10 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨72, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 72 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 4 71 hc9 hc10
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨71, none, 1, none⟩, ⟨62, none, 1, none⟩] hc8 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨71, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 71 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 4 70 hc7 hc8
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨70, none, 1, none⟩, ⟨62, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨70, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 70 hc7 hc8 (by decide) hok7 hok8

def hc4 : HCert := HCert.splitP 4 69 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨67, none, 1, none⟩, ⟨62, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨67, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 69 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 4 66 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨62, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨66, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 66 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 4 65 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, none, 1, none⟩, ⟨62, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, none, 1, none⟩, ⟨62, none, 1, none⟩] 4 65 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, none, 1, none⟩, ⟨62, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R23Box

#print axioms LibAOmega6Q5R23Box.cert_ok

#print axioms LibAOmega6Q5R23Box.hok1
#print axioms LibAOmega6Q5R23Box.hok3
#print axioms LibAOmega6Q5R23Box.hok5
#print axioms LibAOmega6Q5R23Box.hok7
#print axioms LibAOmega6Q5R23Box.hok9
#print axioms LibAOmega6Q5R23Box.hok11
#print axioms LibAOmega6Q5R23Box.hok13
#print axioms LibAOmega6Q5R23Box.hok15
#print axioms LibAOmega6Q5R23Box.hok17
#print axioms LibAOmega6Q5R23Box.hok19
#print axioms LibAOmega6Q5R23Box.hok21
#print axioms LibAOmega6Q5R23Box.hok23
#print axioms LibAOmega6Q5R23Box.hok25
#print axioms LibAOmega6Q5R23Box.hok27
#print axioms LibAOmega6Q5R23Box.hok29
#print axioms LibAOmega6Q5R23Box.hok31
#print axioms LibAOmega6Q5R23Box.hok33
#print axioms LibAOmega6Q5R23Box.hok35
#print axioms LibAOmega6Q5R23Box.hok37
#print axioms LibAOmega6Q5R23Box.hok39
#print axioms LibAOmega6Q5R23Box.hok41
#print axioms LibAOmega6Q5R23Box.hok45
#print axioms LibAOmega6Q5R23Box.hok47
#print axioms LibAOmega6Q5R23Box.hok50
#print axioms LibAOmega6Q5R23Box.hok52
#print axioms LibAOmega6Q5R23Box.hok54
#print axioms LibAOmega6Q5R23Box.hok56
#print axioms LibAOmega6Q5R23Box.hok58
#print axioms LibAOmega6Q5R23Box.hok61
#print axioms LibAOmega6Q5R23Box.hok63
#print axioms LibAOmega6Q5R23Box.hok65
#print axioms LibAOmega6Q5R23Box.hok67
#print axioms LibAOmega6Q5R23Box.hok69
#print axioms LibAOmega6Q5R23Box.hok71
#print axioms LibAOmega6Q5R23Box.hok73
#print axioms LibAOmega6Q5R23Box.hok75
#print axioms LibAOmega6Q5R23Box.hok77
#print axioms LibAOmega6Q5R23Box.hok79
#print axioms LibAOmega6Q5R23Box.hok81
#print axioms LibAOmega6Q5R23Box.hok83
#print axioms LibAOmega6Q5R23Box.hok86
#print axioms LibAOmega6Q5R23Box.hok88
#print axioms LibAOmega6Q5R23Box.hok90
#print axioms LibAOmega6Q5R23Box.hok92
#print axioms LibAOmega6Q5R23Box.hok94
#print axioms LibAOmega6Q5R23Box.hok96
#print axioms LibAOmega6Q5R23Box.hok98
#print axioms LibAOmega6Q5R23Box.hok100
#print axioms LibAOmega6Q5R23Box.hok102
#print axioms LibAOmega6Q5R23Box.hok104
#print axioms LibAOmega6Q5R23Box.hok106
#print axioms LibAOmega6Q5R23Box.hok108
#print axioms LibAOmega6Q5R23Box.hok110
#print axioms LibAOmega6Q5R23Box.hok112
#print axioms LibAOmega6Q5R23Box.hok114
#print axioms LibAOmega6Q5R23Box.hok118
#print axioms LibAOmega6Q5R23Box.hok119
#print axioms LibAOmega6Q5R23Box.hok120
#print axioms LibAOmega6Q5R23Box.hok122
#print axioms LibAOmega6Q5R23Box.hok130
#print axioms LibAOmega6Q5R23Box.hok131
#print axioms LibAOmega6Q5R23Box.hok132
#print axioms LibAOmega6Q5R23Box.hok133
#print axioms LibAOmega6Q5R23Box.hok134
#print axioms LibAOmega6Q5R23Box.hok135
#print axioms LibAOmega6Q5R23Box.hok136
#print axioms LibAOmega6Q5R23Box.hok137
#print axioms LibAOmega6Q5R23Box.hok139
#print axioms LibAOmega6Q5R23Box.hok141
#print axioms LibAOmega6Q5R23Box.hok143
#print axioms LibAOmega6Q5R23Box.hok145
#print axioms LibAOmega6Q5R23Box.hok147
#print axioms LibAOmega6Q5R23Box.hok149
#print axioms LibAOmega6Q5R23Box.hok151
#print axioms LibAOmega6Q5R23Box.hok153
#print axioms LibAOmega6Q5R23Box.hok155
#print axioms LibAOmega6Q5R23Box.hok157
#print axioms LibAOmega6Q5R23Box.hok159
#print axioms LibAOmega6Q5R23Box.hok161
#print axioms LibAOmega6Q5R23Box.hok163
#print axioms LibAOmega6Q5R23Box.hok165
#print axioms LibAOmega6Q5R23Box.hok167
#print axioms LibAOmega6Q5R23Box.hok169
#print axioms LibAOmega6Q5R23Box.hok173
#print axioms LibAOmega6Q5R23Box.hok174
#print axioms LibAOmega6Q5R23Box.hok175
#print axioms LibAOmega6Q5R23Box.hok177
#print axioms LibAOmega6Q5R23Box.hok185
#print axioms LibAOmega6Q5R23Box.hok186
#print axioms LibAOmega6Q5R23Box.hok187
#print axioms LibAOmega6Q5R23Box.hok188
#print axioms LibAOmega6Q5R23Box.hok189
#print axioms LibAOmega6Q5R23Box.hok190
#print axioms LibAOmega6Q5R23Box.hok191
#print axioms LibAOmega6Q5R23Box.hok192
#print axioms LibAOmega6Q5R23Box.hok193
#print axioms LibAOmega6Q5R23Box.hok194
#print axioms LibAOmega6Q5R23Box.hok196
#print axioms LibAOmega6Q5R23Box.hok198
#print axioms LibAOmega6Q5R23Box.hok200
#print axioms LibAOmega6Q5R23Box.hok202
#print axioms LibAOmega6Q5R23Box.hok204
#print axioms LibAOmega6Q5R23Box.hok206
#print axioms LibAOmega6Q5R23Box.hok208
#print axioms LibAOmega6Q5R23Box.hok210
#print axioms LibAOmega6Q5R23Box.hok212
#print axioms LibAOmega6Q5R23Box.hok214
#print axioms LibAOmega6Q5R23Box.hok216
#print axioms LibAOmega6Q5R23Box.hok218
#print axioms LibAOmega6Q5R23Box.hok220
#print axioms LibAOmega6Q5R23Box.hok222
#print axioms LibAOmega6Q5R23Box.hok224
#print axioms LibAOmega6Q5R23Box.hok226
#print axioms LibAOmega6Q5R23Box.hok228
#print axioms LibAOmega6Q5R23Box.hok232
#print axioms LibAOmega6Q5R23Box.hok234
#print axioms LibAOmega6Q5R23Box.hok236
#print axioms LibAOmega6Q5R23Box.hok238
#print axioms LibAOmega6Q5R23Box.hok240
#print axioms LibAOmega6Q5R23Box.hok242
#print axioms LibAOmega6Q5R23Box.hok245
#print axioms LibAOmega6Q5R23Box.hok247
#print axioms LibAOmega6Q5R23Box.hok250
#print axioms LibAOmega6Q5R23Box.hok252
#print axioms LibAOmega6Q5R23Box.hok254
#print axioms LibAOmega6Q5R23Box.hok256
#print axioms LibAOmega6Q5R23Box.hok258
#print axioms LibAOmega6Q5R23Box.hok260
#print axioms LibAOmega6Q5R23Box.hok262
#print axioms LibAOmega6Q5R23Box.hok264
#print axioms LibAOmega6Q5R23Box.hok266
#print axioms LibAOmega6Q5R23Box.hok268
#print axioms LibAOmega6Q5R23Box.hok270
#print axioms LibAOmega6Q5R23Box.hok272
#print axioms LibAOmega6Q5R23Box.hok275
#print axioms LibAOmega6Q5R23Box.hok276
#print axioms LibAOmega6Q5R23Box.hok278
#print axioms LibAOmega6Q5R23Box.hok280
#print axioms LibAOmega6Q5R23Box.hok281
#print axioms LibAOmega6Q5R23Box.hok282
#print axioms LibAOmega6Q5R23Box.hok283
#print axioms LibAOmega6Q5R23Box.hok284
#print axioms LibAOmega6Q5R23Box.hok117
#print axioms LibAOmega6Q5R23Box.hok116
#print axioms LibAOmega6Q5R23Box.hok129
#print axioms LibAOmega6Q5R23Box.hok128
#print axioms LibAOmega6Q5R23Box.hok127
#print axioms LibAOmega6Q5R23Box.hok126
#print axioms LibAOmega6Q5R23Box.hok125
#print axioms LibAOmega6Q5R23Box.hok124
#print axioms LibAOmega6Q5R23Box.hok123
#print axioms LibAOmega6Q5R23Box.hok121
#print axioms LibAOmega6Q5R23Box.hok115
#print axioms LibAOmega6Q5R23Box.hok113
#print axioms LibAOmega6Q5R23Box.hok111
#print axioms LibAOmega6Q5R23Box.hok109
#print axioms LibAOmega6Q5R23Box.hok107
#print axioms LibAOmega6Q5R23Box.hok105
#print axioms LibAOmega6Q5R23Box.hok103
#print axioms LibAOmega6Q5R23Box.hok101
#print axioms LibAOmega6Q5R23Box.hok99
#print axioms LibAOmega6Q5R23Box.hok97
#print axioms LibAOmega6Q5R23Box.hok95
#print axioms LibAOmega6Q5R23Box.hok93
#print axioms LibAOmega6Q5R23Box.hok91
#print axioms LibAOmega6Q5R23Box.hok89
#print axioms LibAOmega6Q5R23Box.hok87
#print axioms LibAOmega6Q5R23Box.hok85
#print axioms LibAOmega6Q5R23Box.hok172
#print axioms LibAOmega6Q5R23Box.hok171
#print axioms LibAOmega6Q5R23Box.hok184
#print axioms LibAOmega6Q5R23Box.hok183
#print axioms LibAOmega6Q5R23Box.hok182
#print axioms LibAOmega6Q5R23Box.hok181
#print axioms LibAOmega6Q5R23Box.hok180
#print axioms LibAOmega6Q5R23Box.hok179
#print axioms LibAOmega6Q5R23Box.hok178
#print axioms LibAOmega6Q5R23Box.hok176
#print axioms LibAOmega6Q5R23Box.hok170
#print axioms LibAOmega6Q5R23Box.hok168
#print axioms LibAOmega6Q5R23Box.hok166
#print axioms LibAOmega6Q5R23Box.hok164
#print axioms LibAOmega6Q5R23Box.hok162
#print axioms LibAOmega6Q5R23Box.hok160
#print axioms LibAOmega6Q5R23Box.hok158
#print axioms LibAOmega6Q5R23Box.hok156
#print axioms LibAOmega6Q5R23Box.hok154
#print axioms LibAOmega6Q5R23Box.hok152
#print axioms LibAOmega6Q5R23Box.hok150
#print axioms LibAOmega6Q5R23Box.hok148
#print axioms LibAOmega6Q5R23Box.hok146
#print axioms LibAOmega6Q5R23Box.hok144
#print axioms LibAOmega6Q5R23Box.hok142
#print axioms LibAOmega6Q5R23Box.hok140
#print axioms LibAOmega6Q5R23Box.hok138
#print axioms LibAOmega6Q5R23Box.hok84
#print axioms LibAOmega6Q5R23Box.hok82
#print axioms LibAOmega6Q5R23Box.hok80
#print axioms LibAOmega6Q5R23Box.hok78
#print axioms LibAOmega6Q5R23Box.hok76
#print axioms LibAOmega6Q5R23Box.hok74
#print axioms LibAOmega6Q5R23Box.hok72
#print axioms LibAOmega6Q5R23Box.hok70
#print axioms LibAOmega6Q5R23Box.hok68
#print axioms LibAOmega6Q5R23Box.hok66
#print axioms LibAOmega6Q5R23Box.hok64
#print axioms LibAOmega6Q5R23Box.hok62
#print axioms LibAOmega6Q5R23Box.hok60
#print axioms LibAOmega6Q5R23Box.hok59
#print axioms LibAOmega6Q5R23Box.hok57
#print axioms LibAOmega6Q5R23Box.hok55
#print axioms LibAOmega6Q5R23Box.hok53
#print axioms LibAOmega6Q5R23Box.hok51
#print axioms LibAOmega6Q5R23Box.hok49
#print axioms LibAOmega6Q5R23Box.hok48
#print axioms LibAOmega6Q5R23Box.hok46
#print axioms LibAOmega6Q5R23Box.hok44
#print axioms LibAOmega6Q5R23Box.hok43
#print axioms LibAOmega6Q5R23Box.hok274
#print axioms LibAOmega6Q5R23Box.hok279
#print axioms LibAOmega6Q5R23Box.hok277
#print axioms LibAOmega6Q5R23Box.hok273
#print axioms LibAOmega6Q5R23Box.hok271
#print axioms LibAOmega6Q5R23Box.hok269
#print axioms LibAOmega6Q5R23Box.hok267
#print axioms LibAOmega6Q5R23Box.hok265
#print axioms LibAOmega6Q5R23Box.hok263
#print axioms LibAOmega6Q5R23Box.hok261
#print axioms LibAOmega6Q5R23Box.hok259
#print axioms LibAOmega6Q5R23Box.hok257
#print axioms LibAOmega6Q5R23Box.hok255
#print axioms LibAOmega6Q5R23Box.hok253
#print axioms LibAOmega6Q5R23Box.hok251
#print axioms LibAOmega6Q5R23Box.hok249
#print axioms LibAOmega6Q5R23Box.hok248
#print axioms LibAOmega6Q5R23Box.hok246
#print axioms LibAOmega6Q5R23Box.hok244
#print axioms LibAOmega6Q5R23Box.hok243
#print axioms LibAOmega6Q5R23Box.hok241
#print axioms LibAOmega6Q5R23Box.hok239
#print axioms LibAOmega6Q5R23Box.hok237
#print axioms LibAOmega6Q5R23Box.hok235
#print axioms LibAOmega6Q5R23Box.hok233
#print axioms LibAOmega6Q5R23Box.hok231
#print axioms LibAOmega6Q5R23Box.hok230
#print axioms LibAOmega6Q5R23Box.hok229
#print axioms LibAOmega6Q5R23Box.hok227
#print axioms LibAOmega6Q5R23Box.hok225
#print axioms LibAOmega6Q5R23Box.hok223
#print axioms LibAOmega6Q5R23Box.hok221
#print axioms LibAOmega6Q5R23Box.hok219
#print axioms LibAOmega6Q5R23Box.hok217
#print axioms LibAOmega6Q5R23Box.hok215
#print axioms LibAOmega6Q5R23Box.hok213
#print axioms LibAOmega6Q5R23Box.hok211
#print axioms LibAOmega6Q5R23Box.hok209
#print axioms LibAOmega6Q5R23Box.hok207
#print axioms LibAOmega6Q5R23Box.hok205
#print axioms LibAOmega6Q5R23Box.hok203
#print axioms LibAOmega6Q5R23Box.hok201
#print axioms LibAOmega6Q5R23Box.hok199
#print axioms LibAOmega6Q5R23Box.hok197
#print axioms LibAOmega6Q5R23Box.hok195
#print axioms LibAOmega6Q5R23Box.hok42
#print axioms LibAOmega6Q5R23Box.hok40
#print axioms LibAOmega6Q5R23Box.hok38
#print axioms LibAOmega6Q5R23Box.hok36
#print axioms LibAOmega6Q5R23Box.hok34
#print axioms LibAOmega6Q5R23Box.hok32
#print axioms LibAOmega6Q5R23Box.hok30
#print axioms LibAOmega6Q5R23Box.hok28
#print axioms LibAOmega6Q5R23Box.hok26
#print axioms LibAOmega6Q5R23Box.hok24
#print axioms LibAOmega6Q5R23Box.hok22
#print axioms LibAOmega6Q5R23Box.hok20
#print axioms LibAOmega6Q5R23Box.hok18
#print axioms LibAOmega6Q5R23Box.hok16
#print axioms LibAOmega6Q5R23Box.hok14
#print axioms LibAOmega6Q5R23Box.hok12
#print axioms LibAOmega6Q5R23Box.hok10
#print axioms LibAOmega6Q5R23Box.hok8
#print axioms LibAOmega6Q5R23Box.hok6
#print axioms LibAOmega6Q5R23Box.hok4
#print axioms LibAOmega6Q5R23Box.hok2
#print axioms LibAOmega6Q5R23Box.hok0
