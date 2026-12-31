/-
  lib/AOmega6Q5R72Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R72 above the chunks (13 inner nodes, 1 holes, 12 chunks in 1 modules, 16423 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R72C00

set_option maxRecDepth 100000

namespace LibAOmega6Q5R72Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R72C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, (some 57), 1, none⟩, ⟨54, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R72C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R72C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨54, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R72C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R72C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨59, (some 59), 1, none⟩, ⟨54, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R72C00.ok5

def hc7 : HCert := HCert.base LibAOmega6Q5R72C00.c7
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨54, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q5R72C00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q5R72C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨61, (some 65), 1, none⟩, ⟨54, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R72C00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q5R72C00.c11
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨66, (some 66), 1, none⟩, ⟨54, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5R72C00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5R72C00.c13
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨67, (some 69), 1, none⟩, ⟨54, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5R72C00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q5R72C00.c15
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨54, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q5R72C00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q5R72C00.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨71, (some 71), 1, none⟩, ⟨54, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R72C00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q5R72C00.c19
theorem hok19 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨54, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q5R72C00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q5R72C00.c21
theorem hok21 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨73, (some 77), 1, none⟩, ⟨54, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q5R72C00.ok21

def hc25 : HCert := HCert.base LibAOmega6Q5R72C00.c25
theorem hok25 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨79, none, 1, none⟩, ⟨54, none, 1, none⟩] hc25 = true := base_okH LibAOmega6Q5R72C00.ok25

def hc24 : HCert := HCert.hole
theorem hok24 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨79, none, 1, none⟩] hc24 = true := hole_okH (by decide)

def hc23 : HCert := HCert.tight 4 hc24
theorem hok23 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨54, none, 1, none⟩] hc23 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨54, none, 1, none⟩] 4 hc24 (by decide) hok24

def hc22 : HCert := HCert.splitP 4 78 hc23 hc25
theorem hok22 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨78, none, 1, none⟩, ⟨54, none, 1, none⟩] hc22 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨78, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 78 hc23 hc25 (by decide) hok23 hok25

def hc20 : HCert := HCert.splitP 4 77 hc21 hc22
theorem hok20 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨73, none, 1, none⟩, ⟨54, none, 1, none⟩] hc20 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨73, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 77 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 4 72 hc19 hc20
theorem hok18 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨72, none, 1, none⟩, ⟨54, none, 1, none⟩] hc18 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨72, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 72 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 4 71 hc17 hc18
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨71, none, 1, none⟩, ⟨54, none, 1, none⟩] hc16 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨71, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 71 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 4 70 hc15 hc16
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨70, none, 1, none⟩, ⟨54, none, 1, none⟩] hc14 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨70, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 70 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 4 69 hc13 hc14
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨67, none, 1, none⟩, ⟨54, none, 1, none⟩] hc12 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨67, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 69 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 4 66 hc11 hc12
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨66, none, 1, none⟩, ⟨54, none, 1, none⟩] hc10 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨66, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 66 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 4 65 hc9 hc10
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨61, none, 1, none⟩, ⟨54, none, 1, none⟩] hc8 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨61, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 65 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 4 60 hc7 hc8
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨60, none, 1, none⟩, ⟨54, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨60, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 60 hc7 hc8 (by decide) hok7 hok8

def hc4 : HCert := HCert.splitP 4 59 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨59, none, 1, none⟩, ⟨54, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨59, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 59 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 4 58 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨58, none, 1, none⟩, ⟨54, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨58, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 58 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 4 57 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨54, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨54, none, 1, none⟩] 4 57 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨53, none, 1, none⟩, ⟨54, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R72Box

#print axioms LibAOmega6Q5R72Box.cert_ok

#print axioms LibAOmega6Q5R72Box.hok1
#print axioms LibAOmega6Q5R72Box.hok3
#print axioms LibAOmega6Q5R72Box.hok5
#print axioms LibAOmega6Q5R72Box.hok7
#print axioms LibAOmega6Q5R72Box.hok9
#print axioms LibAOmega6Q5R72Box.hok11
#print axioms LibAOmega6Q5R72Box.hok13
#print axioms LibAOmega6Q5R72Box.hok15
#print axioms LibAOmega6Q5R72Box.hok17
#print axioms LibAOmega6Q5R72Box.hok19
#print axioms LibAOmega6Q5R72Box.hok21
#print axioms LibAOmega6Q5R72Box.hok25
#print axioms LibAOmega6Q5R72Box.hok24
#print axioms LibAOmega6Q5R72Box.hok23
#print axioms LibAOmega6Q5R72Box.hok22
#print axioms LibAOmega6Q5R72Box.hok20
#print axioms LibAOmega6Q5R72Box.hok18
#print axioms LibAOmega6Q5R72Box.hok16
#print axioms LibAOmega6Q5R72Box.hok14
#print axioms LibAOmega6Q5R72Box.hok12
#print axioms LibAOmega6Q5R72Box.hok10
#print axioms LibAOmega6Q5R72Box.hok8
#print axioms LibAOmega6Q5R72Box.hok6
#print axioms LibAOmega6Q5R72Box.hok4
#print axioms LibAOmega6Q5R72Box.hok2
#print axioms LibAOmega6Q5R72Box.hok0
