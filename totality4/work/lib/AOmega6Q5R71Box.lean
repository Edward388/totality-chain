/-
  lib/AOmega6Q5R71Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R71 above the chunks (9 inner nodes, 1 holes, 8 chunks in 1 modules, 23773 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R71C00

set_option maxRecDepth 100000

namespace LibAOmega6Q5R71Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R71C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨43, (some 45), 1, none⟩, ⟨44, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R71C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R71C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨44, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R71C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R71C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨47, (some 51), 1, none⟩, ⟨44, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R71C00.ok5

def hc7 : HCert := HCert.base LibAOmega6Q5R71C00.c7
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨44, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q5R71C00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q5R71C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨53, (some 57), 1, none⟩, ⟨44, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R71C00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q5R71C00.c11
theorem hok11 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨44, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q5R71C00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q5R71C00.c13
theorem hok13 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨59, (some 59), 1, none⟩, ⟨44, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q5R71C00.ok13

def hc17 : HCert := HCert.base LibAOmega6Q5R71C00.c17
theorem hok17 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨61, none, 1, none⟩, ⟨44, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q5R71C00.ok17

def hc16 : HCert := HCert.hole
theorem hok16 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨61, none, 1, none⟩] hc16 = true := hole_okH (by decide)

def hc15 : HCert := HCert.tight 4 hc16
theorem hok15 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨44, none, 1, none⟩] hc15 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨44, none, 1, none⟩] 4 hc16 (by decide) hok16

def hc14 : HCert := HCert.splitP 4 60 hc15 hc17
theorem hok14 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨60, none, 1, none⟩, ⟨44, none, 1, none⟩] hc14 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨60, none, 1, none⟩, ⟨44, none, 1, none⟩] 4 60 hc15 hc17 (by decide) hok15 hok17

def hc12 : HCert := HCert.splitP 4 59 hc13 hc14
theorem hok12 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨59, none, 1, none⟩, ⟨44, none, 1, none⟩] hc12 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨59, none, 1, none⟩, ⟨44, none, 1, none⟩] 4 59 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 4 58 hc11 hc12
theorem hok10 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨58, none, 1, none⟩, ⟨44, none, 1, none⟩] hc10 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨58, none, 1, none⟩, ⟨44, none, 1, none⟩] 4 58 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 4 57 hc9 hc10
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨53, none, 1, none⟩, ⟨44, none, 1, none⟩] hc8 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨53, none, 1, none⟩, ⟨44, none, 1, none⟩] 4 57 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 4 52 hc7 hc8
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨52, none, 1, none⟩, ⟨44, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨52, none, 1, none⟩, ⟨44, none, 1, none⟩] 4 52 hc7 hc8 (by decide) hok7 hok8

def hc4 : HCert := HCert.splitP 4 51 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨47, none, 1, none⟩, ⟨44, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨47, none, 1, none⟩, ⟨44, none, 1, none⟩] 4 51 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 4 46 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨46, none, 1, none⟩, ⟨44, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨46, none, 1, none⟩, ⟨44, none, 1, none⟩] 4 46 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 4 45 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨43, none, 1, none⟩, ⟨44, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨43, none, 1, none⟩, ⟨44, none, 1, none⟩] 4 45 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨43, none, 1, none⟩, ⟨44, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R71Box

#print axioms LibAOmega6Q5R71Box.cert_ok

#print axioms LibAOmega6Q5R71Box.hok1
#print axioms LibAOmega6Q5R71Box.hok3
#print axioms LibAOmega6Q5R71Box.hok5
#print axioms LibAOmega6Q5R71Box.hok7
#print axioms LibAOmega6Q5R71Box.hok9
#print axioms LibAOmega6Q5R71Box.hok11
#print axioms LibAOmega6Q5R71Box.hok13
#print axioms LibAOmega6Q5R71Box.hok17
#print axioms LibAOmega6Q5R71Box.hok16
#print axioms LibAOmega6Q5R71Box.hok15
#print axioms LibAOmega6Q5R71Box.hok14
#print axioms LibAOmega6Q5R71Box.hok12
#print axioms LibAOmega6Q5R71Box.hok10
#print axioms LibAOmega6Q5R71Box.hok8
#print axioms LibAOmega6Q5R71Box.hok6
#print axioms LibAOmega6Q5R71Box.hok4
#print axioms LibAOmega6Q5R71Box.hok2
#print axioms LibAOmega6Q5R71Box.hok0
