/-
  lib/AOmega6Q5R64Box.lean — T46 shared library: the certificate tree with holes of AOmega6Q5R64 above the chunks (5 inner nodes, 1 holes, 4 chunks in 1 modules, 7808 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q5RHoles
import lib.AOmega6Q5R64C00

set_option maxRecDepth 100000

namespace LibAOmega6Q5R64Box
open LibABoxRange LibABoxHole

def hc1 : HCert := HCert.base LibAOmega6Q5R64C00.c1
theorem hok1 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨97, (some 99), 1, none⟩, ⟨98, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q5R64C00.ok1

def hc3 : HCert := HCert.base LibAOmega6Q5R64C00.c3
theorem hok3 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨98, none, 1, none⟩] hc3 = true := base_okH LibAOmega6Q5R64C00.ok3

def hc5 : HCert := HCert.base LibAOmega6Q5R64C00.c5
theorem hok5 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨101, (some 101), 1, none⟩, ⟨98, none, 1, none⟩] hc5 = true := base_okH LibAOmega6Q5R64C00.ok5

def hc9 : HCert := HCert.base LibAOmega6Q5R64C00.c9
theorem hok9 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨103, none, 1, none⟩, ⟨98, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q5R64C00.ok9

def hc8 : HCert := HCert.hole
theorem hok8 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨103, none, 1, none⟩] hc8 = true := hole_okH (by decide)

def hc7 : HCert := HCert.tight 4 hc8
theorem hok7 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨98, none, 1, none⟩] hc7 = true :=
  @tight_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨98, none, 1, none⟩] 4 hc8 (by decide) hok8

def hc6 : HCert := HCert.splitP 4 102 hc7 hc9
theorem hok6 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨102, none, 1, none⟩, ⟨98, none, 1, none⟩] hc6 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨102, none, 1, none⟩, ⟨98, none, 1, none⟩] 4 102 hc7 hc9 (by decide) hok7 hok9

def hc4 : HCert := HCert.splitP 4 101 hc5 hc6
theorem hok4 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨101, none, 1, none⟩, ⟨98, none, 1, none⟩] hc4 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨101, none, 1, none⟩, ⟨98, none, 1, none⟩] 4 101 hc5 hc6 (by decide) hok5 hok6

def hc2 : HCert := HCert.splitP 4 100 hc3 hc4
theorem hok2 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨100, none, 1, none⟩, ⟨98, none, 1, none⟩] hc2 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨100, none, 1, none⟩, ⟨98, none, 1, none⟩] 4 100 hc3 hc4 (by decide) hok3 hok4

def hc0 : HCert := HCert.splitP 4 99 hc1 hc2
theorem hok0 : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨97, none, 1, none⟩, ⟨98, none, 1, none⟩] hc0 = true :=
  @splitP_okH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨97, none, 1, none⟩, ⟨98, none, 1, none⟩] 4 99 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH LibAOmega6Q5RHoles.holes [⟨2, (some 2), 1, none⟩, ⟨4, (some 4), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨97, none, 1, none⟩, ⟨98, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q5R64Box

#print axioms LibAOmega6Q5R64Box.cert_ok

#print axioms LibAOmega6Q5R64Box.hok1
#print axioms LibAOmega6Q5R64Box.hok3
#print axioms LibAOmega6Q5R64Box.hok5
#print axioms LibAOmega6Q5R64Box.hok9
#print axioms LibAOmega6Q5R64Box.hok8
#print axioms LibAOmega6Q5R64Box.hok7
#print axioms LibAOmega6Q5R64Box.hok6
#print axioms LibAOmega6Q5R64Box.hok4
#print axioms LibAOmega6Q5R64Box.hok2
#print axioms LibAOmega6Q5R64Box.hok0
