/-
  lib/AOmega6Q7TBox.lean — T46 shared library: the certificate tree with holes of AOmega6Q7T above the chunks (907 inner nodes, 6 holes, 868 chunks in 53 modules, 1001226 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.ABoxHole
import lib.AOmega6Q7TC00
import lib.AOmega6Q7TC01
import lib.AOmega6Q7TC02
import lib.AOmega6Q7TC03
import lib.AOmega6Q7TC04
import lib.AOmega6Q7TC05
import lib.AOmega6Q7TC06
import lib.AOmega6Q7TC07
import lib.AOmega6Q7TC08
import lib.AOmega6Q7TC09
import lib.AOmega6Q7TC10
import lib.AOmega6Q7TC11
import lib.AOmega6Q7TC12
import lib.AOmega6Q7TC13
import lib.AOmega6Q7TC14
import lib.AOmega6Q7TC15
import lib.AOmega6Q7TC16
import lib.AOmega6Q7TC17
import lib.AOmega6Q7TC18
import lib.AOmega6Q7TC19
import lib.AOmega6Q7TC20
import lib.AOmega6Q7TC21
import lib.AOmega6Q7TC22
import lib.AOmega6Q7TC23
import lib.AOmega6Q7TC24
import lib.AOmega6Q7TC25
import lib.AOmega6Q7TC26
import lib.AOmega6Q7TC27
import lib.AOmega6Q7TC28
import lib.AOmega6Q7TC29
import lib.AOmega6Q7TC30
import lib.AOmega6Q7TC31
import lib.AOmega6Q7TC32
import lib.AOmega6Q7TC33
import lib.AOmega6Q7TC34
import lib.AOmega6Q7TC35
import lib.AOmega6Q7TC36
import lib.AOmega6Q7TC37
import lib.AOmega6Q7TC38
import lib.AOmega6Q7TC39
import lib.AOmega6Q7TC40
import lib.AOmega6Q7TC41
import lib.AOmega6Q7TC42
import lib.AOmega6Q7TC43
import lib.AOmega6Q7TC44
import lib.AOmega6Q7TC45
import lib.AOmega6Q7TC46
import lib.AOmega6Q7TC47
import lib.AOmega6Q7TC48
import lib.AOmega6Q7TC49
import lib.AOmega6Q7TC50
import lib.AOmega6Q7TC51
import lib.AOmega6Q7TC52

set_option maxRecDepth 100000

namespace LibAOmega6Q7TBox
open LibABoxRange LibABoxHole

/-- The hole boxes (cells not covered by this certificate). -/
def holes : List (List RB) := [[⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨316, (some 316), 1, none⟩, ⟨317, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨433, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨439, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨443, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨418, (some 418), 1, none⟩, ⟨419, none, 1, none⟩], [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨420, (some 420), 1, none⟩, ⟨421, none, 1, none⟩]]

def hc1 : HCert := HCert.base LibAOmega6Q7TC00.c1
theorem hok1 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨7, (some 9), 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc1 = true := base_okH LibAOmega6Q7TC00.ok1

def hc7 : HCert := HCert.base LibAOmega6Q7TC00.c7
theorem hok7 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, (some 11), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc7 = true := base_okH LibAOmega6Q7TC00.ok7

def hc9 : HCert := HCert.base LibAOmega6Q7TC00.c9
theorem hok9 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc9 = true := base_okH LibAOmega6Q7TC00.ok9

def hc11 : HCert := HCert.base LibAOmega6Q7TC00.c11
theorem hok11 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨13, (some 15), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc11 = true := base_okH LibAOmega6Q7TC00.ok11

def hc13 : HCert := HCert.base LibAOmega6Q7TC00.c13
theorem hok13 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc13 = true := base_okH LibAOmega6Q7TC00.ok13

def hc15 : HCert := HCert.base LibAOmega6Q7TC00.c15
theorem hok15 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨17, (some 17), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc15 = true := base_okH LibAOmega6Q7TC00.ok15

def hc17 : HCert := HCert.base LibAOmega6Q7TC00.c17
theorem hok17 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc17 = true := base_okH LibAOmega6Q7TC00.ok17

def hc19 : HCert := HCert.base LibAOmega6Q7TC00.c19
theorem hok19 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨19, (some 21), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc19 = true := base_okH LibAOmega6Q7TC00.ok19

def hc21 : HCert := HCert.base LibAOmega6Q7TC00.c21
theorem hok21 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc21 = true := base_okH LibAOmega6Q7TC00.ok21

def hc23 : HCert := HCert.base LibAOmega6Q7TC00.c23
theorem hok23 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨23, (some 27), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc23 = true := base_okH LibAOmega6Q7TC00.ok23

def hc28 : HCert := HCert.base LibAOmega6Q7TC00.c28
theorem hok28 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨29, (some 29), 1, none⟩, ⟨30, none, 1, none⟩] hc28 = true := base_okH LibAOmega6Q7TC00.ok28

def hc30 : HCert := HCert.base LibAOmega6Q7TC00.c30
theorem hok30 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨30, none, 1, none⟩] hc30 = true := base_okH LibAOmega6Q7TC00.ok30

def hc32 : HCert := HCert.base LibAOmega6Q7TC00.c32
theorem hok32 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨31, (some 35), 1, none⟩, ⟨30, none, 1, none⟩] hc32 = true := base_okH LibAOmega6Q7TC00.ok32

def hc34 : HCert := HCert.base LibAOmega6Q7TC00.c34
theorem hok34 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨30, none, 1, none⟩] hc34 = true := base_okH LibAOmega6Q7TC00.ok34

def hc36 : HCert := HCert.base LibAOmega6Q7TC00.c36
theorem hok36 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨37, (some 39), 1, none⟩, ⟨30, none, 1, none⟩] hc36 = true := base_okH LibAOmega6Q7TC00.ok36

def hc38 : HCert := HCert.base LibAOmega6Q7TC00.c38
theorem hok38 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨30, none, 1, none⟩] hc38 = true := base_okH LibAOmega6Q7TC00.ok38

def hc40 : HCert := HCert.base LibAOmega6Q7TC00.c40
theorem hok40 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨41, (some 41), 1, none⟩, ⟨30, none, 1, none⟩] hc40 = true := base_okH LibAOmega6Q7TC00.ok40

def hc42 : HCert := HCert.base LibAOmega6Q7TC00.c42
theorem hok42 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨30, none, 1, none⟩] hc42 = true := base_okH LibAOmega6Q7TC00.ok42

def hc44 : HCert := HCert.base LibAOmega6Q7TC00.c44
theorem hok44 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨43, (some 45), 1, none⟩, ⟨30, none, 1, none⟩] hc44 = true := base_okH LibAOmega6Q7TC00.ok44

def hc46 : HCert := HCert.base LibAOmega6Q7TC00.c46
theorem hok46 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨30, none, 1, none⟩] hc46 = true := base_okH LibAOmega6Q7TC00.ok46

def hc48 : HCert := HCert.base LibAOmega6Q7TC00.c48
theorem hok48 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨47, (some 51), 1, none⟩, ⟨30, none, 1, none⟩] hc48 = true := base_okH LibAOmega6Q7TC00.ok48

def hc50 : HCert := HCert.base LibAOmega6Q7TC00.c50
theorem hok50 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨30, none, 1, none⟩] hc50 = true := base_okH LibAOmega6Q7TC00.ok50

def hc52 : HCert := HCert.base LibAOmega6Q7TC00.c52
theorem hok52 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨53, (some 57), 1, none⟩, ⟨30, none, 1, none⟩] hc52 = true := base_okH LibAOmega6Q7TC00.ok52

def hc54 : HCert := HCert.base LibAOmega6Q7TC00.c54
theorem hok54 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨30, none, 1, none⟩] hc54 = true := base_okH LibAOmega6Q7TC00.ok54

def hc56 : HCert := HCert.base LibAOmega6Q7TC00.c56
theorem hok56 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨59, (some 59), 1, none⟩, ⟨30, none, 1, none⟩] hc56 = true := base_okH LibAOmega6Q7TC00.ok56

def hc58 : HCert := HCert.base LibAOmega6Q7TC00.c58
theorem hok58 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨30, none, 1, none⟩] hc58 = true := base_okH LibAOmega6Q7TC00.ok58

def hc60 : HCert := HCert.base LibAOmega6Q7TC00.c60
theorem hok60 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨61, (some 65), 1, none⟩, ⟨30, none, 1, none⟩] hc60 = true := base_okH LibAOmega6Q7TC00.ok60

def hc62 : HCert := HCert.base LibAOmega6Q7TC00.c62
theorem hok62 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨66, (some 66), 1, none⟩, ⟨30, none, 1, none⟩] hc62 = true := base_okH LibAOmega6Q7TC00.ok62

def hc64 : HCert := HCert.base LibAOmega6Q7TC00.c64
theorem hok64 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨67, (some 69), 1, none⟩, ⟨30, none, 1, none⟩] hc64 = true := base_okH LibAOmega6Q7TC00.ok64

def hc66 : HCert := HCert.base LibAOmega6Q7TC00.c66
theorem hok66 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨30, none, 1, none⟩] hc66 = true := base_okH LibAOmega6Q7TC00.ok66

def hc68 : HCert := HCert.base LibAOmega6Q7TC00.c68
theorem hok68 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨71, (some 71), 1, none⟩, ⟨30, none, 1, none⟩] hc68 = true := base_okH LibAOmega6Q7TC00.ok68

def hc70 : HCert := HCert.base LibAOmega6Q7TC00.c70
theorem hok70 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨30, none, 1, none⟩] hc70 = true := base_okH LibAOmega6Q7TC00.ok70

def hc72 : HCert := HCert.base LibAOmega6Q7TC00.c72
theorem hok72 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨73, (some 77), 1, none⟩, ⟨30, none, 1, none⟩] hc72 = true := base_okH LibAOmega6Q7TC00.ok72

def hc74 : HCert := HCert.base LibAOmega6Q7TC00.c74
theorem hok74 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨30, none, 1, none⟩] hc74 = true := base_okH LibAOmega6Q7TC00.ok74

def hc76 : HCert := HCert.base LibAOmega6Q7TC00.c76
theorem hok76 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨79, (some 81), 1, none⟩, ⟨30, none, 1, none⟩] hc76 = true := base_okH LibAOmega6Q7TC00.ok76

def hc78 : HCert := HCert.base LibAOmega6Q7TC00.c78
theorem hok78 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨30, none, 1, none⟩] hc78 = true := base_okH LibAOmega6Q7TC00.ok78

def hc80 : HCert := HCert.base LibAOmega6Q7TC00.c80
theorem hok80 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨83, (some 87), 1, none⟩, ⟨30, none, 1, none⟩] hc80 = true := base_okH LibAOmega6Q7TC00.ok80

def hc82 : HCert := HCert.base LibAOmega6Q7TC00.c82
theorem hok82 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨30, none, 1, none⟩] hc82 = true := base_okH LibAOmega6Q7TC00.ok82

def hc84 : HCert := HCert.base LibAOmega6Q7TC00.c84
theorem hok84 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨89, (some 95), 1, none⟩, ⟨30, none, 1, none⟩] hc84 = true := base_okH LibAOmega6Q7TC00.ok84

def hc86 : HCert := HCert.base LibAOmega6Q7TC00.c86
theorem hok86 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨30, none, 1, none⟩] hc86 = true := base_okH LibAOmega6Q7TC00.ok86

def hc88 : HCert := HCert.base LibAOmega6Q7TC00.c88
theorem hok88 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨97, (some 99), 1, none⟩, ⟨30, none, 1, none⟩] hc88 = true := base_okH LibAOmega6Q7TC00.ok88

def hc90 : HCert := HCert.base LibAOmega6Q7TC00.c90
theorem hok90 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨30, none, 1, none⟩] hc90 = true := base_okH LibAOmega6Q7TC00.ok90

def hc92 : HCert := HCert.base LibAOmega6Q7TC00.c92
theorem hok92 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨101, (some 101), 1, none⟩, ⟨30, none, 1, none⟩] hc92 = true := base_okH LibAOmega6Q7TC00.ok92

def hc94 : HCert := HCert.base LibAOmega6Q7TC00.c94
theorem hok94 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨30, none, 1, none⟩] hc94 = true := base_okH LibAOmega6Q7TC00.ok94

def hc96 : HCert := HCert.base LibAOmega6Q7TC00.c96
theorem hok96 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨103, (some 105), 1, none⟩, ⟨30, none, 1, none⟩] hc96 = true := base_okH LibAOmega6Q7TC00.ok96

def hc98 : HCert := HCert.base LibAOmega6Q7TC00.c98
theorem hok98 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨30, none, 1, none⟩] hc98 = true := base_okH LibAOmega6Q7TC00.ok98

def hc100 : HCert := HCert.base LibAOmega6Q7TC00.c100
theorem hok100 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨107, (some 107), 1, none⟩, ⟨30, none, 1, none⟩] hc100 = true := base_okH LibAOmega6Q7TC00.ok100

def hc102 : HCert := HCert.base LibAOmega6Q7TC00.c102
theorem hok102 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨30, none, 1, none⟩] hc102 = true := base_okH LibAOmega6Q7TC00.ok102

def hc104 : HCert := HCert.base LibAOmega6Q7TC00.c104
theorem hok104 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨109, (some 111), 1, none⟩, ⟨30, none, 1, none⟩] hc104 = true := base_okH LibAOmega6Q7TC00.ok104

def hc106 : HCert := HCert.base LibAOmega6Q7TC00.c106
theorem hok106 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨30, none, 1, none⟩] hc106 = true := base_okH LibAOmega6Q7TC00.ok106

def hc108 : HCert := HCert.base LibAOmega6Q7TC00.c108
theorem hok108 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨113, (some 125), 1, none⟩, ⟨30, none, 1, none⟩] hc108 = true := base_okH LibAOmega6Q7TC00.ok108

def hc110 : HCert := HCert.base LibAOmega6Q7TC00.c110
theorem hok110 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨30, none, 1, none⟩] hc110 = true := base_okH LibAOmega6Q7TC00.ok110

def hc112 : HCert := HCert.base LibAOmega6Q7TC00.c112
theorem hok112 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨127, (some 129), 1, none⟩, ⟨30, none, 1, none⟩] hc112 = true := base_okH LibAOmega6Q7TC00.ok112

def hc114 : HCert := HCert.base LibAOmega6Q7TC00.c114
theorem hok114 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨30, none, 1, none⟩] hc114 = true := base_okH LibAOmega6Q7TC00.ok114

def hc116 : HCert := HCert.base LibAOmega6Q7TC00.c116
theorem hok116 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨131, (some 135), 1, none⟩, ⟨30, none, 1, none⟩] hc116 = true := base_okH LibAOmega6Q7TC00.ok116

def hc118 : HCert := HCert.base LibAOmega6Q7TC00.c118
theorem hok118 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨30, none, 1, none⟩] hc118 = true := base_okH LibAOmega6Q7TC00.ok118

def hc120 : HCert := HCert.base LibAOmega6Q7TC00.c120
theorem hok120 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨137, (some 137), 1, none⟩, ⟨30, none, 1, none⟩] hc120 = true := base_okH LibAOmega6Q7TC00.ok120

def hc122 : HCert := HCert.base LibAOmega6Q7TC00.c122
theorem hok122 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨30, none, 1, none⟩] hc122 = true := base_okH LibAOmega6Q7TC00.ok122

def hc124 : HCert := HCert.base LibAOmega6Q7TC00.c124
theorem hok124 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨139, (some 147), 1, none⟩, ⟨30, none, 1, none⟩] hc124 = true := base_okH LibAOmega6Q7TC00.ok124

def hc126 : HCert := HCert.base LibAOmega6Q7TC00.c126
theorem hok126 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨30, none, 1, none⟩] hc126 = true := base_okH LibAOmega6Q7TC00.ok126

def hc128 : HCert := HCert.base LibAOmega6Q7TC00.c128
theorem hok128 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨149, (some 149), 1, none⟩, ⟨30, none, 1, none⟩] hc128 = true := base_okH LibAOmega6Q7TC00.ok128

def hc130 : HCert := HCert.base LibAOmega6Q7TC00.c130
theorem hok130 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨30, none, 1, none⟩] hc130 = true := base_okH LibAOmega6Q7TC00.ok130

def hc132 : HCert := HCert.base LibAOmega6Q7TC00.c132
theorem hok132 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨151, (some 155), 1, none⟩, ⟨30, none, 1, none⟩] hc132 = true := base_okH LibAOmega6Q7TC00.ok132

def hc134 : HCert := HCert.base LibAOmega6Q7TC00.c134
theorem hok134 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨30, none, 1, none⟩] hc134 = true := base_okH LibAOmega6Q7TC00.ok134

def hc136 : HCert := HCert.base LibAOmega6Q7TC00.c136
theorem hok136 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨157, (some 161), 1, none⟩, ⟨30, none, 1, none⟩] hc136 = true := base_okH LibAOmega6Q7TC00.ok136

def hc138 : HCert := HCert.base LibAOmega6Q7TC00.c138
theorem hok138 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨30, none, 1, none⟩] hc138 = true := base_okH LibAOmega6Q7TC00.ok138

def hc140 : HCert := HCert.base LibAOmega6Q7TC00.c140
theorem hok140 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨163, (some 165), 1, none⟩, ⟨30, none, 1, none⟩] hc140 = true := base_okH LibAOmega6Q7TC00.ok140

def hc142 : HCert := HCert.base LibAOmega6Q7TC00.c142
theorem hok142 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨30, none, 1, none⟩] hc142 = true := base_okH LibAOmega6Q7TC00.ok142

def hc144 : HCert := HCert.base LibAOmega6Q7TC00.c144
theorem hok144 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨167, (some 171), 1, none⟩, ⟨30, none, 1, none⟩] hc144 = true := base_okH LibAOmega6Q7TC00.ok144

def hc146 : HCert := HCert.base LibAOmega6Q7TC00.c146
theorem hok146 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨30, none, 1, none⟩] hc146 = true := base_okH LibAOmega6Q7TC00.ok146

def hc148 : HCert := HCert.base LibAOmega6Q7TC00.c148
theorem hok148 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨173, (some 177), 1, none⟩, ⟨30, none, 1, none⟩] hc148 = true := base_okH LibAOmega6Q7TC00.ok148

def hc150 : HCert := HCert.base LibAOmega6Q7TC00.c150
theorem hok150 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨30, none, 1, none⟩] hc150 = true := base_okH LibAOmega6Q7TC00.ok150

def hc152 : HCert := HCert.base LibAOmega6Q7TC00.c152
theorem hok152 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨179, (some 179), 1, none⟩, ⟨30, none, 1, none⟩] hc152 = true := base_okH LibAOmega6Q7TC00.ok152

def hc154 : HCert := HCert.base LibAOmega6Q7TC00.c154
theorem hok154 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨30, none, 1, none⟩] hc154 = true := base_okH LibAOmega6Q7TC00.ok154

def hc156 : HCert := HCert.base LibAOmega6Q7TC00.c156
theorem hok156 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨181, (some 189), 1, none⟩, ⟨30, none, 1, none⟩] hc156 = true := base_okH LibAOmega6Q7TC00.ok156

def hc158 : HCert := HCert.base LibAOmega6Q7TC00.c158
theorem hok158 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨30, none, 1, none⟩] hc158 = true := base_okH LibAOmega6Q7TC00.ok158

def hc160 : HCert := HCert.base LibAOmega6Q7TC00.c160
theorem hok160 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨30, none, 1, none⟩] hc160 = true := base_okH LibAOmega6Q7TC00.ok160

def hc162 : HCert := HCert.base LibAOmega6Q7TC00.c162
theorem hok162 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨30, none, 1, none⟩] hc162 = true := base_okH LibAOmega6Q7TC00.ok162

def hc164 : HCert := HCert.base LibAOmega6Q7TC00.c164
theorem hok164 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨30, none, 1, none⟩] hc164 = true := base_okH LibAOmega6Q7TC00.ok164

def hc166 : HCert := HCert.base LibAOmega6Q7TC00.c166
theorem hok166 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨30, none, 1, none⟩] hc166 = true := base_okH LibAOmega6Q7TC00.ok166

def hc168 : HCert := HCert.base LibAOmega6Q7TC00.c168
theorem hok168 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨197, (some 197), 1, none⟩, ⟨30, none, 1, none⟩] hc168 = true := base_okH LibAOmega6Q7TC00.ok168

def hc170 : HCert := HCert.base LibAOmega6Q7TC00.c170
theorem hok170 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨30, none, 1, none⟩] hc170 = true := base_okH LibAOmega6Q7TC00.ok170

def hc172 : HCert := HCert.base LibAOmega6Q7TC00.c172
theorem hok172 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨199, (some 209), 1, none⟩, ⟨30, none, 1, none⟩] hc172 = true := base_okH LibAOmega6Q7TC00.ok172

def hc174 : HCert := HCert.base LibAOmega6Q7TC00.c174
theorem hok174 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨210, (some 210), 1, none⟩, ⟨30, none, 1, none⟩] hc174 = true := base_okH LibAOmega6Q7TC00.ok174

def hc176 : HCert := HCert.base LibAOmega6Q7TC00.c176
theorem hok176 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨211, (some 221), 1, none⟩, ⟨30, none, 1, none⟩] hc176 = true := base_okH LibAOmega6Q7TC00.ok176

def hc178 : HCert := HCert.base LibAOmega6Q7TC00.c178
theorem hok178 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨222, (some 222), 1, none⟩, ⟨30, none, 1, none⟩] hc178 = true := base_okH LibAOmega6Q7TC00.ok178

def hc180 : HCert := HCert.base LibAOmega6Q7TC00.c180
theorem hok180 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨223, (some 225), 1, none⟩, ⟨30, none, 1, none⟩] hc180 = true := base_okH LibAOmega6Q7TC00.ok180

def hc182 : HCert := HCert.base LibAOmega6Q7TC00.c182
theorem hok182 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨30, none, 1, none⟩] hc182 = true := base_okH LibAOmega6Q7TC00.ok182

def hc184 : HCert := HCert.base LibAOmega6Q7TC00.c184
theorem hok184 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨227, (some 227), 1, none⟩, ⟨30, none, 1, none⟩] hc184 = true := base_okH LibAOmega6Q7TC00.ok184

def hc186 : HCert := HCert.base LibAOmega6Q7TC00.c186
theorem hok186 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨228, (some 228), 1, none⟩, ⟨30, none, 1, none⟩] hc186 = true := base_okH LibAOmega6Q7TC00.ok186

def hc188 : HCert := HCert.base LibAOmega6Q7TC00.c188
theorem hok188 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨229, (some 231), 1, none⟩, ⟨30, none, 1, none⟩] hc188 = true := base_okH LibAOmega6Q7TC00.ok188

def hc190 : HCert := HCert.base LibAOmega6Q7TC00.c190
theorem hok190 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨30, none, 1, none⟩] hc190 = true := base_okH LibAOmega6Q7TC00.ok190

def hc192 : HCert := HCert.base LibAOmega6Q7TC00.c192
theorem hok192 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨233, (some 237), 1, none⟩, ⟨30, none, 1, none⟩] hc192 = true := base_okH LibAOmega6Q7TC00.ok192

def hc194 : HCert := HCert.base LibAOmega6Q7TC00.c194
theorem hok194 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨30, none, 1, none⟩] hc194 = true := base_okH LibAOmega6Q7TC00.ok194

def hc196 : HCert := HCert.base LibAOmega6Q7TC00.c196
theorem hok196 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨239, (some 239), 1, none⟩, ⟨30, none, 1, none⟩] hc196 = true := base_okH LibAOmega6Q7TC00.ok196

def hc198 : HCert := HCert.base LibAOmega6Q7TC00.c198
theorem hok198 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨30, none, 1, none⟩] hc198 = true := base_okH LibAOmega6Q7TC00.ok198

def hc200 : HCert := HCert.base LibAOmega6Q7TC00.c200
theorem hok200 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨241, (some 249), 1, none⟩, ⟨30, none, 1, none⟩] hc200 = true := base_okH LibAOmega6Q7TC00.ok200

def hc202 : HCert := HCert.base LibAOmega6Q7TC00.c202
theorem hok202 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨30, none, 1, none⟩] hc202 = true := base_okH LibAOmega6Q7TC00.ok202

def hc204 : HCert := HCert.base LibAOmega6Q7TC00.c204
theorem hok204 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨251, (some 255), 1, none⟩, ⟨30, none, 1, none⟩] hc204 = true := base_okH LibAOmega6Q7TC00.ok204

def hc206 : HCert := HCert.base LibAOmega6Q7TC00.c206
theorem hok206 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨256, (some 256), 1, none⟩, ⟨30, none, 1, none⟩] hc206 = true := base_okH LibAOmega6Q7TC00.ok206

def hc208 : HCert := HCert.base LibAOmega6Q7TC00.c208
theorem hok208 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨257, (some 261), 1, none⟩, ⟨30, none, 1, none⟩] hc208 = true := base_okH LibAOmega6Q7TC00.ok208

def hc210 : HCert := HCert.base LibAOmega6Q7TC00.c210
theorem hok210 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨30, none, 1, none⟩] hc210 = true := base_okH LibAOmega6Q7TC00.ok210

def hc212 : HCert := HCert.base LibAOmega6Q7TC00.c212
theorem hok212 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨263, (some 267), 1, none⟩, ⟨30, none, 1, none⟩] hc212 = true := base_okH LibAOmega6Q7TC00.ok212

def hc214 : HCert := HCert.base LibAOmega6Q7TC00.c214
theorem hok214 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨30, none, 1, none⟩] hc214 = true := base_okH LibAOmega6Q7TC00.ok214

def hc216 : HCert := HCert.base LibAOmega6Q7TC00.c216
theorem hok216 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨269, (some 269), 1, none⟩, ⟨30, none, 1, none⟩] hc216 = true := base_okH LibAOmega6Q7TC00.ok216

def hc218 : HCert := HCert.base LibAOmega6Q7TC01.c218
theorem hok218 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨270, (some 270), 1, none⟩, ⟨30, none, 1, none⟩] hc218 = true := base_okH LibAOmega6Q7TC01.ok218

def hc220 : HCert := HCert.base LibAOmega6Q7TC01.c220
theorem hok220 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨271, (some 275), 1, none⟩, ⟨30, none, 1, none⟩] hc220 = true := base_okH LibAOmega6Q7TC01.ok220

def hc222 : HCert := HCert.base LibAOmega6Q7TC01.c222
theorem hok222 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨276, (some 276), 1, none⟩, ⟨30, none, 1, none⟩] hc222 = true := base_okH LibAOmega6Q7TC01.ok222

def hc224 : HCert := HCert.base LibAOmega6Q7TC01.c224
theorem hok224 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨277, (some 279), 1, none⟩, ⟨30, none, 1, none⟩] hc224 = true := base_okH LibAOmega6Q7TC01.ok224

def hc226 : HCert := HCert.base LibAOmega6Q7TC01.c226
theorem hok226 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨280, (some 280), 1, none⟩, ⟨30, none, 1, none⟩] hc226 = true := base_okH LibAOmega6Q7TC01.ok226

def hc228 : HCert := HCert.base LibAOmega6Q7TC01.c228
theorem hok228 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨281, (some 281), 1, none⟩, ⟨30, none, 1, none⟩] hc228 = true := base_okH LibAOmega6Q7TC01.ok228

def hc230 : HCert := HCert.base LibAOmega6Q7TC01.c230
theorem hok230 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨282, (some 282), 1, none⟩, ⟨30, none, 1, none⟩] hc230 = true := base_okH LibAOmega6Q7TC01.ok230

def hc232 : HCert := HCert.base LibAOmega6Q7TC01.c232
theorem hok232 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨283, (some 291), 1, none⟩, ⟨30, none, 1, none⟩] hc232 = true := base_okH LibAOmega6Q7TC01.ok232

def hc234 : HCert := HCert.base LibAOmega6Q7TC01.c234
theorem hok234 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨292, (some 292), 1, none⟩, ⟨30, none, 1, none⟩] hc234 = true := base_okH LibAOmega6Q7TC01.ok234

def hc236 : HCert := HCert.base LibAOmega6Q7TC01.c236
theorem hok236 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨293, (some 305), 1, none⟩, ⟨30, none, 1, none⟩] hc236 = true := base_okH LibAOmega6Q7TC01.ok236

def hc238 : HCert := HCert.base LibAOmega6Q7TC01.c238
theorem hok238 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨306, (some 306), 1, none⟩, ⟨30, none, 1, none⟩] hc238 = true := base_okH LibAOmega6Q7TC01.ok238

def hc240 : HCert := HCert.base LibAOmega6Q7TC01.c240
theorem hok240 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨307, (some 309), 1, none⟩, ⟨30, none, 1, none⟩] hc240 = true := base_okH LibAOmega6Q7TC01.ok240

def hc242 : HCert := HCert.base LibAOmega6Q7TC01.c242
theorem hok242 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨30, none, 1, none⟩] hc242 = true := base_okH LibAOmega6Q7TC01.ok242

def hc244 : HCert := HCert.base LibAOmega6Q7TC01.c244
theorem hok244 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨311, (some 311), 1, none⟩, ⟨30, none, 1, none⟩] hc244 = true := base_okH LibAOmega6Q7TC01.ok244

def hc246 : HCert := HCert.base LibAOmega6Q7TC01.c246
theorem hok246 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨30, none, 1, none⟩] hc246 = true := base_okH LibAOmega6Q7TC01.ok246

def hc248 : HCert := HCert.base LibAOmega6Q7TC01.c248
theorem hok248 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨313, (some 315), 1, none⟩, ⟨30, none, 1, none⟩] hc248 = true := base_okH LibAOmega6Q7TC01.ok248

def hc253 : HCert := HCert.base LibAOmega6Q7TC01.c253
theorem hok253 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨317, (some 329), 1, none⟩, ⟨30, none, 1, none⟩] hc253 = true := base_okH LibAOmega6Q7TC01.ok253

def hc257 : HCert := HCert.base LibAOmega6Q7TC01.c257
theorem hok257 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨331, (some 335), 1, none⟩] hc257 = true := base_okH LibAOmega6Q7TC01.ok257

def hc259 : HCert := HCert.base LibAOmega6Q7TC01.c259
theorem hok259 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨336, none, 1, none⟩] hc259 = true := base_okH LibAOmega6Q7TC01.ok259

def hc261 : HCert := HCert.base LibAOmega6Q7TC01.c261
theorem hok261 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, (some 1)⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨336, none, 1, none⟩] hc261 = true := base_okH LibAOmega6Q7TC01.ok261

def hc263 : HCert := HCert.base LibAOmega6Q7TC01.c263
theorem hok263 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 1, (some 1)⟩, ⟨28, (some 28), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨336, none, 1, none⟩] hc263 = true := base_okH LibAOmega6Q7TC01.ok263

def hc265 : HCert := HCert.base LibAOmega6Q7TC01.c265
theorem hok265 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨28, (some 28), 1, none⟩, ⟨330, (some 330), 1, (some 1)⟩, ⟨336, none, 1, none⟩] hc265 = true := base_okH LibAOmega6Q7TC01.ok265

def hc267 : HCert := HCert.base LibAOmega6Q7TC01.c267
theorem hok267 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨28, (some 28), 1, (some 1)⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] hc267 = true := base_okH LibAOmega6Q7TC01.ok267

def hc269 : HCert := HCert.base LibAOmega6Q7TC01.c269
theorem hok269 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] hc269 = true := base_okH LibAOmega6Q7TC01.ok269

def hc271 : HCert := HCert.base LibAOmega6Q7TC01.c271
theorem hok271 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] hc271 = true := base_okH LibAOmega6Q7TC01.ok271

def hc273 : HCert := HCert.base LibAOmega6Q7TC01.c273
theorem hok273 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨10, (some 10), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] hc273 = true := base_okH LibAOmega6Q7TC01.ok273

def hc275 : HCert := HCert.base LibAOmega6Q7TC01.c275
theorem hok275 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, (some 3)⟩, ⟨10, (some 10), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] hc275 = true := base_okH LibAOmega6Q7TC01.ok275

def hc277 : HCert := HCert.base LibAOmega6Q7TC01.c277
theorem hok277 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 2, (some 2)⟩, ⟨28, (some 28), 2, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] hc277 = true := base_okH LibAOmega6Q7TC01.ok277

def hc279 : HCert := HCert.base LibAOmega6Q7TC01.c279
theorem hok279 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 3, (some 3)⟩, ⟨28, (some 28), 2, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] hc279 = true := base_okH LibAOmega6Q7TC01.ok279

def hc281 : HCert := HCert.base LibAOmega6Q7TC01.c281
theorem hok281 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 2, (some 2)⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] hc281 = true := base_okH LibAOmega6Q7TC01.ok281

def hc283 : HCert := HCert.base LibAOmega6Q7TC01.c283
theorem hok283 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 3, (some 3)⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] hc283 = true := base_okH LibAOmega6Q7TC01.ok283

def hc285 : HCert := HCert.base LibAOmega6Q7TC01.c285
theorem hok285 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 2, (some 2)⟩, ⟨336, none, 1, none⟩] hc285 = true := base_okH LibAOmega6Q7TC01.ok285

def hc287 : HCert := HCert.base LibAOmega6Q7TC01.c287
theorem hok287 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 3, (some 3)⟩, ⟨336, none, 1, none⟩] hc287 = true := base_okH LibAOmega6Q7TC01.ok287

def hc289 : HCert := HCert.base LibAOmega6Q7TC01.c289
theorem hok289 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] hc289 = true := base_okH LibAOmega6Q7TC01.ok289

def hc291 : HCert := HCert.base LibAOmega6Q7TC01.c291
theorem hok291 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] hc291 = true := base_okH LibAOmega6Q7TC01.ok291

def hc293 : HCert := HCert.base LibAOmega6Q7TC01.c293
theorem hok293 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 4, (some 4)⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] hc293 = true := base_okH LibAOmega6Q7TC01.ok293

def hc295 : HCert := HCert.base LibAOmega6Q7TC01.c295
theorem hok295 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 5, (some 5)⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] hc295 = true := base_okH LibAOmega6Q7TC01.ok295

def hc297 : HCert := HCert.base LibAOmega6Q7TC01.c297
theorem hok297 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 4, (some 4)⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] hc297 = true := base_okH LibAOmega6Q7TC01.ok297

def hc299 : HCert := HCert.base LibAOmega6Q7TC01.c299
theorem hok299 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 5, (some 5)⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] hc299 = true := base_okH LibAOmega6Q7TC01.ok299

def hc301 : HCert := HCert.base LibAOmega6Q7TC01.c301
theorem hok301 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 4, (some 4)⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] hc301 = true := base_okH LibAOmega6Q7TC01.ok301

def hc303 : HCert := HCert.base LibAOmega6Q7TC01.c303
theorem hok303 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 5, none⟩, ⟨330, (some 330), 4, (some 4)⟩, ⟨336, none, 1, none⟩] hc303 = true := base_okH LibAOmega6Q7TC01.ok303

def hc305 : HCert := HCert.base LibAOmega6Q7TC01.c305
theorem hok305 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 5, none⟩, ⟨330, (some 330), 5, (some 5)⟩, ⟨336, none, 1, none⟩] hc305 = true := base_okH LibAOmega6Q7TC01.ok305

def hc307 : HCert := HCert.base LibAOmega6Q7TC01.c307
theorem hok307 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 5, (some 5)⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] hc307 = true := base_okH LibAOmega6Q7TC01.ok307

def hc309 : HCert := HCert.base LibAOmega6Q7TC01.c309
theorem hok309 : checkH holes [⟨2, (some 2), 6, (some 6)⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] hc309 = true := base_okH LibAOmega6Q7TC01.ok309

def hc311 : HCert := HCert.base LibAOmega6Q7TC01.c311
theorem hok311 : checkH holes [⟨2, (some 2), 7, (some 7)⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] hc311 = true := base_okH LibAOmega6Q7TC01.ok311

def hc313 : HCert := HCert.base LibAOmega6Q7TC01.c313
theorem hok313 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 6, (some 6)⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] hc313 = true := base_okH LibAOmega6Q7TC01.ok313

def hc315 : HCert := HCert.base LibAOmega6Q7TC01.c315
theorem hok315 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 7, (some 7)⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] hc315 = true := base_okH LibAOmega6Q7TC01.ok315

def hc317 : HCert := HCert.base LibAOmega6Q7TC01.c317
theorem hok317 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 6, (some 6)⟩, ⟨28, (some 28), 6, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] hc317 = true := base_okH LibAOmega6Q7TC01.ok317

def hc319 : HCert := HCert.base LibAOmega6Q7TC01.c319
theorem hok319 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 7, (some 7)⟩, ⟨28, (some 28), 6, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] hc319 = true := base_okH LibAOmega6Q7TC01.ok319

def hc321 : HCert := HCert.base LibAOmega6Q7TC01.c321
theorem hok321 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨28, (some 28), 6, (some 6)⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] hc321 = true := base_okH LibAOmega6Q7TC01.ok321

def hc322 : HCert := HCert.base LibAOmega6Q7TC02.c322
theorem hok322 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨28, (some 28), 7, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] hc322 = true := base_okH LibAOmega6Q7TC02.ok322

def hc324 : HCert := HCert.base LibAOmega6Q7TC02.c324
theorem hok324 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨331, (some 335), 1, none⟩, ⟨30, none, 1, none⟩] hc324 = true := base_okH LibAOmega6Q7TC02.ok324

def hc326 : HCert := HCert.base LibAOmega6Q7TC03.c326
theorem hok326 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨336, (some 336), 1, none⟩, ⟨30, none, 1, none⟩] hc326 = true := base_okH LibAOmega6Q7TC03.ok326

def hc328 : HCert := HCert.base LibAOmega6Q7TC03.c328
theorem hok328 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨337, (some 345), 1, none⟩, ⟨30, none, 1, none⟩] hc328 = true := base_okH LibAOmega6Q7TC03.ok328

def hc330 : HCert := HCert.base LibAOmega6Q7TC04.c330
theorem hok330 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨346, (some 346), 1, none⟩, ⟨30, none, 1, none⟩] hc330 = true := base_okH LibAOmega6Q7TC04.ok330

def hc332 : HCert := HCert.base LibAOmega6Q7TC04.c332
theorem hok332 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨347, (some 347), 1, none⟩, ⟨30, none, 1, none⟩] hc332 = true := base_okH LibAOmega6Q7TC04.ok332

def hc334 : HCert := HCert.base LibAOmega6Q7TC04.c334
theorem hok334 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨348, (some 348), 1, none⟩, ⟨30, none, 1, none⟩] hc334 = true := base_okH LibAOmega6Q7TC04.ok334

def hc336 : HCert := HCert.base LibAOmega6Q7TC04.c336
theorem hok336 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨349, (some 351), 1, none⟩, ⟨30, none, 1, none⟩] hc336 = true := base_okH LibAOmega6Q7TC04.ok336

def hc338 : HCert := HCert.base LibAOmega6Q7TC05.c338
theorem hok338 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨352, (some 352), 1, none⟩, ⟨30, none, 1, none⟩] hc338 = true := base_okH LibAOmega6Q7TC05.ok338

def hc340 : HCert := HCert.base LibAOmega6Q7TC05.c340
theorem hok340 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨353, (some 357), 1, none⟩, ⟨30, none, 1, none⟩] hc340 = true := base_okH LibAOmega6Q7TC05.ok340

def hc342 : HCert := HCert.base LibAOmega6Q7TC05.c342
theorem hok342 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨358, (some 358), 1, none⟩, ⟨30, none, 1, none⟩] hc342 = true := base_okH LibAOmega6Q7TC05.ok342

def hc344 : HCert := HCert.base LibAOmega6Q7TC05.c344
theorem hok344 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨359, (some 365), 1, none⟩, ⟨30, none, 1, none⟩] hc344 = true := base_okH LibAOmega6Q7TC05.ok344

def hc346 : HCert := HCert.base LibAOmega6Q7TC05.c346
theorem hok346 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨366, (some 366), 1, none⟩, ⟨30, none, 1, none⟩] hc346 = true := base_okH LibAOmega6Q7TC05.ok346

def hc348 : HCert := HCert.base LibAOmega6Q7TC05.c348
theorem hok348 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨367, (some 371), 1, none⟩, ⟨30, none, 1, none⟩] hc348 = true := base_okH LibAOmega6Q7TC05.ok348

def hc350 : HCert := HCert.base LibAOmega6Q7TC05.c350
theorem hok350 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨30, none, 1, none⟩] hc350 = true := base_okH LibAOmega6Q7TC05.ok350

def hc352 : HCert := HCert.base LibAOmega6Q7TC05.c352
theorem hok352 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨373, (some 377), 1, none⟩, ⟨30, none, 1, none⟩] hc352 = true := base_okH LibAOmega6Q7TC05.ok352

def hc354 : HCert := HCert.base LibAOmega6Q7TC05.c354
theorem hok354 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨378, (some 378), 1, none⟩, ⟨30, none, 1, none⟩] hc354 = true := base_okH LibAOmega6Q7TC05.ok354

def hc356 : HCert := HCert.base LibAOmega6Q7TC05.c356
theorem hok356 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨379, (some 381), 1, none⟩, ⟨30, none, 1, none⟩] hc356 = true := base_okH LibAOmega6Q7TC05.ok356

def hc358 : HCert := HCert.base LibAOmega6Q7TC06.c358
theorem hok358 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨382, (some 382), 1, none⟩, ⟨30, none, 1, none⟩] hc358 = true := base_okH LibAOmega6Q7TC06.ok358

def hc360 : HCert := HCert.base LibAOmega6Q7TC06.c360
theorem hok360 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨383, (some 387), 1, none⟩, ⟨30, none, 1, none⟩] hc360 = true := base_okH LibAOmega6Q7TC06.ok360

def hc362 : HCert := HCert.base LibAOmega6Q7TC06.c362
theorem hok362 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨388, (some 388), 1, none⟩, ⟨30, none, 1, none⟩] hc362 = true := base_okH LibAOmega6Q7TC06.ok362

def hc364 : HCert := HCert.base LibAOmega6Q7TC06.c364
theorem hok364 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨389, (some 395), 1, none⟩, ⟨30, none, 1, none⟩] hc364 = true := base_okH LibAOmega6Q7TC06.ok364

def hc366 : HCert := HCert.base LibAOmega6Q7TC06.c366
theorem hok366 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨396, (some 396), 1, none⟩, ⟨30, none, 1, none⟩] hc366 = true := base_okH LibAOmega6Q7TC06.ok366

def hc368 : HCert := HCert.base LibAOmega6Q7TC06.c368
theorem hok368 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨397, (some 399), 1, none⟩, ⟨30, none, 1, none⟩] hc368 = true := base_okH LibAOmega6Q7TC06.ok368

def hc370 : HCert := HCert.base LibAOmega6Q7TC06.c370
theorem hok370 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨400, (some 400), 1, none⟩, ⟨30, none, 1, none⟩] hc370 = true := base_okH LibAOmega6Q7TC06.ok370

def hc372 : HCert := HCert.base LibAOmega6Q7TC06.c372
theorem hok372 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨401, (some 407), 1, none⟩, ⟨30, none, 1, none⟩] hc372 = true := base_okH LibAOmega6Q7TC06.ok372

def hc374 : HCert := HCert.base LibAOmega6Q7TC06.c374
theorem hok374 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨408, (some 408), 1, none⟩, ⟨30, none, 1, none⟩] hc374 = true := base_okH LibAOmega6Q7TC06.ok374

def hc376 : HCert := HCert.base LibAOmega6Q7TC06.c376
theorem hok376 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨409, (some 417), 1, none⟩, ⟨30, none, 1, none⟩] hc376 = true := base_okH LibAOmega6Q7TC06.ok376

def hc378 : HCert := HCert.base LibAOmega6Q7TC06.c378
theorem hok378 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨418, (some 418), 1, none⟩, ⟨30, none, 1, none⟩] hc378 = true := base_okH LibAOmega6Q7TC06.ok378

def hc380 : HCert := HCert.base LibAOmega6Q7TC06.c380
theorem hok380 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨419, (some 419), 1, none⟩, ⟨30, none, 1, none⟩] hc380 = true := base_okH LibAOmega6Q7TC06.ok380

def hc382 : HCert := HCert.base LibAOmega6Q7TC06.c382
theorem hok382 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨420, (some 420), 1, none⟩, ⟨30, none, 1, none⟩] hc382 = true := base_okH LibAOmega6Q7TC06.ok382

def hc384 : HCert := HCert.base LibAOmega6Q7TC06.c384
theorem hok384 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨421, (some 429), 1, none⟩, ⟨30, none, 1, none⟩] hc384 = true := base_okH LibAOmega6Q7TC06.ok384

def hc386 : HCert := HCert.base LibAOmega6Q7TC06.c386
theorem hok386 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨430, (some 430), 1, none⟩, ⟨30, none, 1, none⟩] hc386 = true := base_okH LibAOmega6Q7TC06.ok386

def hc388 : HCert := HCert.base LibAOmega6Q7TC06.c388
theorem hok388 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨431, (some 431), 1, none⟩, ⟨30, none, 1, none⟩] hc388 = true := base_okH LibAOmega6Q7TC06.ok388

def hc390 : HCert := HCert.base LibAOmega6Q7TC06.c390
theorem hok390 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨30, none, 1, none⟩] hc390 = true := base_okH LibAOmega6Q7TC06.ok390

def hc392 : HCert := HCert.base LibAOmega6Q7TC06.c392
theorem hok392 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨433, (some 437), 1, none⟩, ⟨30, none, 1, none⟩] hc392 = true := base_okH LibAOmega6Q7TC06.ok392

def hc394 : HCert := HCert.base LibAOmega6Q7TC06.c394
theorem hok394 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨30, none, 1, none⟩] hc394 = true := base_okH LibAOmega6Q7TC06.ok394

def hc395 : HCert := HCert.base LibAOmega6Q7TC07.c395
theorem hok395 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨439, none, 1, none⟩, ⟨30, none, 1, none⟩] hc395 = true := base_okH LibAOmega6Q7TC07.ok395

def hc397 : HCert := HCert.base LibAOmega6Q7TC07.c397
theorem hok397 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨29, (some 29), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc397 = true := base_okH LibAOmega6Q7TC07.ok397

def hc402 : HCert := HCert.base LibAOmega6Q7TC07.c402
theorem hok402 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, (some 35), 1, none⟩, ⟨32, none, 1, none⟩] hc402 = true := base_okH LibAOmega6Q7TC07.ok402

def hc405 : HCert := HCert.base LibAOmega6Q7TC07.c405
theorem hok405 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨37, (some 39), 1, none⟩] hc405 = true := base_okH LibAOmega6Q7TC07.ok405

def hc407 : HCert := HCert.base LibAOmega6Q7TC07.c407
theorem hok407 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc407 = true := base_okH LibAOmega6Q7TC07.ok407

def hc409 : HCert := HCert.base LibAOmega6Q7TC07.c409
theorem hok409 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, (some 1)⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc409 = true := base_okH LibAOmega6Q7TC07.ok409

def hc411 : HCert := HCert.base LibAOmega6Q7TC07.c411
theorem hok411 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 1, (some 1)⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc411 = true := base_okH LibAOmega6Q7TC07.ok411

def hc413 : HCert := HCert.base LibAOmega6Q7TC07.c413
theorem hok413 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 1, (some 1)⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc413 = true := base_okH LibAOmega6Q7TC07.ok413

def hc415 : HCert := HCert.base LibAOmega6Q7TC07.c415
theorem hok415 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc415 = true := base_okH LibAOmega6Q7TC07.ok415

def hc417 : HCert := HCert.base LibAOmega6Q7TC07.c417
theorem hok417 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc417 = true := base_okH LibAOmega6Q7TC07.ok417

def hc419 : HCert := HCert.base LibAOmega6Q7TC07.c419
theorem hok419 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc419 = true := base_okH LibAOmega6Q7TC07.ok419

def hc421 : HCert := HCert.base LibAOmega6Q7TC07.c421
theorem hok421 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, (some 3)⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc421 = true := base_okH LibAOmega6Q7TC07.ok421

def hc423 : HCert := HCert.base LibAOmega6Q7TC07.c423
theorem hok423 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 2, (some 2)⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc423 = true := base_okH LibAOmega6Q7TC07.ok423

def hc425 : HCert := HCert.base LibAOmega6Q7TC07.c425
theorem hok425 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 3, (some 3)⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc425 = true := base_okH LibAOmega6Q7TC07.ok425

def hc427 : HCert := HCert.base LibAOmega6Q7TC07.c427
theorem hok427 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 2, (some 2)⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc427 = true := base_okH LibAOmega6Q7TC07.ok427

def hc429 : HCert := HCert.base LibAOmega6Q7TC07.c429
theorem hok429 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 3, (some 3)⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc429 = true := base_okH LibAOmega6Q7TC07.ok429

def hc431 : HCert := HCert.base LibAOmega6Q7TC08.c431
theorem hok431 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc431 = true := base_okH LibAOmega6Q7TC08.ok431

def hc433 : HCert := HCert.base LibAOmega6Q7TC08.c433
theorem hok433 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc433 = true := base_okH LibAOmega6Q7TC08.ok433

def hc435 : HCert := HCert.base LibAOmega6Q7TC08.c435
theorem hok435 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 4, (some 4)⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc435 = true := base_okH LibAOmega6Q7TC08.ok435

def hc437 : HCert := HCert.base LibAOmega6Q7TC08.c437
theorem hok437 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 5, (some 5)⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc437 = true := base_okH LibAOmega6Q7TC08.ok437

def hc439 : HCert := HCert.base LibAOmega6Q7TC08.c439
theorem hok439 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 4, (some 4)⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc439 = true := base_okH LibAOmega6Q7TC08.ok439

def hc441 : HCert := HCert.base LibAOmega6Q7TC08.c441
theorem hok441 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 5, (some 5)⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc441 = true := base_okH LibAOmega6Q7TC08.ok441

def hc443 : HCert := HCert.base LibAOmega6Q7TC08.c443
theorem hok443 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 4, (some 4)⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc443 = true := base_okH LibAOmega6Q7TC08.ok443

def hc445 : HCert := HCert.base LibAOmega6Q7TC08.c445
theorem hok445 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 5, (some 5)⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc445 = true := base_okH LibAOmega6Q7TC08.ok445

def hc447 : HCert := HCert.base LibAOmega6Q7TC08.c447
theorem hok447 : checkH holes [⟨2, (some 2), 6, (some 6)⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc447 = true := base_okH LibAOmega6Q7TC08.ok447

def hc449 : HCert := HCert.base LibAOmega6Q7TC08.c449
theorem hok449 : checkH holes [⟨2, (some 2), 7, (some 7)⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc449 = true := base_okH LibAOmega6Q7TC08.ok449

def hc451 : HCert := HCert.base LibAOmega6Q7TC08.c451
theorem hok451 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 6, (some 6)⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc451 = true := base_okH LibAOmega6Q7TC08.ok451

def hc453 : HCert := HCert.base LibAOmega6Q7TC08.c453
theorem hok453 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 7, (some 7)⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc453 = true := base_okH LibAOmega6Q7TC08.ok453

def hc455 : HCert := HCert.base LibAOmega6Q7TC08.c455
theorem hok455 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 6, (some 6)⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc455 = true := base_okH LibAOmega6Q7TC08.ok455

def hc457 : HCert := HCert.base LibAOmega6Q7TC08.c457
theorem hok457 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 7, (some 7)⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc457 = true := base_okH LibAOmega6Q7TC08.ok457

def hc459 : HCert := HCert.base LibAOmega6Q7TC09.c459
theorem hok459 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨30, (some 30), 6, (some 6)⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc459 = true := base_okH LibAOmega6Q7TC09.ok459

def hc460 : HCert := HCert.base LibAOmega6Q7TC10.c460
theorem hok460 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨30, (some 30), 7, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc460 = true := base_okH LibAOmega6Q7TC10.ok460

def hc462 : HCert := HCert.base LibAOmega6Q7TC10.c462
theorem hok462 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨31, (some 35), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc462 = true := base_okH LibAOmega6Q7TC10.ok462

def hc464 : HCert := HCert.base LibAOmega6Q7TC11.c464
theorem hok464 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc464 = true := base_okH LibAOmega6Q7TC11.ok464

def hc466 : HCert := HCert.base LibAOmega6Q7TC11.c466
theorem hok466 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨37, (some 39), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc466 = true := base_okH LibAOmega6Q7TC11.ok466

def hc468 : HCert := HCert.base LibAOmega6Q7TC11.c468
theorem hok468 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc468 = true := base_okH LibAOmega6Q7TC11.ok468

def hc469 : HCert := HCert.base LibAOmega6Q7TC12.c469
theorem hok469 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨41, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc469 = true := base_okH LibAOmega6Q7TC12.ok469

def hc471 : HCert := HCert.base LibAOmega6Q7TC12.c471
theorem hok471 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨11, (some 11), 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc471 = true := base_okH LibAOmega6Q7TC12.ok471

def hc477 : HCert := HCert.base LibAOmega6Q7TC12.c477
theorem hok477 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨13, (some 15), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc477 = true := base_okH LibAOmega6Q7TC12.ok477

def hc482 : HCert := HCert.base LibAOmega6Q7TC12.c482
theorem hok482 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, (some 17), 1, none⟩, ⟨18, none, 1, none⟩] hc482 = true := base_okH LibAOmega6Q7TC12.ok482

def hc484 : HCert := HCert.base LibAOmega6Q7TC12.c484
theorem hok484 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨18, none, 1, none⟩] hc484 = true := base_okH LibAOmega6Q7TC12.ok484

def hc486 : HCert := HCert.base LibAOmega6Q7TC12.c486
theorem hok486 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨19, (some 21), 1, none⟩, ⟨18, none, 1, none⟩] hc486 = true := base_okH LibAOmega6Q7TC12.ok486

def hc488 : HCert := HCert.base LibAOmega6Q7TC12.c488
theorem hok488 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨18, none, 1, none⟩] hc488 = true := base_okH LibAOmega6Q7TC12.ok488

def hc490 : HCert := HCert.base LibAOmega6Q7TC12.c490
theorem hok490 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨23, (some 27), 1, none⟩, ⟨18, none, 1, none⟩] hc490 = true := base_okH LibAOmega6Q7TC12.ok490

def hc492 : HCert := HCert.base LibAOmega6Q7TC13.c492
theorem hok492 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨18, none, 1, none⟩] hc492 = true := base_okH LibAOmega6Q7TC13.ok492

def hc494 : HCert := HCert.base LibAOmega6Q7TC13.c494
theorem hok494 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨29, (some 29), 1, none⟩, ⟨18, none, 1, none⟩] hc494 = true := base_okH LibAOmega6Q7TC13.ok494

def hc496 : HCert := HCert.base LibAOmega6Q7TC13.c496
theorem hok496 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨18, none, 1, none⟩] hc496 = true := base_okH LibAOmega6Q7TC13.ok496

def hc498 : HCert := HCert.base LibAOmega6Q7TC13.c498
theorem hok498 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨31, (some 35), 1, none⟩, ⟨18, none, 1, none⟩] hc498 = true := base_okH LibAOmega6Q7TC13.ok498

def hc500 : HCert := HCert.base LibAOmega6Q7TC13.c500
theorem hok500 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨18, none, 1, none⟩] hc500 = true := base_okH LibAOmega6Q7TC13.ok500

def hc502 : HCert := HCert.base LibAOmega6Q7TC13.c502
theorem hok502 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨37, (some 39), 1, none⟩, ⟨18, none, 1, none⟩] hc502 = true := base_okH LibAOmega6Q7TC13.ok502

def hc504 : HCert := HCert.base LibAOmega6Q7TC13.c504
theorem hok504 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨18, none, 1, none⟩] hc504 = true := base_okH LibAOmega6Q7TC13.ok504

def hc506 : HCert := HCert.base LibAOmega6Q7TC13.c506
theorem hok506 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨41, (some 41), 1, none⟩, ⟨18, none, 1, none⟩] hc506 = true := base_okH LibAOmega6Q7TC13.ok506

def hc508 : HCert := HCert.base LibAOmega6Q7TC13.c508
theorem hok508 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨18, none, 1, none⟩] hc508 = true := base_okH LibAOmega6Q7TC13.ok508

def hc510 : HCert := HCert.base LibAOmega6Q7TC13.c510
theorem hok510 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨43, (some 45), 1, none⟩, ⟨18, none, 1, none⟩] hc510 = true := base_okH LibAOmega6Q7TC13.ok510

def hc512 : HCert := HCert.base LibAOmega6Q7TC13.c512
theorem hok512 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨18, none, 1, none⟩] hc512 = true := base_okH LibAOmega6Q7TC13.ok512

def hc514 : HCert := HCert.base LibAOmega6Q7TC13.c514
theorem hok514 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨47, (some 51), 1, none⟩, ⟨18, none, 1, none⟩] hc514 = true := base_okH LibAOmega6Q7TC13.ok514

def hc516 : HCert := HCert.base LibAOmega6Q7TC13.c516
theorem hok516 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨18, none, 1, none⟩] hc516 = true := base_okH LibAOmega6Q7TC13.ok516

def hc518 : HCert := HCert.base LibAOmega6Q7TC13.c518
theorem hok518 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨53, (some 57), 1, none⟩, ⟨18, none, 1, none⟩] hc518 = true := base_okH LibAOmega6Q7TC13.ok518

def hc520 : HCert := HCert.base LibAOmega6Q7TC13.c520
theorem hok520 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨18, none, 1, none⟩] hc520 = true := base_okH LibAOmega6Q7TC13.ok520

def hc522 : HCert := HCert.base LibAOmega6Q7TC13.c522
theorem hok522 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨59, (some 59), 1, none⟩, ⟨18, none, 1, none⟩] hc522 = true := base_okH LibAOmega6Q7TC13.ok522

def hc524 : HCert := HCert.base LibAOmega6Q7TC13.c524
theorem hok524 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨18, none, 1, none⟩] hc524 = true := base_okH LibAOmega6Q7TC13.ok524

def hc526 : HCert := HCert.base LibAOmega6Q7TC13.c526
theorem hok526 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨61, (some 65), 1, none⟩, ⟨18, none, 1, none⟩] hc526 = true := base_okH LibAOmega6Q7TC13.ok526

def hc528 : HCert := HCert.base LibAOmega6Q7TC13.c528
theorem hok528 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨66, (some 66), 1, none⟩, ⟨18, none, 1, none⟩] hc528 = true := base_okH LibAOmega6Q7TC13.ok528

def hc530 : HCert := HCert.base LibAOmega6Q7TC13.c530
theorem hok530 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨67, (some 69), 1, none⟩, ⟨18, none, 1, none⟩] hc530 = true := base_okH LibAOmega6Q7TC13.ok530

def hc532 : HCert := HCert.base LibAOmega6Q7TC13.c532
theorem hok532 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨18, none, 1, none⟩] hc532 = true := base_okH LibAOmega6Q7TC13.ok532

def hc534 : HCert := HCert.base LibAOmega6Q7TC13.c534
theorem hok534 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨71, (some 71), 1, none⟩, ⟨18, none, 1, none⟩] hc534 = true := base_okH LibAOmega6Q7TC13.ok534

def hc536 : HCert := HCert.base LibAOmega6Q7TC13.c536
theorem hok536 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨18, none, 1, none⟩] hc536 = true := base_okH LibAOmega6Q7TC13.ok536

def hc538 : HCert := HCert.base LibAOmega6Q7TC13.c538
theorem hok538 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨73, (some 77), 1, none⟩, ⟨18, none, 1, none⟩] hc538 = true := base_okH LibAOmega6Q7TC13.ok538

def hc540 : HCert := HCert.base LibAOmega6Q7TC13.c540
theorem hok540 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨18, none, 1, none⟩] hc540 = true := base_okH LibAOmega6Q7TC13.ok540

def hc542 : HCert := HCert.base LibAOmega6Q7TC13.c542
theorem hok542 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨79, (some 81), 1, none⟩, ⟨18, none, 1, none⟩] hc542 = true := base_okH LibAOmega6Q7TC13.ok542

def hc544 : HCert := HCert.base LibAOmega6Q7TC13.c544
theorem hok544 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨18, none, 1, none⟩] hc544 = true := base_okH LibAOmega6Q7TC13.ok544

def hc546 : HCert := HCert.base LibAOmega6Q7TC13.c546
theorem hok546 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨83, (some 87), 1, none⟩, ⟨18, none, 1, none⟩] hc546 = true := base_okH LibAOmega6Q7TC13.ok546

def hc548 : HCert := HCert.base LibAOmega6Q7TC13.c548
theorem hok548 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨18, none, 1, none⟩] hc548 = true := base_okH LibAOmega6Q7TC13.ok548

def hc550 : HCert := HCert.base LibAOmega6Q7TC13.c550
theorem hok550 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨89, (some 95), 1, none⟩, ⟨18, none, 1, none⟩] hc550 = true := base_okH LibAOmega6Q7TC13.ok550

def hc552 : HCert := HCert.base LibAOmega6Q7TC13.c552
theorem hok552 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨18, none, 1, none⟩] hc552 = true := base_okH LibAOmega6Q7TC13.ok552

def hc554 : HCert := HCert.base LibAOmega6Q7TC13.c554
theorem hok554 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨97, (some 99), 1, none⟩, ⟨18, none, 1, none⟩] hc554 = true := base_okH LibAOmega6Q7TC13.ok554

def hc556 : HCert := HCert.base LibAOmega6Q7TC13.c556
theorem hok556 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨18, none, 1, none⟩] hc556 = true := base_okH LibAOmega6Q7TC13.ok556

def hc558 : HCert := HCert.base LibAOmega6Q7TC13.c558
theorem hok558 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨101, (some 101), 1, none⟩, ⟨18, none, 1, none⟩] hc558 = true := base_okH LibAOmega6Q7TC13.ok558

def hc560 : HCert := HCert.base LibAOmega6Q7TC13.c560
theorem hok560 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨18, none, 1, none⟩] hc560 = true := base_okH LibAOmega6Q7TC13.ok560

def hc562 : HCert := HCert.base LibAOmega6Q7TC13.c562
theorem hok562 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨103, (some 105), 1, none⟩, ⟨18, none, 1, none⟩] hc562 = true := base_okH LibAOmega6Q7TC13.ok562

def hc564 : HCert := HCert.base LibAOmega6Q7TC13.c564
theorem hok564 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨18, none, 1, none⟩] hc564 = true := base_okH LibAOmega6Q7TC13.ok564

def hc566 : HCert := HCert.base LibAOmega6Q7TC13.c566
theorem hok566 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨107, (some 107), 1, none⟩, ⟨18, none, 1, none⟩] hc566 = true := base_okH LibAOmega6Q7TC13.ok566

def hc568 : HCert := HCert.base LibAOmega6Q7TC13.c568
theorem hok568 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨18, none, 1, none⟩] hc568 = true := base_okH LibAOmega6Q7TC13.ok568

def hc570 : HCert := HCert.base LibAOmega6Q7TC13.c570
theorem hok570 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨109, (some 111), 1, none⟩, ⟨18, none, 1, none⟩] hc570 = true := base_okH LibAOmega6Q7TC13.ok570

def hc572 : HCert := HCert.base LibAOmega6Q7TC13.c572
theorem hok572 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨18, none, 1, none⟩] hc572 = true := base_okH LibAOmega6Q7TC13.ok572

def hc574 : HCert := HCert.base LibAOmega6Q7TC13.c574
theorem hok574 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨113, (some 125), 1, none⟩, ⟨18, none, 1, none⟩] hc574 = true := base_okH LibAOmega6Q7TC13.ok574

def hc576 : HCert := HCert.base LibAOmega6Q7TC13.c576
theorem hok576 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨18, none, 1, none⟩] hc576 = true := base_okH LibAOmega6Q7TC13.ok576

def hc578 : HCert := HCert.base LibAOmega6Q7TC13.c578
theorem hok578 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨127, (some 129), 1, none⟩, ⟨18, none, 1, none⟩] hc578 = true := base_okH LibAOmega6Q7TC13.ok578

def hc580 : HCert := HCert.base LibAOmega6Q7TC13.c580
theorem hok580 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨18, none, 1, none⟩] hc580 = true := base_okH LibAOmega6Q7TC13.ok580

def hc582 : HCert := HCert.base LibAOmega6Q7TC13.c582
theorem hok582 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨131, (some 135), 1, none⟩, ⟨18, none, 1, none⟩] hc582 = true := base_okH LibAOmega6Q7TC13.ok582

def hc584 : HCert := HCert.base LibAOmega6Q7TC13.c584
theorem hok584 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨18, none, 1, none⟩] hc584 = true := base_okH LibAOmega6Q7TC13.ok584

def hc586 : HCert := HCert.base LibAOmega6Q7TC13.c586
theorem hok586 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨137, (some 137), 1, none⟩, ⟨18, none, 1, none⟩] hc586 = true := base_okH LibAOmega6Q7TC13.ok586

def hc588 : HCert := HCert.base LibAOmega6Q7TC13.c588
theorem hok588 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨18, none, 1, none⟩] hc588 = true := base_okH LibAOmega6Q7TC13.ok588

def hc590 : HCert := HCert.base LibAOmega6Q7TC13.c590
theorem hok590 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨139, (some 147), 1, none⟩, ⟨18, none, 1, none⟩] hc590 = true := base_okH LibAOmega6Q7TC13.ok590

def hc592 : HCert := HCert.base LibAOmega6Q7TC13.c592
theorem hok592 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨18, none, 1, none⟩] hc592 = true := base_okH LibAOmega6Q7TC13.ok592

def hc594 : HCert := HCert.base LibAOmega6Q7TC13.c594
theorem hok594 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨149, (some 149), 1, none⟩, ⟨18, none, 1, none⟩] hc594 = true := base_okH LibAOmega6Q7TC13.ok594

def hc596 : HCert := HCert.base LibAOmega6Q7TC13.c596
theorem hok596 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨18, none, 1, none⟩] hc596 = true := base_okH LibAOmega6Q7TC13.ok596

def hc598 : HCert := HCert.base LibAOmega6Q7TC13.c598
theorem hok598 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨151, (some 155), 1, none⟩, ⟨18, none, 1, none⟩] hc598 = true := base_okH LibAOmega6Q7TC13.ok598

def hc600 : HCert := HCert.base LibAOmega6Q7TC13.c600
theorem hok600 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨18, none, 1, none⟩] hc600 = true := base_okH LibAOmega6Q7TC13.ok600

def hc602 : HCert := HCert.base LibAOmega6Q7TC13.c602
theorem hok602 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨157, (some 161), 1, none⟩, ⟨18, none, 1, none⟩] hc602 = true := base_okH LibAOmega6Q7TC13.ok602

def hc604 : HCert := HCert.base LibAOmega6Q7TC13.c604
theorem hok604 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨18, none, 1, none⟩] hc604 = true := base_okH LibAOmega6Q7TC13.ok604

def hc606 : HCert := HCert.base LibAOmega6Q7TC13.c606
theorem hok606 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨163, (some 165), 1, none⟩, ⟨18, none, 1, none⟩] hc606 = true := base_okH LibAOmega6Q7TC13.ok606

def hc608 : HCert := HCert.base LibAOmega6Q7TC13.c608
theorem hok608 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨18, none, 1, none⟩] hc608 = true := base_okH LibAOmega6Q7TC13.ok608

def hc610 : HCert := HCert.base LibAOmega6Q7TC13.c610
theorem hok610 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨167, (some 171), 1, none⟩, ⟨18, none, 1, none⟩] hc610 = true := base_okH LibAOmega6Q7TC13.ok610

def hc612 : HCert := HCert.base LibAOmega6Q7TC13.c612
theorem hok612 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨18, none, 1, none⟩] hc612 = true := base_okH LibAOmega6Q7TC13.ok612

def hc614 : HCert := HCert.base LibAOmega6Q7TC13.c614
theorem hok614 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨173, (some 177), 1, none⟩, ⟨18, none, 1, none⟩] hc614 = true := base_okH LibAOmega6Q7TC13.ok614

def hc616 : HCert := HCert.base LibAOmega6Q7TC13.c616
theorem hok616 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨18, none, 1, none⟩] hc616 = true := base_okH LibAOmega6Q7TC13.ok616

def hc618 : HCert := HCert.base LibAOmega6Q7TC13.c618
theorem hok618 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨179, (some 179), 1, none⟩, ⟨18, none, 1, none⟩] hc618 = true := base_okH LibAOmega6Q7TC13.ok618

def hc620 : HCert := HCert.base LibAOmega6Q7TC13.c620
theorem hok620 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨18, none, 1, none⟩] hc620 = true := base_okH LibAOmega6Q7TC13.ok620

def hc622 : HCert := HCert.base LibAOmega6Q7TC13.c622
theorem hok622 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨181, (some 189), 1, none⟩, ⟨18, none, 1, none⟩] hc622 = true := base_okH LibAOmega6Q7TC13.ok622

def hc624 : HCert := HCert.base LibAOmega6Q7TC13.c624
theorem hok624 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨18, none, 1, none⟩] hc624 = true := base_okH LibAOmega6Q7TC13.ok624

def hc626 : HCert := HCert.base LibAOmega6Q7TC13.c626
theorem hok626 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨18, none, 1, none⟩] hc626 = true := base_okH LibAOmega6Q7TC13.ok626

def hc628 : HCert := HCert.base LibAOmega6Q7TC13.c628
theorem hok628 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨18, none, 1, none⟩] hc628 = true := base_okH LibAOmega6Q7TC13.ok628

def hc630 : HCert := HCert.base LibAOmega6Q7TC13.c630
theorem hok630 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨18, none, 1, none⟩] hc630 = true := base_okH LibAOmega6Q7TC13.ok630

def hc632 : HCert := HCert.base LibAOmega6Q7TC13.c632
theorem hok632 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨18, none, 1, none⟩] hc632 = true := base_okH LibAOmega6Q7TC13.ok632

def hc634 : HCert := HCert.base LibAOmega6Q7TC13.c634
theorem hok634 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨197, (some 197), 1, none⟩, ⟨18, none, 1, none⟩] hc634 = true := base_okH LibAOmega6Q7TC13.ok634

def hc636 : HCert := HCert.base LibAOmega6Q7TC13.c636
theorem hok636 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨18, none, 1, none⟩] hc636 = true := base_okH LibAOmega6Q7TC13.ok636

def hc638 : HCert := HCert.base LibAOmega6Q7TC13.c638
theorem hok638 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨199, (some 209), 1, none⟩, ⟨18, none, 1, none⟩] hc638 = true := base_okH LibAOmega6Q7TC13.ok638

def hc640 : HCert := HCert.base LibAOmega6Q7TC13.c640
theorem hok640 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨210, (some 210), 1, none⟩, ⟨18, none, 1, none⟩] hc640 = true := base_okH LibAOmega6Q7TC13.ok640

def hc642 : HCert := HCert.base LibAOmega6Q7TC13.c642
theorem hok642 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨211, (some 221), 1, none⟩, ⟨18, none, 1, none⟩] hc642 = true := base_okH LibAOmega6Q7TC13.ok642

def hc644 : HCert := HCert.base LibAOmega6Q7TC13.c644
theorem hok644 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨222, (some 222), 1, none⟩, ⟨18, none, 1, none⟩] hc644 = true := base_okH LibAOmega6Q7TC13.ok644

def hc646 : HCert := HCert.base LibAOmega6Q7TC13.c646
theorem hok646 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨223, (some 225), 1, none⟩, ⟨18, none, 1, none⟩] hc646 = true := base_okH LibAOmega6Q7TC13.ok646

def hc648 : HCert := HCert.base LibAOmega6Q7TC13.c648
theorem hok648 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨18, none, 1, none⟩] hc648 = true := base_okH LibAOmega6Q7TC13.ok648

def hc650 : HCert := HCert.base LibAOmega6Q7TC13.c650
theorem hok650 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨227, (some 227), 1, none⟩, ⟨18, none, 1, none⟩] hc650 = true := base_okH LibAOmega6Q7TC13.ok650

def hc652 : HCert := HCert.base LibAOmega6Q7TC13.c652
theorem hok652 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨228, (some 228), 1, none⟩, ⟨18, none, 1, none⟩] hc652 = true := base_okH LibAOmega6Q7TC13.ok652

def hc654 : HCert := HCert.base LibAOmega6Q7TC13.c654
theorem hok654 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨229, (some 231), 1, none⟩, ⟨18, none, 1, none⟩] hc654 = true := base_okH LibAOmega6Q7TC13.ok654

def hc656 : HCert := HCert.base LibAOmega6Q7TC13.c656
theorem hok656 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨18, none, 1, none⟩] hc656 = true := base_okH LibAOmega6Q7TC13.ok656

def hc658 : HCert := HCert.base LibAOmega6Q7TC13.c658
theorem hok658 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨233, (some 237), 1, none⟩, ⟨18, none, 1, none⟩] hc658 = true := base_okH LibAOmega6Q7TC13.ok658

def hc660 : HCert := HCert.base LibAOmega6Q7TC13.c660
theorem hok660 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨18, none, 1, none⟩] hc660 = true := base_okH LibAOmega6Q7TC13.ok660

def hc662 : HCert := HCert.base LibAOmega6Q7TC13.c662
theorem hok662 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨239, (some 239), 1, none⟩, ⟨18, none, 1, none⟩] hc662 = true := base_okH LibAOmega6Q7TC13.ok662

def hc664 : HCert := HCert.base LibAOmega6Q7TC13.c664
theorem hok664 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨18, none, 1, none⟩] hc664 = true := base_okH LibAOmega6Q7TC13.ok664

def hc666 : HCert := HCert.base LibAOmega6Q7TC13.c666
theorem hok666 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨241, (some 249), 1, none⟩, ⟨18, none, 1, none⟩] hc666 = true := base_okH LibAOmega6Q7TC13.ok666

def hc668 : HCert := HCert.base LibAOmega6Q7TC13.c668
theorem hok668 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨18, none, 1, none⟩] hc668 = true := base_okH LibAOmega6Q7TC13.ok668

def hc670 : HCert := HCert.base LibAOmega6Q7TC13.c670
theorem hok670 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨251, (some 255), 1, none⟩, ⟨18, none, 1, none⟩] hc670 = true := base_okH LibAOmega6Q7TC13.ok670

def hc672 : HCert := HCert.base LibAOmega6Q7TC13.c672
theorem hok672 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨256, (some 256), 1, none⟩, ⟨18, none, 1, none⟩] hc672 = true := base_okH LibAOmega6Q7TC13.ok672

def hc674 : HCert := HCert.base LibAOmega6Q7TC13.c674
theorem hok674 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨257, (some 261), 1, none⟩, ⟨18, none, 1, none⟩] hc674 = true := base_okH LibAOmega6Q7TC13.ok674

def hc676 : HCert := HCert.base LibAOmega6Q7TC13.c676
theorem hok676 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨18, none, 1, none⟩] hc676 = true := base_okH LibAOmega6Q7TC13.ok676

def hc678 : HCert := HCert.base LibAOmega6Q7TC13.c678
theorem hok678 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨263, (some 267), 1, none⟩, ⟨18, none, 1, none⟩] hc678 = true := base_okH LibAOmega6Q7TC13.ok678

def hc680 : HCert := HCert.base LibAOmega6Q7TC13.c680
theorem hok680 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨18, none, 1, none⟩] hc680 = true := base_okH LibAOmega6Q7TC13.ok680

def hc682 : HCert := HCert.base LibAOmega6Q7TC13.c682
theorem hok682 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨269, (some 269), 1, none⟩, ⟨18, none, 1, none⟩] hc682 = true := base_okH LibAOmega6Q7TC13.ok682

def hc684 : HCert := HCert.base LibAOmega6Q7TC13.c684
theorem hok684 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨270, (some 270), 1, none⟩, ⟨18, none, 1, none⟩] hc684 = true := base_okH LibAOmega6Q7TC13.ok684

def hc686 : HCert := HCert.base LibAOmega6Q7TC13.c686
theorem hok686 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨271, (some 275), 1, none⟩, ⟨18, none, 1, none⟩] hc686 = true := base_okH LibAOmega6Q7TC13.ok686

def hc688 : HCert := HCert.base LibAOmega6Q7TC13.c688
theorem hok688 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨276, (some 276), 1, none⟩, ⟨18, none, 1, none⟩] hc688 = true := base_okH LibAOmega6Q7TC13.ok688

def hc690 : HCert := HCert.base LibAOmega6Q7TC13.c690
theorem hok690 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨277, (some 279), 1, none⟩, ⟨18, none, 1, none⟩] hc690 = true := base_okH LibAOmega6Q7TC13.ok690

def hc692 : HCert := HCert.base LibAOmega6Q7TC13.c692
theorem hok692 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨280, (some 280), 1, none⟩, ⟨18, none, 1, none⟩] hc692 = true := base_okH LibAOmega6Q7TC13.ok692

def hc694 : HCert := HCert.base LibAOmega6Q7TC13.c694
theorem hok694 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨281, (some 281), 1, none⟩, ⟨18, none, 1, none⟩] hc694 = true := base_okH LibAOmega6Q7TC13.ok694

def hc696 : HCert := HCert.base LibAOmega6Q7TC13.c696
theorem hok696 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨282, (some 282), 1, none⟩, ⟨18, none, 1, none⟩] hc696 = true := base_okH LibAOmega6Q7TC13.ok696

def hc698 : HCert := HCert.base LibAOmega6Q7TC13.c698
theorem hok698 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨283, (some 291), 1, none⟩, ⟨18, none, 1, none⟩] hc698 = true := base_okH LibAOmega6Q7TC13.ok698

def hc700 : HCert := HCert.base LibAOmega6Q7TC13.c700
theorem hok700 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨292, (some 292), 1, none⟩, ⟨18, none, 1, none⟩] hc700 = true := base_okH LibAOmega6Q7TC13.ok700

def hc702 : HCert := HCert.base LibAOmega6Q7TC13.c702
theorem hok702 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨293, (some 305), 1, none⟩, ⟨18, none, 1, none⟩] hc702 = true := base_okH LibAOmega6Q7TC13.ok702

def hc704 : HCert := HCert.base LibAOmega6Q7TC13.c704
theorem hok704 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨306, (some 306), 1, none⟩, ⟨18, none, 1, none⟩] hc704 = true := base_okH LibAOmega6Q7TC13.ok704

def hc706 : HCert := HCert.base LibAOmega6Q7TC13.c706
theorem hok706 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨307, (some 309), 1, none⟩, ⟨18, none, 1, none⟩] hc706 = true := base_okH LibAOmega6Q7TC13.ok706

def hc708 : HCert := HCert.base LibAOmega6Q7TC13.c708
theorem hok708 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨18, none, 1, none⟩] hc708 = true := base_okH LibAOmega6Q7TC13.ok708

def hc710 : HCert := HCert.base LibAOmega6Q7TC13.c710
theorem hok710 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨311, (some 311), 1, none⟩, ⟨18, none, 1, none⟩] hc710 = true := base_okH LibAOmega6Q7TC13.ok710

def hc712 : HCert := HCert.base LibAOmega6Q7TC13.c712
theorem hok712 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨18, none, 1, none⟩] hc712 = true := base_okH LibAOmega6Q7TC13.ok712

def hc714 : HCert := HCert.base LibAOmega6Q7TC13.c714
theorem hok714 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨313, (some 315), 1, none⟩, ⟨18, none, 1, none⟩] hc714 = true := base_okH LibAOmega6Q7TC13.ok714

def hc716 : HCert := HCert.base LibAOmega6Q7TC13.c716
theorem hok716 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨316, (some 316), 1, none⟩, ⟨18, none, 1, none⟩] hc716 = true := base_okH LibAOmega6Q7TC13.ok716

def hc718 : HCert := HCert.base LibAOmega6Q7TC13.c718
theorem hok718 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨317, (some 329), 1, none⟩, ⟨18, none, 1, none⟩] hc718 = true := base_okH LibAOmega6Q7TC13.ok718

def hc720 : HCert := HCert.base LibAOmega6Q7TC13.c720
theorem hok720 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨18, none, 1, none⟩] hc720 = true := base_okH LibAOmega6Q7TC13.ok720

def hc722 : HCert := HCert.base LibAOmega6Q7TC13.c722
theorem hok722 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨331, (some 335), 1, none⟩, ⟨18, none, 1, none⟩] hc722 = true := base_okH LibAOmega6Q7TC13.ok722

def hc724 : HCert := HCert.base LibAOmega6Q7TC13.c724
theorem hok724 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨336, (some 336), 1, none⟩, ⟨18, none, 1, none⟩] hc724 = true := base_okH LibAOmega6Q7TC13.ok724

def hc726 : HCert := HCert.base LibAOmega6Q7TC13.c726
theorem hok726 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨337, (some 345), 1, none⟩, ⟨18, none, 1, none⟩] hc726 = true := base_okH LibAOmega6Q7TC13.ok726

def hc728 : HCert := HCert.base LibAOmega6Q7TC13.c728
theorem hok728 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨346, (some 346), 1, none⟩, ⟨18, none, 1, none⟩] hc728 = true := base_okH LibAOmega6Q7TC13.ok728

def hc730 : HCert := HCert.base LibAOmega6Q7TC13.c730
theorem hok730 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨347, (some 347), 1, none⟩, ⟨18, none, 1, none⟩] hc730 = true := base_okH LibAOmega6Q7TC13.ok730

def hc732 : HCert := HCert.base LibAOmega6Q7TC13.c732
theorem hok732 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨348, (some 348), 1, none⟩, ⟨18, none, 1, none⟩] hc732 = true := base_okH LibAOmega6Q7TC13.ok732

def hc734 : HCert := HCert.base LibAOmega6Q7TC13.c734
theorem hok734 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨349, (some 351), 1, none⟩, ⟨18, none, 1, none⟩] hc734 = true := base_okH LibAOmega6Q7TC13.ok734

def hc736 : HCert := HCert.base LibAOmega6Q7TC13.c736
theorem hok736 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨352, (some 352), 1, none⟩, ⟨18, none, 1, none⟩] hc736 = true := base_okH LibAOmega6Q7TC13.ok736

def hc738 : HCert := HCert.base LibAOmega6Q7TC13.c738
theorem hok738 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨353, (some 357), 1, none⟩, ⟨18, none, 1, none⟩] hc738 = true := base_okH LibAOmega6Q7TC13.ok738

def hc740 : HCert := HCert.base LibAOmega6Q7TC13.c740
theorem hok740 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨358, (some 358), 1, none⟩, ⟨18, none, 1, none⟩] hc740 = true := base_okH LibAOmega6Q7TC13.ok740

def hc742 : HCert := HCert.base LibAOmega6Q7TC13.c742
theorem hok742 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨359, (some 365), 1, none⟩, ⟨18, none, 1, none⟩] hc742 = true := base_okH LibAOmega6Q7TC13.ok742

def hc744 : HCert := HCert.base LibAOmega6Q7TC13.c744
theorem hok744 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨366, (some 366), 1, none⟩, ⟨18, none, 1, none⟩] hc744 = true := base_okH LibAOmega6Q7TC13.ok744

def hc746 : HCert := HCert.base LibAOmega6Q7TC13.c746
theorem hok746 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨367, (some 371), 1, none⟩, ⟨18, none, 1, none⟩] hc746 = true := base_okH LibAOmega6Q7TC13.ok746

def hc748 : HCert := HCert.base LibAOmega6Q7TC13.c748
theorem hok748 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨18, none, 1, none⟩] hc748 = true := base_okH LibAOmega6Q7TC13.ok748

def hc750 : HCert := HCert.base LibAOmega6Q7TC13.c750
theorem hok750 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨373, (some 377), 1, none⟩, ⟨18, none, 1, none⟩] hc750 = true := base_okH LibAOmega6Q7TC13.ok750

def hc752 : HCert := HCert.base LibAOmega6Q7TC13.c752
theorem hok752 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨378, (some 378), 1, none⟩, ⟨18, none, 1, none⟩] hc752 = true := base_okH LibAOmega6Q7TC13.ok752

def hc754 : HCert := HCert.base LibAOmega6Q7TC13.c754
theorem hok754 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨379, (some 381), 1, none⟩, ⟨18, none, 1, none⟩] hc754 = true := base_okH LibAOmega6Q7TC13.ok754

def hc756 : HCert := HCert.base LibAOmega6Q7TC13.c756
theorem hok756 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨382, (some 382), 1, none⟩, ⟨18, none, 1, none⟩] hc756 = true := base_okH LibAOmega6Q7TC13.ok756

def hc758 : HCert := HCert.base LibAOmega6Q7TC13.c758
theorem hok758 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨383, (some 387), 1, none⟩, ⟨18, none, 1, none⟩] hc758 = true := base_okH LibAOmega6Q7TC13.ok758

def hc760 : HCert := HCert.base LibAOmega6Q7TC13.c760
theorem hok760 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨388, (some 388), 1, none⟩, ⟨18, none, 1, none⟩] hc760 = true := base_okH LibAOmega6Q7TC13.ok760

def hc762 : HCert := HCert.base LibAOmega6Q7TC13.c762
theorem hok762 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨389, (some 395), 1, none⟩, ⟨18, none, 1, none⟩] hc762 = true := base_okH LibAOmega6Q7TC13.ok762

def hc764 : HCert := HCert.base LibAOmega6Q7TC13.c764
theorem hok764 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨396, (some 396), 1, none⟩, ⟨18, none, 1, none⟩] hc764 = true := base_okH LibAOmega6Q7TC13.ok764

def hc766 : HCert := HCert.base LibAOmega6Q7TC13.c766
theorem hok766 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨397, (some 399), 1, none⟩, ⟨18, none, 1, none⟩] hc766 = true := base_okH LibAOmega6Q7TC13.ok766

def hc768 : HCert := HCert.base LibAOmega6Q7TC13.c768
theorem hok768 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨400, (some 400), 1, none⟩, ⟨18, none, 1, none⟩] hc768 = true := base_okH LibAOmega6Q7TC13.ok768

def hc770 : HCert := HCert.base LibAOmega6Q7TC13.c770
theorem hok770 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨401, (some 407), 1, none⟩, ⟨18, none, 1, none⟩] hc770 = true := base_okH LibAOmega6Q7TC13.ok770

def hc772 : HCert := HCert.base LibAOmega6Q7TC13.c772
theorem hok772 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨408, (some 408), 1, none⟩, ⟨18, none, 1, none⟩] hc772 = true := base_okH LibAOmega6Q7TC13.ok772

def hc774 : HCert := HCert.base LibAOmega6Q7TC13.c774
theorem hok774 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨409, (some 417), 1, none⟩, ⟨18, none, 1, none⟩] hc774 = true := base_okH LibAOmega6Q7TC13.ok774

def hc776 : HCert := HCert.base LibAOmega6Q7TC13.c776
theorem hok776 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨418, (some 418), 1, none⟩, ⟨18, none, 1, none⟩] hc776 = true := base_okH LibAOmega6Q7TC13.ok776

def hc778 : HCert := HCert.base LibAOmega6Q7TC13.c778
theorem hok778 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨419, (some 419), 1, none⟩, ⟨18, none, 1, none⟩] hc778 = true := base_okH LibAOmega6Q7TC13.ok778

def hc780 : HCert := HCert.base LibAOmega6Q7TC13.c780
theorem hok780 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨420, (some 420), 1, none⟩, ⟨18, none, 1, none⟩] hc780 = true := base_okH LibAOmega6Q7TC13.ok780

def hc782 : HCert := HCert.base LibAOmega6Q7TC13.c782
theorem hok782 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨421, (some 429), 1, none⟩, ⟨18, none, 1, none⟩] hc782 = true := base_okH LibAOmega6Q7TC13.ok782

def hc784 : HCert := HCert.base LibAOmega6Q7TC13.c784
theorem hok784 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨430, (some 430), 1, none⟩, ⟨18, none, 1, none⟩] hc784 = true := base_okH LibAOmega6Q7TC13.ok784

def hc786 : HCert := HCert.base LibAOmega6Q7TC13.c786
theorem hok786 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨431, (some 431), 1, none⟩, ⟨18, none, 1, none⟩] hc786 = true := base_okH LibAOmega6Q7TC13.ok786

def hc791 : HCert := HCert.base LibAOmega6Q7TC13.c791
theorem hok791 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨433, (some 437), 1, none⟩, ⟨18, none, 1, none⟩] hc791 = true := base_okH LibAOmega6Q7TC13.ok791

def hc796 : HCert := HCert.base LibAOmega6Q7TC13.c796
theorem hok796 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨439, (some 441), 1, none⟩, ⟨18, none, 1, none⟩] hc796 = true := base_okH LibAOmega6Q7TC13.ok796

def hc801 : HCert := HCert.base LibAOmega6Q7TC13.c801
theorem hok801 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨443, (some 447), 1, none⟩, ⟨18, none, 1, none⟩] hc801 = true := base_okH LibAOmega6Q7TC13.ok801

def hc805 : HCert := HCert.base LibAOmega6Q7TC13.c805
theorem hok805 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨448, (some 448), 1, none⟩, ⟨449, (some 455), 1, none⟩] hc805 = true := base_okH LibAOmega6Q7TC13.ok805

def hc807 : HCert := HCert.base LibAOmega6Q7TC13.c807
theorem hok807 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨448, (some 448), 1, none⟩, ⟨456, none, 1, none⟩] hc807 = true := base_okH LibAOmega6Q7TC13.ok807

def hc809 : HCert := HCert.base LibAOmega6Q7TC13.c809
theorem hok809 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, (some 1)⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨448, (some 448), 1, none⟩, ⟨456, none, 1, none⟩] hc809 = true := base_okH LibAOmega6Q7TC13.ok809

def hc813 : HCert := HCert.base LibAOmega6Q7TC13.c813
theorem hok813 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 1, (some 1)⟩, ⟨456, none, 1, none⟩] hc813 = true := base_okH LibAOmega6Q7TC13.ok813

def hc815 : HCert := HCert.base LibAOmega6Q7TC13.c815
theorem hok815 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 2, none⟩, ⟨456, none, 1, none⟩] hc815 = true := base_okH LibAOmega6Q7TC13.ok815

def hc817 : HCert := HCert.base LibAOmega6Q7TC13.c817
theorem hok817 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 2, none⟩, ⟨456, none, 1, none⟩] hc817 = true := base_okH LibAOmega6Q7TC13.ok817

def hc819 : HCert := HCert.base LibAOmega6Q7TC13.c819
theorem hok819 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 2, none⟩, ⟨456, none, 1, none⟩] hc819 = true := base_okH LibAOmega6Q7TC13.ok819

def hc821 : HCert := HCert.base LibAOmega6Q7TC13.c821
theorem hok821 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, (some 3)⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 2, none⟩, ⟨456, none, 1, none⟩] hc821 = true := base_okH LibAOmega6Q7TC13.ok821

def hc823 : HCert := HCert.base LibAOmega6Q7TC13.c823
theorem hok823 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 2, (some 2)⟩, ⟨456, none, 1, none⟩] hc823 = true := base_okH LibAOmega6Q7TC13.ok823

def hc825 : HCert := HCert.base LibAOmega6Q7TC13.c825
theorem hok825 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 3, (some 3)⟩, ⟨456, none, 1, none⟩] hc825 = true := base_okH LibAOmega6Q7TC13.ok825

def hc827 : HCert := HCert.base LibAOmega6Q7TC13.c827
theorem hok827 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 4, none⟩, ⟨456, none, 1, none⟩] hc827 = true := base_okH LibAOmega6Q7TC13.ok827

def hc829 : HCert := HCert.base LibAOmega6Q7TC13.c829
theorem hok829 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 4, none⟩, ⟨456, none, 1, none⟩] hc829 = true := base_okH LibAOmega6Q7TC13.ok829

def hc831 : HCert := HCert.base LibAOmega6Q7TC13.c831
theorem hok831 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 4, (some 4)⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 4, none⟩, ⟨456, none, 1, none⟩] hc831 = true := base_okH LibAOmega6Q7TC13.ok831

def hc833 : HCert := HCert.base LibAOmega6Q7TC13.c833
theorem hok833 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 5, (some 5)⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 4, none⟩, ⟨456, none, 1, none⟩] hc833 = true := base_okH LibAOmega6Q7TC13.ok833

def hc835 : HCert := HCert.base LibAOmega6Q7TC13.c835
theorem hok835 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 4, (some 4)⟩, ⟨456, none, 1, none⟩] hc835 = true := base_okH LibAOmega6Q7TC13.ok835

def hc837 : HCert := HCert.base LibAOmega6Q7TC13.c837
theorem hok837 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 5, (some 5)⟩, ⟨456, none, 1, none⟩] hc837 = true := base_okH LibAOmega6Q7TC13.ok837

def hc839 : HCert := HCert.base LibAOmega6Q7TC13.c839
theorem hok839 : checkH holes [⟨2, (some 2), 6, (some 6)⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 6, none⟩, ⟨456, none, 1, none⟩] hc839 = true := base_okH LibAOmega6Q7TC13.ok839

def hc841 : HCert := HCert.base LibAOmega6Q7TC13.c841
theorem hok841 : checkH holes [⟨2, (some 2), 7, (some 7)⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 6, none⟩, ⟨456, none, 1, none⟩] hc841 = true := base_okH LibAOmega6Q7TC13.ok841

def hc843 : HCert := HCert.base LibAOmega6Q7TC13.c843
theorem hok843 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 6, (some 6)⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 6, none⟩, ⟨456, none, 1, none⟩] hc843 = true := base_okH LibAOmega6Q7TC13.ok843

def hc845 : HCert := HCert.base LibAOmega6Q7TC13.c845
theorem hok845 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 7, (some 7)⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 6, none⟩, ⟨456, none, 1, none⟩] hc845 = true := base_okH LibAOmega6Q7TC13.ok845

def hc847 : HCert := HCert.base LibAOmega6Q7TC13.c847
theorem hok847 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 6, (some 6)⟩, ⟨456, none, 1, none⟩] hc847 = true := base_okH LibAOmega6Q7TC13.ok847

def hc849 : HCert := HCert.base LibAOmega6Q7TC13.c849
theorem hok849 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 7, (some 7)⟩, ⟨456, none, 1, none⟩] hc849 = true := base_okH LibAOmega6Q7TC13.ok849

def hc851 : HCert := HCert.base LibAOmega6Q7TC13.c851
theorem hok851 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨456, (some 913), 1, none⟩] hc851 = true := base_okH LibAOmega6Q7TC13.ok851

def hc853 : HCert := HCert.base LibAOmega6Q7TC13.c853
theorem hok853 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨914, (some 917), 1, none⟩] hc853 = true := base_okH LibAOmega6Q7TC13.ok853

def hc855 : HCert := HCert.base LibAOmega6Q7TC13.c855
theorem hok855 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨918, (some 1837), 1, none⟩] hc855 = true := base_okH LibAOmega6Q7TC13.ok855

def hc857 : HCert := HCert.base LibAOmega6Q7TC13.c857
theorem hok857 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨1838, (some 1845), 1, none⟩] hc857 = true := base_okH LibAOmega6Q7TC13.ok857

def hc859 : HCert := HCert.base LibAOmega6Q7TC13.c859
theorem hok859 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨1846, (some 3693), 1, none⟩] hc859 = true := base_okH LibAOmega6Q7TC13.ok859

def hc861 : HCert := HCert.base LibAOmega6Q7TC13.c861
theorem hok861 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨3694, (some 3695), 1, none⟩] hc861 = true := base_okH LibAOmega6Q7TC13.ok861

def hc863 : HCert := HCert.base LibAOmega6Q7TC13.c863
theorem hok863 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨3696, (some 7393), 1, none⟩] hc863 = true := base_okH LibAOmega6Q7TC13.ok863

def hc865 : HCert := HCert.base LibAOmega6Q7TC13.c865
theorem hok865 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨7394, (some 7409), 1, none⟩] hc865 = true := base_okH LibAOmega6Q7TC13.ok865

def hc867 : HCert := HCert.base LibAOmega6Q7TC13.c867
theorem hok867 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨7410, (some 14821), 1, none⟩] hc867 = true := base_okH LibAOmega6Q7TC13.ok867

def hc869 : HCert := HCert.base LibAOmega6Q7TC13.c869
theorem hok869 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨14822, (some 14825), 1, none⟩] hc869 = true := base_okH LibAOmega6Q7TC13.ok869

def hc873 : HCert := HCert.base LibAOmega6Q7TC14.c873
theorem hok873 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨14826, (some 22233), 1, none⟩] hc873 = true := base_okH LibAOmega6Q7TC14.ok873

def hc875 : HCert := HCert.base LibAOmega6Q7TC14.c875
theorem hok875 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨22234, (some 22245), 1, none⟩] hc875 = true := base_okH LibAOmega6Q7TC14.ok875

def hc877 : HCert := HCert.base LibAOmega6Q7TC15.c877
theorem hok877 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨22246, (some 25943), 1, none⟩] hc877 = true := base_okH LibAOmega6Q7TC15.ok877

def hc878 : HCert := HCert.base LibAOmega6Q7TC16.c878
theorem hok878 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨25944, (some 29640), 1, none⟩] hc878 = true := base_okH LibAOmega6Q7TC16.ok878

def hc879 : HCert := HCert.base LibAOmega6Q7TC16.c879
theorem hok879 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨29641, (some 29653), 1, none⟩] hc879 = true := base_okH LibAOmega6Q7TC16.ok879

def hc880 : HCert := HCert.base LibAOmega6Q7TC16.c880
theorem hok880 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨29654, none, 1, none⟩] hc880 = true := base_okH LibAOmega6Q7TC16.ok880

def hc881 : HCert := HCert.base LibAOmega6Q7TC16.c881
theorem hok881 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 2, none⟩, ⟨448, (some 448), 1, none⟩, ⟨456, none, 1, none⟩] hc881 = true := base_okH LibAOmega6Q7TC16.ok881

def hc882 : HCert := HCert.base LibAOmega6Q7TC16.c882
theorem hok882 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨16, (some 16), 1, none⟩, ⟨448, (some 448), 1, none⟩, ⟨456, none, 1, none⟩] hc882 = true := base_okH LibAOmega6Q7TC16.ok882

def hc884 : HCert := HCert.base LibAOmega6Q7TC16.c884
theorem hok884 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨449, (some 455), 1, none⟩, ⟨18, none, 1, none⟩] hc884 = true := base_okH LibAOmega6Q7TC16.ok884

def hc888 : HCert := HCert.base LibAOmega6Q7TC16.c888
theorem hok888 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨456, (some 456), 1, none⟩, ⟨457, (some 459), 1, none⟩] hc888 = true := base_okH LibAOmega6Q7TC16.ok888

def hc890 : HCert := HCert.base LibAOmega6Q7TC16.c890
theorem hok890 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨456, (some 456), 1, none⟩, ⟨460, none, 1, none⟩] hc890 = true := base_okH LibAOmega6Q7TC16.ok890

def hc892 : HCert := HCert.base LibAOmega6Q7TC16.c892
theorem hok892 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, (some 1)⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨456, (some 456), 1, none⟩, ⟨460, none, 1, none⟩] hc892 = true := base_okH LibAOmega6Q7TC16.ok892

def hc896 : HCert := HCert.base LibAOmega6Q7TC16.c896
theorem hok896 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 1, (some 1)⟩, ⟨460, none, 1, none⟩] hc896 = true := base_okH LibAOmega6Q7TC16.ok896

def hc898 : HCert := HCert.base LibAOmega6Q7TC16.c898
theorem hok898 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 2, none⟩, ⟨460, none, 1, none⟩] hc898 = true := base_okH LibAOmega6Q7TC16.ok898

def hc900 : HCert := HCert.base LibAOmega6Q7TC16.c900
theorem hok900 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 2, none⟩, ⟨460, none, 1, none⟩] hc900 = true := base_okH LibAOmega6Q7TC16.ok900

def hc902 : HCert := HCert.base LibAOmega6Q7TC16.c902
theorem hok902 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 2, none⟩, ⟨460, none, 1, none⟩] hc902 = true := base_okH LibAOmega6Q7TC16.ok902

def hc904 : HCert := HCert.base LibAOmega6Q7TC16.c904
theorem hok904 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, (some 3)⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 2, none⟩, ⟨460, none, 1, none⟩] hc904 = true := base_okH LibAOmega6Q7TC16.ok904

def hc906 : HCert := HCert.base LibAOmega6Q7TC16.c906
theorem hok906 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 2, (some 2)⟩, ⟨460, none, 1, none⟩] hc906 = true := base_okH LibAOmega6Q7TC16.ok906

def hc908 : HCert := HCert.base LibAOmega6Q7TC16.c908
theorem hok908 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 3, (some 3)⟩, ⟨460, none, 1, none⟩] hc908 = true := base_okH LibAOmega6Q7TC16.ok908

def hc910 : HCert := HCert.base LibAOmega6Q7TC16.c910
theorem hok910 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 4, none⟩, ⟨460, none, 1, none⟩] hc910 = true := base_okH LibAOmega6Q7TC16.ok910

def hc912 : HCert := HCert.base LibAOmega6Q7TC16.c912
theorem hok912 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 4, none⟩, ⟨460, none, 1, none⟩] hc912 = true := base_okH LibAOmega6Q7TC16.ok912

def hc914 : HCert := HCert.base LibAOmega6Q7TC16.c914
theorem hok914 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 4, (some 4)⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 4, none⟩, ⟨460, none, 1, none⟩] hc914 = true := base_okH LibAOmega6Q7TC16.ok914

def hc916 : HCert := HCert.base LibAOmega6Q7TC16.c916
theorem hok916 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 5, (some 5)⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 4, none⟩, ⟨460, none, 1, none⟩] hc916 = true := base_okH LibAOmega6Q7TC16.ok916

def hc918 : HCert := HCert.base LibAOmega6Q7TC17.c918
theorem hok918 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 4, (some 4)⟩, ⟨460, none, 1, none⟩] hc918 = true := base_okH LibAOmega6Q7TC17.ok918

def hc919 : HCert := HCert.base LibAOmega6Q7TC18.c919
theorem hok919 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 5, none⟩, ⟨460, none, 1, none⟩] hc919 = true := base_okH LibAOmega6Q7TC18.ok919

def hc920 : HCert := HCert.base LibAOmega6Q7TC18.c920
theorem hok920 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 2, none⟩, ⟨456, (some 456), 1, none⟩, ⟨460, none, 1, none⟩] hc920 = true := base_okH LibAOmega6Q7TC18.ok920

def hc921 : HCert := HCert.base LibAOmega6Q7TC18.c921
theorem hok921 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨16, (some 16), 1, none⟩, ⟨456, (some 456), 1, none⟩, ⟨460, none, 1, none⟩] hc921 = true := base_okH LibAOmega6Q7TC18.ok921

def hc923 : HCert := HCert.base LibAOmega6Q7TC18.c923
theorem hok923 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨457, (some 459), 1, none⟩, ⟨18, none, 1, none⟩] hc923 = true := base_okH LibAOmega6Q7TC18.ok923

def hc925 : HCert := HCert.base LibAOmega6Q7TC19.c925
theorem hok925 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨460, (some 460), 1, none⟩, ⟨18, none, 1, none⟩] hc925 = true := base_okH LibAOmega6Q7TC19.ok925

def hc927 : HCert := HCert.base LibAOmega6Q7TC19.c927
theorem hok927 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨461, (some 461), 1, none⟩, ⟨18, none, 1, none⟩] hc927 = true := base_okH LibAOmega6Q7TC19.ok927

def hc929 : HCert := HCert.base LibAOmega6Q7TC20.c929
theorem hok929 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨462, (some 462), 1, none⟩, ⟨18, none, 1, none⟩] hc929 = true := base_okH LibAOmega6Q7TC20.ok929

def hc931 : HCert := HCert.base LibAOmega6Q7TC20.c931
theorem hok931 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨463, (some 465), 1, none⟩, ⟨18, none, 1, none⟩] hc931 = true := base_okH LibAOmega6Q7TC20.ok931

def hc933 : HCert := HCert.base LibAOmega6Q7TC20.c933
theorem hok933 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨466, (some 466), 1, none⟩, ⟨18, none, 1, none⟩] hc933 = true := base_okH LibAOmega6Q7TC20.ok933

def hc935 : HCert := HCert.base LibAOmega6Q7TC20.c935
theorem hok935 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨467, (some 477), 1, none⟩, ⟨18, none, 1, none⟩] hc935 = true := base_okH LibAOmega6Q7TC20.ok935

def hc937 : HCert := HCert.base LibAOmega6Q7TC21.c937
theorem hok937 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨478, (some 478), 1, none⟩, ⟨18, none, 1, none⟩] hc937 = true := base_okH LibAOmega6Q7TC21.ok937

def hc939 : HCert := HCert.base LibAOmega6Q7TC21.c939
theorem hok939 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨479, (some 485), 1, none⟩, ⟨18, none, 1, none⟩] hc939 = true := base_okH LibAOmega6Q7TC21.ok939

def hc941 : HCert := HCert.base LibAOmega6Q7TC21.c941
theorem hok941 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨486, (some 486), 1, none⟩, ⟨18, none, 1, none⟩] hc941 = true := base_okH LibAOmega6Q7TC21.ok941

def hc943 : HCert := HCert.base LibAOmega6Q7TC21.c943
theorem hok943 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨487, (some 489), 1, none⟩, ⟨18, none, 1, none⟩] hc943 = true := base_okH LibAOmega6Q7TC21.ok943

def hc945 : HCert := HCert.base LibAOmega6Q7TC21.c945
theorem hok945 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨490, (some 490), 1, none⟩, ⟨18, none, 1, none⟩] hc945 = true := base_okH LibAOmega6Q7TC21.ok945

def hc947 : HCert := HCert.base LibAOmega6Q7TC21.c947
theorem hok947 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨491, (some 497), 1, none⟩, ⟨18, none, 1, none⟩] hc947 = true := base_okH LibAOmega6Q7TC21.ok947

def hc949 : HCert := HCert.base LibAOmega6Q7TC21.c949
theorem hok949 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨498, (some 498), 1, none⟩, ⟨18, none, 1, none⟩] hc949 = true := base_okH LibAOmega6Q7TC21.ok949

def hc951 : HCert := HCert.base LibAOmega6Q7TC21.c951
theorem hok951 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨499, (some 501), 1, none⟩, ⟨18, none, 1, none⟩] hc951 = true := base_okH LibAOmega6Q7TC21.ok951

def hc953 : HCert := HCert.base LibAOmega6Q7TC21.c953
theorem hok953 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨502, (some 502), 1, none⟩, ⟨18, none, 1, none⟩] hc953 = true := base_okH LibAOmega6Q7TC21.ok953

def hc955 : HCert := HCert.base LibAOmega6Q7TC21.c955
theorem hok955 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨503, (some 507), 1, none⟩, ⟨18, none, 1, none⟩] hc955 = true := base_okH LibAOmega6Q7TC21.ok955

def hc957 : HCert := HCert.base LibAOmega6Q7TC21.c957
theorem hok957 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨508, (some 508), 1, none⟩, ⟨18, none, 1, none⟩] hc957 = true := base_okH LibAOmega6Q7TC21.ok957

def hc959 : HCert := HCert.base LibAOmega6Q7TC21.c959
theorem hok959 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨509, (some 519), 1, none⟩, ⟨18, none, 1, none⟩] hc959 = true := base_okH LibAOmega6Q7TC21.ok959

def hc961 : HCert := HCert.base LibAOmega6Q7TC21.c961
theorem hok961 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨520, (some 520), 1, none⟩, ⟨18, none, 1, none⟩] hc961 = true := base_okH LibAOmega6Q7TC21.ok961

def hc963 : HCert := HCert.base LibAOmega6Q7TC21.c963
theorem hok963 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨521, (some 521), 1, none⟩, ⟨18, none, 1, none⟩] hc963 = true := base_okH LibAOmega6Q7TC21.ok963

def hc965 : HCert := HCert.base LibAOmega6Q7TC22.c965
theorem hok965 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨522, (some 522), 1, none⟩, ⟨18, none, 1, none⟩] hc965 = true := base_okH LibAOmega6Q7TC22.ok965

def hc967 : HCert := HCert.base LibAOmega6Q7TC22.c967
theorem hok967 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨523, (some 539), 1, none⟩, ⟨18, none, 1, none⟩] hc967 = true := base_okH LibAOmega6Q7TC22.ok967

def hc969 : HCert := HCert.base LibAOmega6Q7TC22.c969
theorem hok969 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨540, (some 540), 1, none⟩, ⟨18, none, 1, none⟩] hc969 = true := base_okH LibAOmega6Q7TC22.ok969

def hc971 : HCert := HCert.base LibAOmega6Q7TC22.c971
theorem hok971 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨541, (some 545), 1, none⟩, ⟨18, none, 1, none⟩] hc971 = true := base_okH LibAOmega6Q7TC22.ok971

def hc973 : HCert := HCert.base LibAOmega6Q7TC22.c973
theorem hok973 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨546, (some 546), 1, none⟩, ⟨18, none, 1, none⟩] hc973 = true := base_okH LibAOmega6Q7TC22.ok973

def hc975 : HCert := HCert.base LibAOmega6Q7TC22.c975
theorem hok975 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨547, (some 555), 1, none⟩, ⟨18, none, 1, none⟩] hc975 = true := base_okH LibAOmega6Q7TC22.ok975

def hc977 : HCert := HCert.base LibAOmega6Q7TC22.c977
theorem hok977 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨556, (some 556), 1, none⟩, ⟨18, none, 1, none⟩] hc977 = true := base_okH LibAOmega6Q7TC22.ok977

def hc979 : HCert := HCert.base LibAOmega6Q7TC22.c979
theorem hok979 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨557, (some 561), 1, none⟩, ⟨18, none, 1, none⟩] hc979 = true := base_okH LibAOmega6Q7TC22.ok979

def hc981 : HCert := HCert.base LibAOmega6Q7TC22.c981
theorem hok981 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨562, (some 562), 1, none⟩, ⟨18, none, 1, none⟩] hc981 = true := base_okH LibAOmega6Q7TC22.ok981

def hc983 : HCert := HCert.base LibAOmega6Q7TC22.c983
theorem hok983 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨563, (some 567), 1, none⟩, ⟨18, none, 1, none⟩] hc983 = true := base_okH LibAOmega6Q7TC22.ok983

def hc985 : HCert := HCert.base LibAOmega6Q7TC22.c985
theorem hok985 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨568, (some 568), 1, none⟩, ⟨18, none, 1, none⟩] hc985 = true := base_okH LibAOmega6Q7TC22.ok985

def hc987 : HCert := HCert.base LibAOmega6Q7TC22.c987
theorem hok987 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨569, (some 569), 1, none⟩, ⟨18, none, 1, none⟩] hc987 = true := base_okH LibAOmega6Q7TC22.ok987

def hc989 : HCert := HCert.base LibAOmega6Q7TC22.c989
theorem hok989 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨570, (some 570), 1, none⟩, ⟨18, none, 1, none⟩] hc989 = true := base_okH LibAOmega6Q7TC22.ok989

def hc991 : HCert := HCert.base LibAOmega6Q7TC22.c991
theorem hok991 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨571, (some 575), 1, none⟩, ⟨18, none, 1, none⟩] hc991 = true := base_okH LibAOmega6Q7TC22.ok991

def hc993 : HCert := HCert.base LibAOmega6Q7TC22.c993
theorem hok993 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨576, (some 576), 1, none⟩, ⟨18, none, 1, none⟩] hc993 = true := base_okH LibAOmega6Q7TC22.ok993

def hc995 : HCert := HCert.base LibAOmega6Q7TC22.c995
theorem hok995 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨577, (some 585), 1, none⟩, ⟨18, none, 1, none⟩] hc995 = true := base_okH LibAOmega6Q7TC22.ok995

def hc997 : HCert := HCert.base LibAOmega6Q7TC22.c997
theorem hok997 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨586, (some 586), 1, none⟩, ⟨18, none, 1, none⟩] hc997 = true := base_okH LibAOmega6Q7TC22.ok997

def hc998 : HCert := HCert.base LibAOmega6Q7TC23.c998
theorem hok998 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨587, none, 1, none⟩, ⟨18, none, 1, none⟩] hc998 = true := base_okH LibAOmega6Q7TC23.ok998

def hc1000 : HCert := HCert.base LibAOmega6Q7TC23.c1000
theorem hok1000 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨17, (some 17), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc1000 = true := base_okH LibAOmega6Q7TC23.ok1000

def hc1005 : HCert := HCert.base LibAOmega6Q7TC23.c1005
theorem hok1005 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨19, (some 21), 1, none⟩, ⟨20, none, 1, none⟩] hc1005 = true := base_okH LibAOmega6Q7TC23.ok1005

def hc1007 : HCert := HCert.base LibAOmega6Q7TC23.c1007
theorem hok1007 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨20, none, 1, none⟩] hc1007 = true := base_okH LibAOmega6Q7TC23.ok1007

def hc1009 : HCert := HCert.base LibAOmega6Q7TC23.c1009
theorem hok1009 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨23, (some 27), 1, none⟩, ⟨20, none, 1, none⟩] hc1009 = true := base_okH LibAOmega6Q7TC23.ok1009

def hc1011 : HCert := HCert.base LibAOmega6Q7TC24.c1011
theorem hok1011 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨20, none, 1, none⟩] hc1011 = true := base_okH LibAOmega6Q7TC24.ok1011

def hc1013 : HCert := HCert.base LibAOmega6Q7TC24.c1013
theorem hok1013 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨29, (some 29), 1, none⟩, ⟨20, none, 1, none⟩] hc1013 = true := base_okH LibAOmega6Q7TC24.ok1013

def hc1015 : HCert := HCert.base LibAOmega6Q7TC24.c1015
theorem hok1015 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨20, none, 1, none⟩] hc1015 = true := base_okH LibAOmega6Q7TC24.ok1015

def hc1017 : HCert := HCert.base LibAOmega6Q7TC24.c1017
theorem hok1017 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨31, (some 35), 1, none⟩, ⟨20, none, 1, none⟩] hc1017 = true := base_okH LibAOmega6Q7TC24.ok1017

def hc1019 : HCert := HCert.base LibAOmega6Q7TC24.c1019
theorem hok1019 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨36, (some 36), 1, none⟩, ⟨20, none, 1, none⟩] hc1019 = true := base_okH LibAOmega6Q7TC24.ok1019

def hc1021 : HCert := HCert.base LibAOmega6Q7TC24.c1021
theorem hok1021 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨37, (some 39), 1, none⟩, ⟨20, none, 1, none⟩] hc1021 = true := base_okH LibAOmega6Q7TC24.ok1021

def hc1023 : HCert := HCert.base LibAOmega6Q7TC24.c1023
theorem hok1023 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨40, (some 40), 1, none⟩, ⟨20, none, 1, none⟩] hc1023 = true := base_okH LibAOmega6Q7TC24.ok1023

def hc1025 : HCert := HCert.base LibAOmega6Q7TC24.c1025
theorem hok1025 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨41, (some 41), 1, none⟩, ⟨20, none, 1, none⟩] hc1025 = true := base_okH LibAOmega6Q7TC24.ok1025

def hc1027 : HCert := HCert.base LibAOmega6Q7TC24.c1027
theorem hok1027 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨42, (some 42), 1, none⟩, ⟨20, none, 1, none⟩] hc1027 = true := base_okH LibAOmega6Q7TC24.ok1027

def hc1029 : HCert := HCert.base LibAOmega6Q7TC24.c1029
theorem hok1029 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨43, (some 45), 1, none⟩, ⟨20, none, 1, none⟩] hc1029 = true := base_okH LibAOmega6Q7TC24.ok1029

def hc1031 : HCert := HCert.base LibAOmega6Q7TC24.c1031
theorem hok1031 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨46, (some 46), 1, none⟩, ⟨20, none, 1, none⟩] hc1031 = true := base_okH LibAOmega6Q7TC24.ok1031

def hc1033 : HCert := HCert.base LibAOmega6Q7TC24.c1033
theorem hok1033 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨47, (some 51), 1, none⟩, ⟨20, none, 1, none⟩] hc1033 = true := base_okH LibAOmega6Q7TC24.ok1033

def hc1035 : HCert := HCert.base LibAOmega6Q7TC24.c1035
theorem hok1035 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨52, (some 52), 1, none⟩, ⟨20, none, 1, none⟩] hc1035 = true := base_okH LibAOmega6Q7TC24.ok1035

def hc1037 : HCert := HCert.base LibAOmega6Q7TC24.c1037
theorem hok1037 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨53, (some 57), 1, none⟩, ⟨20, none, 1, none⟩] hc1037 = true := base_okH LibAOmega6Q7TC24.ok1037

def hc1039 : HCert := HCert.base LibAOmega6Q7TC24.c1039
theorem hok1039 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨58, (some 58), 1, none⟩, ⟨20, none, 1, none⟩] hc1039 = true := base_okH LibAOmega6Q7TC24.ok1039

def hc1041 : HCert := HCert.base LibAOmega6Q7TC24.c1041
theorem hok1041 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨59, (some 59), 1, none⟩, ⟨20, none, 1, none⟩] hc1041 = true := base_okH LibAOmega6Q7TC24.ok1041

def hc1043 : HCert := HCert.base LibAOmega6Q7TC24.c1043
theorem hok1043 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨60, (some 60), 1, none⟩, ⟨20, none, 1, none⟩] hc1043 = true := base_okH LibAOmega6Q7TC24.ok1043

def hc1045 : HCert := HCert.base LibAOmega6Q7TC24.c1045
theorem hok1045 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨61, (some 65), 1, none⟩, ⟨20, none, 1, none⟩] hc1045 = true := base_okH LibAOmega6Q7TC24.ok1045

def hc1047 : HCert := HCert.base LibAOmega6Q7TC24.c1047
theorem hok1047 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨66, (some 66), 1, none⟩, ⟨20, none, 1, none⟩] hc1047 = true := base_okH LibAOmega6Q7TC24.ok1047

def hc1049 : HCert := HCert.base LibAOmega6Q7TC24.c1049
theorem hok1049 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨67, (some 69), 1, none⟩, ⟨20, none, 1, none⟩] hc1049 = true := base_okH LibAOmega6Q7TC24.ok1049

def hc1051 : HCert := HCert.base LibAOmega6Q7TC24.c1051
theorem hok1051 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨70, (some 70), 1, none⟩, ⟨20, none, 1, none⟩] hc1051 = true := base_okH LibAOmega6Q7TC24.ok1051

def hc1053 : HCert := HCert.base LibAOmega6Q7TC24.c1053
theorem hok1053 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨71, (some 71), 1, none⟩, ⟨20, none, 1, none⟩] hc1053 = true := base_okH LibAOmega6Q7TC24.ok1053

def hc1055 : HCert := HCert.base LibAOmega6Q7TC24.c1055
theorem hok1055 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨72, (some 72), 1, none⟩, ⟨20, none, 1, none⟩] hc1055 = true := base_okH LibAOmega6Q7TC24.ok1055

def hc1057 : HCert := HCert.base LibAOmega6Q7TC24.c1057
theorem hok1057 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨73, (some 77), 1, none⟩, ⟨20, none, 1, none⟩] hc1057 = true := base_okH LibAOmega6Q7TC24.ok1057

def hc1059 : HCert := HCert.base LibAOmega6Q7TC24.c1059
theorem hok1059 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨78, (some 78), 1, none⟩, ⟨20, none, 1, none⟩] hc1059 = true := base_okH LibAOmega6Q7TC24.ok1059

def hc1061 : HCert := HCert.base LibAOmega6Q7TC24.c1061
theorem hok1061 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨79, (some 81), 1, none⟩, ⟨20, none, 1, none⟩] hc1061 = true := base_okH LibAOmega6Q7TC24.ok1061

def hc1063 : HCert := HCert.base LibAOmega6Q7TC24.c1063
theorem hok1063 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨82, (some 82), 1, none⟩, ⟨20, none, 1, none⟩] hc1063 = true := base_okH LibAOmega6Q7TC24.ok1063

def hc1065 : HCert := HCert.base LibAOmega6Q7TC24.c1065
theorem hok1065 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨83, (some 87), 1, none⟩, ⟨20, none, 1, none⟩] hc1065 = true := base_okH LibAOmega6Q7TC24.ok1065

def hc1067 : HCert := HCert.base LibAOmega6Q7TC24.c1067
theorem hok1067 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨88, (some 88), 1, none⟩, ⟨20, none, 1, none⟩] hc1067 = true := base_okH LibAOmega6Q7TC24.ok1067

def hc1069 : HCert := HCert.base LibAOmega6Q7TC24.c1069
theorem hok1069 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨89, (some 95), 1, none⟩, ⟨20, none, 1, none⟩] hc1069 = true := base_okH LibAOmega6Q7TC24.ok1069

def hc1071 : HCert := HCert.base LibAOmega6Q7TC24.c1071
theorem hok1071 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨96, (some 96), 1, none⟩, ⟨20, none, 1, none⟩] hc1071 = true := base_okH LibAOmega6Q7TC24.ok1071

def hc1073 : HCert := HCert.base LibAOmega6Q7TC24.c1073
theorem hok1073 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨97, (some 99), 1, none⟩, ⟨20, none, 1, none⟩] hc1073 = true := base_okH LibAOmega6Q7TC24.ok1073

def hc1075 : HCert := HCert.base LibAOmega6Q7TC24.c1075
theorem hok1075 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨100, (some 100), 1, none⟩, ⟨20, none, 1, none⟩] hc1075 = true := base_okH LibAOmega6Q7TC24.ok1075

def hc1077 : HCert := HCert.base LibAOmega6Q7TC24.c1077
theorem hok1077 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨101, (some 101), 1, none⟩, ⟨20, none, 1, none⟩] hc1077 = true := base_okH LibAOmega6Q7TC24.ok1077

def hc1079 : HCert := HCert.base LibAOmega6Q7TC24.c1079
theorem hok1079 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨102, (some 102), 1, none⟩, ⟨20, none, 1, none⟩] hc1079 = true := base_okH LibAOmega6Q7TC24.ok1079

def hc1081 : HCert := HCert.base LibAOmega6Q7TC24.c1081
theorem hok1081 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨103, (some 105), 1, none⟩, ⟨20, none, 1, none⟩] hc1081 = true := base_okH LibAOmega6Q7TC24.ok1081

def hc1083 : HCert := HCert.base LibAOmega6Q7TC24.c1083
theorem hok1083 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨106, (some 106), 1, none⟩, ⟨20, none, 1, none⟩] hc1083 = true := base_okH LibAOmega6Q7TC24.ok1083

def hc1085 : HCert := HCert.base LibAOmega6Q7TC24.c1085
theorem hok1085 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨107, (some 107), 1, none⟩, ⟨20, none, 1, none⟩] hc1085 = true := base_okH LibAOmega6Q7TC24.ok1085

def hc1087 : HCert := HCert.base LibAOmega6Q7TC24.c1087
theorem hok1087 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨108, (some 108), 1, none⟩, ⟨20, none, 1, none⟩] hc1087 = true := base_okH LibAOmega6Q7TC24.ok1087

def hc1089 : HCert := HCert.base LibAOmega6Q7TC24.c1089
theorem hok1089 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨109, (some 111), 1, none⟩, ⟨20, none, 1, none⟩] hc1089 = true := base_okH LibAOmega6Q7TC24.ok1089

def hc1091 : HCert := HCert.base LibAOmega6Q7TC24.c1091
theorem hok1091 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨112, (some 112), 1, none⟩, ⟨20, none, 1, none⟩] hc1091 = true := base_okH LibAOmega6Q7TC24.ok1091

def hc1093 : HCert := HCert.base LibAOmega6Q7TC24.c1093
theorem hok1093 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨113, (some 125), 1, none⟩, ⟨20, none, 1, none⟩] hc1093 = true := base_okH LibAOmega6Q7TC24.ok1093

def hc1095 : HCert := HCert.base LibAOmega6Q7TC24.c1095
theorem hok1095 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨126, (some 126), 1, none⟩, ⟨20, none, 1, none⟩] hc1095 = true := base_okH LibAOmega6Q7TC24.ok1095

def hc1097 : HCert := HCert.base LibAOmega6Q7TC24.c1097
theorem hok1097 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨127, (some 129), 1, none⟩, ⟨20, none, 1, none⟩] hc1097 = true := base_okH LibAOmega6Q7TC24.ok1097

def hc1099 : HCert := HCert.base LibAOmega6Q7TC24.c1099
theorem hok1099 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨130, (some 130), 1, none⟩, ⟨20, none, 1, none⟩] hc1099 = true := base_okH LibAOmega6Q7TC24.ok1099

def hc1101 : HCert := HCert.base LibAOmega6Q7TC24.c1101
theorem hok1101 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨131, (some 135), 1, none⟩, ⟨20, none, 1, none⟩] hc1101 = true := base_okH LibAOmega6Q7TC24.ok1101

def hc1103 : HCert := HCert.base LibAOmega6Q7TC24.c1103
theorem hok1103 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨136, (some 136), 1, none⟩, ⟨20, none, 1, none⟩] hc1103 = true := base_okH LibAOmega6Q7TC24.ok1103

def hc1105 : HCert := HCert.base LibAOmega6Q7TC24.c1105
theorem hok1105 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨137, (some 137), 1, none⟩, ⟨20, none, 1, none⟩] hc1105 = true := base_okH LibAOmega6Q7TC24.ok1105

def hc1107 : HCert := HCert.base LibAOmega6Q7TC24.c1107
theorem hok1107 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, (some 138), 1, none⟩, ⟨20, none, 1, none⟩] hc1107 = true := base_okH LibAOmega6Q7TC24.ok1107

def hc1109 : HCert := HCert.base LibAOmega6Q7TC24.c1109
theorem hok1109 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨139, (some 147), 1, none⟩, ⟨20, none, 1, none⟩] hc1109 = true := base_okH LibAOmega6Q7TC24.ok1109

def hc1111 : HCert := HCert.base LibAOmega6Q7TC24.c1111
theorem hok1111 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨148, (some 148), 1, none⟩, ⟨20, none, 1, none⟩] hc1111 = true := base_okH LibAOmega6Q7TC24.ok1111

def hc1113 : HCert := HCert.base LibAOmega6Q7TC24.c1113
theorem hok1113 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨149, (some 149), 1, none⟩, ⟨20, none, 1, none⟩] hc1113 = true := base_okH LibAOmega6Q7TC24.ok1113

def hc1115 : HCert := HCert.base LibAOmega6Q7TC24.c1115
theorem hok1115 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨150, (some 150), 1, none⟩, ⟨20, none, 1, none⟩] hc1115 = true := base_okH LibAOmega6Q7TC24.ok1115

def hc1117 : HCert := HCert.base LibAOmega6Q7TC24.c1117
theorem hok1117 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨151, (some 155), 1, none⟩, ⟨20, none, 1, none⟩] hc1117 = true := base_okH LibAOmega6Q7TC24.ok1117

def hc1119 : HCert := HCert.base LibAOmega6Q7TC24.c1119
theorem hok1119 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, (some 156), 1, none⟩, ⟨20, none, 1, none⟩] hc1119 = true := base_okH LibAOmega6Q7TC24.ok1119

def hc1121 : HCert := HCert.base LibAOmega6Q7TC24.c1121
theorem hok1121 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨157, (some 161), 1, none⟩, ⟨20, none, 1, none⟩] hc1121 = true := base_okH LibAOmega6Q7TC24.ok1121

def hc1123 : HCert := HCert.base LibAOmega6Q7TC24.c1123
theorem hok1123 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨162, (some 162), 1, none⟩, ⟨20, none, 1, none⟩] hc1123 = true := base_okH LibAOmega6Q7TC24.ok1123

def hc1125 : HCert := HCert.base LibAOmega6Q7TC24.c1125
theorem hok1125 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨163, (some 165), 1, none⟩, ⟨20, none, 1, none⟩] hc1125 = true := base_okH LibAOmega6Q7TC24.ok1125

def hc1127 : HCert := HCert.base LibAOmega6Q7TC24.c1127
theorem hok1127 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, (some 166), 1, none⟩, ⟨20, none, 1, none⟩] hc1127 = true := base_okH LibAOmega6Q7TC24.ok1127

def hc1129 : HCert := HCert.base LibAOmega6Q7TC24.c1129
theorem hok1129 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨167, (some 171), 1, none⟩, ⟨20, none, 1, none⟩] hc1129 = true := base_okH LibAOmega6Q7TC24.ok1129

def hc1131 : HCert := HCert.base LibAOmega6Q7TC24.c1131
theorem hok1131 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, (some 172), 1, none⟩, ⟨20, none, 1, none⟩] hc1131 = true := base_okH LibAOmega6Q7TC24.ok1131

def hc1133 : HCert := HCert.base LibAOmega6Q7TC24.c1133
theorem hok1133 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨173, (some 177), 1, none⟩, ⟨20, none, 1, none⟩] hc1133 = true := base_okH LibAOmega6Q7TC24.ok1133

def hc1135 : HCert := HCert.base LibAOmega6Q7TC24.c1135
theorem hok1135 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨178, (some 178), 1, none⟩, ⟨20, none, 1, none⟩] hc1135 = true := base_okH LibAOmega6Q7TC24.ok1135

def hc1137 : HCert := HCert.base LibAOmega6Q7TC24.c1137
theorem hok1137 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨179, (some 179), 1, none⟩, ⟨20, none, 1, none⟩] hc1137 = true := base_okH LibAOmega6Q7TC24.ok1137

def hc1139 : HCert := HCert.base LibAOmega6Q7TC24.c1139
theorem hok1139 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨180, (some 180), 1, none⟩, ⟨20, none, 1, none⟩] hc1139 = true := base_okH LibAOmega6Q7TC24.ok1139

def hc1141 : HCert := HCert.base LibAOmega6Q7TC24.c1141
theorem hok1141 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨181, (some 189), 1, none⟩, ⟨20, none, 1, none⟩] hc1141 = true := base_okH LibAOmega6Q7TC24.ok1141

def hc1143 : HCert := HCert.base LibAOmega6Q7TC24.c1143
theorem hok1143 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, (some 190), 1, none⟩, ⟨20, none, 1, none⟩] hc1143 = true := base_okH LibAOmega6Q7TC24.ok1143

def hc1145 : HCert := HCert.base LibAOmega6Q7TC24.c1145
theorem hok1145 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨191, (some 191), 1, none⟩, ⟨20, none, 1, none⟩] hc1145 = true := base_okH LibAOmega6Q7TC24.ok1145

def hc1147 : HCert := HCert.base LibAOmega6Q7TC25.c1147
theorem hok1147 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, (some 192), 1, none⟩, ⟨20, none, 1, none⟩] hc1147 = true := base_okH LibAOmega6Q7TC25.ok1147

def hc1149 : HCert := HCert.base LibAOmega6Q7TC25.c1149
theorem hok1149 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨193, (some 195), 1, none⟩, ⟨20, none, 1, none⟩] hc1149 = true := base_okH LibAOmega6Q7TC25.ok1149

def hc1151 : HCert := HCert.base LibAOmega6Q7TC25.c1151
theorem hok1151 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨196, (some 196), 1, none⟩, ⟨20, none, 1, none⟩] hc1151 = true := base_okH LibAOmega6Q7TC25.ok1151

def hc1153 : HCert := HCert.base LibAOmega6Q7TC25.c1153
theorem hok1153 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨197, (some 197), 1, none⟩, ⟨20, none, 1, none⟩] hc1153 = true := base_okH LibAOmega6Q7TC25.ok1153

def hc1155 : HCert := HCert.base LibAOmega6Q7TC25.c1155
theorem hok1155 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨198, (some 198), 1, none⟩, ⟨20, none, 1, none⟩] hc1155 = true := base_okH LibAOmega6Q7TC25.ok1155

def hc1157 : HCert := HCert.base LibAOmega6Q7TC25.c1157
theorem hok1157 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨199, (some 209), 1, none⟩, ⟨20, none, 1, none⟩] hc1157 = true := base_okH LibAOmega6Q7TC25.ok1157

def hc1159 : HCert := HCert.base LibAOmega6Q7TC25.c1159
theorem hok1159 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨210, (some 210), 1, none⟩, ⟨20, none, 1, none⟩] hc1159 = true := base_okH LibAOmega6Q7TC25.ok1159

def hc1161 : HCert := HCert.base LibAOmega6Q7TC25.c1161
theorem hok1161 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨211, (some 221), 1, none⟩, ⟨20, none, 1, none⟩] hc1161 = true := base_okH LibAOmega6Q7TC25.ok1161

def hc1163 : HCert := HCert.base LibAOmega6Q7TC25.c1163
theorem hok1163 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨222, (some 222), 1, none⟩, ⟨20, none, 1, none⟩] hc1163 = true := base_okH LibAOmega6Q7TC25.ok1163

def hc1165 : HCert := HCert.base LibAOmega6Q7TC25.c1165
theorem hok1165 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨223, (some 225), 1, none⟩, ⟨20, none, 1, none⟩] hc1165 = true := base_okH LibAOmega6Q7TC25.ok1165

def hc1167 : HCert := HCert.base LibAOmega6Q7TC25.c1167
theorem hok1167 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨226, (some 226), 1, none⟩, ⟨20, none, 1, none⟩] hc1167 = true := base_okH LibAOmega6Q7TC25.ok1167

def hc1169 : HCert := HCert.base LibAOmega6Q7TC25.c1169
theorem hok1169 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨227, (some 227), 1, none⟩, ⟨20, none, 1, none⟩] hc1169 = true := base_okH LibAOmega6Q7TC25.ok1169

def hc1171 : HCert := HCert.base LibAOmega6Q7TC25.c1171
theorem hok1171 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨228, (some 228), 1, none⟩, ⟨20, none, 1, none⟩] hc1171 = true := base_okH LibAOmega6Q7TC25.ok1171

def hc1173 : HCert := HCert.base LibAOmega6Q7TC25.c1173
theorem hok1173 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨229, (some 231), 1, none⟩, ⟨20, none, 1, none⟩] hc1173 = true := base_okH LibAOmega6Q7TC25.ok1173

def hc1175 : HCert := HCert.base LibAOmega6Q7TC25.c1175
theorem hok1175 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨232, (some 232), 1, none⟩, ⟨20, none, 1, none⟩] hc1175 = true := base_okH LibAOmega6Q7TC25.ok1175

def hc1177 : HCert := HCert.base LibAOmega6Q7TC25.c1177
theorem hok1177 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨233, (some 237), 1, none⟩, ⟨20, none, 1, none⟩] hc1177 = true := base_okH LibAOmega6Q7TC25.ok1177

def hc1179 : HCert := HCert.base LibAOmega6Q7TC25.c1179
theorem hok1179 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨238, (some 238), 1, none⟩, ⟨20, none, 1, none⟩] hc1179 = true := base_okH LibAOmega6Q7TC25.ok1179

def hc1181 : HCert := HCert.base LibAOmega6Q7TC25.c1181
theorem hok1181 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨239, (some 239), 1, none⟩, ⟨20, none, 1, none⟩] hc1181 = true := base_okH LibAOmega6Q7TC25.ok1181

def hc1183 : HCert := HCert.base LibAOmega6Q7TC25.c1183
theorem hok1183 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨240, (some 240), 1, none⟩, ⟨20, none, 1, none⟩] hc1183 = true := base_okH LibAOmega6Q7TC25.ok1183

def hc1185 : HCert := HCert.base LibAOmega6Q7TC25.c1185
theorem hok1185 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨241, (some 249), 1, none⟩, ⟨20, none, 1, none⟩] hc1185 = true := base_okH LibAOmega6Q7TC25.ok1185

def hc1187 : HCert := HCert.base LibAOmega6Q7TC25.c1187
theorem hok1187 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨250, (some 250), 1, none⟩, ⟨20, none, 1, none⟩] hc1187 = true := base_okH LibAOmega6Q7TC25.ok1187

def hc1189 : HCert := HCert.base LibAOmega6Q7TC25.c1189
theorem hok1189 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨251, (some 255), 1, none⟩, ⟨20, none, 1, none⟩] hc1189 = true := base_okH LibAOmega6Q7TC25.ok1189

def hc1191 : HCert := HCert.base LibAOmega6Q7TC25.c1191
theorem hok1191 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨256, (some 256), 1, none⟩, ⟨20, none, 1, none⟩] hc1191 = true := base_okH LibAOmega6Q7TC25.ok1191

def hc1193 : HCert := HCert.base LibAOmega6Q7TC25.c1193
theorem hok1193 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨257, (some 261), 1, none⟩, ⟨20, none, 1, none⟩] hc1193 = true := base_okH LibAOmega6Q7TC25.ok1193

def hc1195 : HCert := HCert.base LibAOmega6Q7TC25.c1195
theorem hok1195 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨262, (some 262), 1, none⟩, ⟨20, none, 1, none⟩] hc1195 = true := base_okH LibAOmega6Q7TC25.ok1195

def hc1197 : HCert := HCert.base LibAOmega6Q7TC25.c1197
theorem hok1197 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨263, (some 267), 1, none⟩, ⟨20, none, 1, none⟩] hc1197 = true := base_okH LibAOmega6Q7TC25.ok1197

def hc1199 : HCert := HCert.base LibAOmega6Q7TC25.c1199
theorem hok1199 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨268, (some 268), 1, none⟩, ⟨20, none, 1, none⟩] hc1199 = true := base_okH LibAOmega6Q7TC25.ok1199

def hc1201 : HCert := HCert.base LibAOmega6Q7TC25.c1201
theorem hok1201 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨269, (some 269), 1, none⟩, ⟨20, none, 1, none⟩] hc1201 = true := base_okH LibAOmega6Q7TC25.ok1201

def hc1203 : HCert := HCert.base LibAOmega6Q7TC25.c1203
theorem hok1203 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨270, (some 270), 1, none⟩, ⟨20, none, 1, none⟩] hc1203 = true := base_okH LibAOmega6Q7TC25.ok1203

def hc1205 : HCert := HCert.base LibAOmega6Q7TC25.c1205
theorem hok1205 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨271, (some 275), 1, none⟩, ⟨20, none, 1, none⟩] hc1205 = true := base_okH LibAOmega6Q7TC25.ok1205

def hc1207 : HCert := HCert.base LibAOmega6Q7TC25.c1207
theorem hok1207 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨276, (some 276), 1, none⟩, ⟨20, none, 1, none⟩] hc1207 = true := base_okH LibAOmega6Q7TC25.ok1207

def hc1209 : HCert := HCert.base LibAOmega6Q7TC25.c1209
theorem hok1209 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨277, (some 279), 1, none⟩, ⟨20, none, 1, none⟩] hc1209 = true := base_okH LibAOmega6Q7TC25.ok1209

def hc1211 : HCert := HCert.base LibAOmega6Q7TC25.c1211
theorem hok1211 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨280, (some 280), 1, none⟩, ⟨20, none, 1, none⟩] hc1211 = true := base_okH LibAOmega6Q7TC25.ok1211

def hc1213 : HCert := HCert.base LibAOmega6Q7TC25.c1213
theorem hok1213 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨281, (some 281), 1, none⟩, ⟨20, none, 1, none⟩] hc1213 = true := base_okH LibAOmega6Q7TC25.ok1213

def hc1215 : HCert := HCert.base LibAOmega6Q7TC25.c1215
theorem hok1215 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨282, (some 282), 1, none⟩, ⟨20, none, 1, none⟩] hc1215 = true := base_okH LibAOmega6Q7TC25.ok1215

def hc1217 : HCert := HCert.base LibAOmega6Q7TC25.c1217
theorem hok1217 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨283, (some 291), 1, none⟩, ⟨20, none, 1, none⟩] hc1217 = true := base_okH LibAOmega6Q7TC25.ok1217

def hc1219 : HCert := HCert.base LibAOmega6Q7TC25.c1219
theorem hok1219 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨292, (some 292), 1, none⟩, ⟨20, none, 1, none⟩] hc1219 = true := base_okH LibAOmega6Q7TC25.ok1219

def hc1221 : HCert := HCert.base LibAOmega6Q7TC25.c1221
theorem hok1221 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨293, (some 305), 1, none⟩, ⟨20, none, 1, none⟩] hc1221 = true := base_okH LibAOmega6Q7TC25.ok1221

def hc1223 : HCert := HCert.base LibAOmega6Q7TC25.c1223
theorem hok1223 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨306, (some 306), 1, none⟩, ⟨20, none, 1, none⟩] hc1223 = true := base_okH LibAOmega6Q7TC25.ok1223

def hc1225 : HCert := HCert.base LibAOmega6Q7TC25.c1225
theorem hok1225 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨307, (some 309), 1, none⟩, ⟨20, none, 1, none⟩] hc1225 = true := base_okH LibAOmega6Q7TC25.ok1225

def hc1227 : HCert := HCert.base LibAOmega6Q7TC25.c1227
theorem hok1227 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨310, (some 310), 1, none⟩, ⟨20, none, 1, none⟩] hc1227 = true := base_okH LibAOmega6Q7TC25.ok1227

def hc1229 : HCert := HCert.base LibAOmega6Q7TC25.c1229
theorem hok1229 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨311, (some 311), 1, none⟩, ⟨20, none, 1, none⟩] hc1229 = true := base_okH LibAOmega6Q7TC25.ok1229

def hc1231 : HCert := HCert.base LibAOmega6Q7TC25.c1231
theorem hok1231 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨312, (some 312), 1, none⟩, ⟨20, none, 1, none⟩] hc1231 = true := base_okH LibAOmega6Q7TC25.ok1231

def hc1233 : HCert := HCert.base LibAOmega6Q7TC25.c1233
theorem hok1233 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨313, (some 315), 1, none⟩, ⟨20, none, 1, none⟩] hc1233 = true := base_okH LibAOmega6Q7TC25.ok1233

def hc1235 : HCert := HCert.base LibAOmega6Q7TC25.c1235
theorem hok1235 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨316, (some 316), 1, none⟩, ⟨20, none, 1, none⟩] hc1235 = true := base_okH LibAOmega6Q7TC25.ok1235

def hc1237 : HCert := HCert.base LibAOmega6Q7TC25.c1237
theorem hok1237 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨317, (some 329), 1, none⟩, ⟨20, none, 1, none⟩] hc1237 = true := base_okH LibAOmega6Q7TC25.ok1237

def hc1239 : HCert := HCert.base LibAOmega6Q7TC25.c1239
theorem hok1239 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨20, none, 1, none⟩] hc1239 = true := base_okH LibAOmega6Q7TC25.ok1239

def hc1241 : HCert := HCert.base LibAOmega6Q7TC25.c1241
theorem hok1241 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨331, (some 335), 1, none⟩, ⟨20, none, 1, none⟩] hc1241 = true := base_okH LibAOmega6Q7TC25.ok1241

def hc1243 : HCert := HCert.base LibAOmega6Q7TC25.c1243
theorem hok1243 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨336, (some 336), 1, none⟩, ⟨20, none, 1, none⟩] hc1243 = true := base_okH LibAOmega6Q7TC25.ok1243

def hc1245 : HCert := HCert.base LibAOmega6Q7TC25.c1245
theorem hok1245 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨337, (some 345), 1, none⟩, ⟨20, none, 1, none⟩] hc1245 = true := base_okH LibAOmega6Q7TC25.ok1245

def hc1247 : HCert := HCert.base LibAOmega6Q7TC26.c1247
theorem hok1247 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨346, (some 346), 1, none⟩, ⟨20, none, 1, none⟩] hc1247 = true := base_okH LibAOmega6Q7TC26.ok1247

def hc1249 : HCert := HCert.base LibAOmega6Q7TC26.c1249
theorem hok1249 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨347, (some 347), 1, none⟩, ⟨20, none, 1, none⟩] hc1249 = true := base_okH LibAOmega6Q7TC26.ok1249

def hc1251 : HCert := HCert.base LibAOmega6Q7TC26.c1251
theorem hok1251 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨348, (some 348), 1, none⟩, ⟨20, none, 1, none⟩] hc1251 = true := base_okH LibAOmega6Q7TC26.ok1251

def hc1253 : HCert := HCert.base LibAOmega6Q7TC26.c1253
theorem hok1253 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨349, (some 351), 1, none⟩, ⟨20, none, 1, none⟩] hc1253 = true := base_okH LibAOmega6Q7TC26.ok1253

def hc1255 : HCert := HCert.base LibAOmega6Q7TC26.c1255
theorem hok1255 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨352, (some 352), 1, none⟩, ⟨20, none, 1, none⟩] hc1255 = true := base_okH LibAOmega6Q7TC26.ok1255

def hc1257 : HCert := HCert.base LibAOmega6Q7TC26.c1257
theorem hok1257 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨353, (some 357), 1, none⟩, ⟨20, none, 1, none⟩] hc1257 = true := base_okH LibAOmega6Q7TC26.ok1257

def hc1259 : HCert := HCert.base LibAOmega6Q7TC26.c1259
theorem hok1259 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨358, (some 358), 1, none⟩, ⟨20, none, 1, none⟩] hc1259 = true := base_okH LibAOmega6Q7TC26.ok1259

def hc1261 : HCert := HCert.base LibAOmega6Q7TC26.c1261
theorem hok1261 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨359, (some 365), 1, none⟩, ⟨20, none, 1, none⟩] hc1261 = true := base_okH LibAOmega6Q7TC26.ok1261

def hc1263 : HCert := HCert.base LibAOmega6Q7TC26.c1263
theorem hok1263 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨366, (some 366), 1, none⟩, ⟨20, none, 1, none⟩] hc1263 = true := base_okH LibAOmega6Q7TC26.ok1263

def hc1265 : HCert := HCert.base LibAOmega6Q7TC26.c1265
theorem hok1265 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨367, (some 371), 1, none⟩, ⟨20, none, 1, none⟩] hc1265 = true := base_okH LibAOmega6Q7TC26.ok1265

def hc1267 : HCert := HCert.base LibAOmega6Q7TC26.c1267
theorem hok1267 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨372, (some 372), 1, none⟩, ⟨20, none, 1, none⟩] hc1267 = true := base_okH LibAOmega6Q7TC26.ok1267

def hc1269 : HCert := HCert.base LibAOmega6Q7TC26.c1269
theorem hok1269 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨373, (some 377), 1, none⟩, ⟨20, none, 1, none⟩] hc1269 = true := base_okH LibAOmega6Q7TC26.ok1269

def hc1271 : HCert := HCert.base LibAOmega6Q7TC26.c1271
theorem hok1271 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨378, (some 378), 1, none⟩, ⟨20, none, 1, none⟩] hc1271 = true := base_okH LibAOmega6Q7TC26.ok1271

def hc1273 : HCert := HCert.base LibAOmega6Q7TC26.c1273
theorem hok1273 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨379, (some 381), 1, none⟩, ⟨20, none, 1, none⟩] hc1273 = true := base_okH LibAOmega6Q7TC26.ok1273

def hc1275 : HCert := HCert.base LibAOmega6Q7TC26.c1275
theorem hok1275 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨382, (some 382), 1, none⟩, ⟨20, none, 1, none⟩] hc1275 = true := base_okH LibAOmega6Q7TC26.ok1275

def hc1277 : HCert := HCert.base LibAOmega6Q7TC26.c1277
theorem hok1277 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨383, (some 387), 1, none⟩, ⟨20, none, 1, none⟩] hc1277 = true := base_okH LibAOmega6Q7TC26.ok1277

def hc1279 : HCert := HCert.base LibAOmega6Q7TC26.c1279
theorem hok1279 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨388, (some 388), 1, none⟩, ⟨20, none, 1, none⟩] hc1279 = true := base_okH LibAOmega6Q7TC26.ok1279

def hc1281 : HCert := HCert.base LibAOmega6Q7TC26.c1281
theorem hok1281 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨389, (some 395), 1, none⟩, ⟨20, none, 1, none⟩] hc1281 = true := base_okH LibAOmega6Q7TC26.ok1281

def hc1283 : HCert := HCert.base LibAOmega6Q7TC26.c1283
theorem hok1283 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨396, (some 396), 1, none⟩, ⟨20, none, 1, none⟩] hc1283 = true := base_okH LibAOmega6Q7TC26.ok1283

def hc1285 : HCert := HCert.base LibAOmega6Q7TC26.c1285
theorem hok1285 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨397, (some 399), 1, none⟩, ⟨20, none, 1, none⟩] hc1285 = true := base_okH LibAOmega6Q7TC26.ok1285

def hc1287 : HCert := HCert.base LibAOmega6Q7TC26.c1287
theorem hok1287 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨400, (some 400), 1, none⟩, ⟨20, none, 1, none⟩] hc1287 = true := base_okH LibAOmega6Q7TC26.ok1287

def hc1289 : HCert := HCert.base LibAOmega6Q7TC26.c1289
theorem hok1289 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨401, (some 407), 1, none⟩, ⟨20, none, 1, none⟩] hc1289 = true := base_okH LibAOmega6Q7TC26.ok1289

def hc1291 : HCert := HCert.base LibAOmega6Q7TC26.c1291
theorem hok1291 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨408, (some 408), 1, none⟩, ⟨20, none, 1, none⟩] hc1291 = true := base_okH LibAOmega6Q7TC26.ok1291

def hc1293 : HCert := HCert.base LibAOmega6Q7TC26.c1293
theorem hok1293 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨409, (some 417), 1, none⟩, ⟨20, none, 1, none⟩] hc1293 = true := base_okH LibAOmega6Q7TC26.ok1293

def hc1298 : HCert := HCert.base LibAOmega6Q7TC26.c1298
theorem hok1298 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨419, (some 419), 1, none⟩, ⟨20, none, 1, none⟩] hc1298 = true := base_okH LibAOmega6Q7TC26.ok1298

def hc1303 : HCert := HCert.base LibAOmega6Q7TC26.c1303
theorem hok1303 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨421, (some 429), 1, none⟩, ⟨20, none, 1, none⟩] hc1303 = true := base_okH LibAOmega6Q7TC26.ok1303

def hc1307 : HCert := HCert.base LibAOmega6Q7TC26.c1307
theorem hok1307 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨430, (some 430), 1, none⟩, ⟨431, (some 431), 1, none⟩] hc1307 = true := base_okH LibAOmega6Q7TC26.ok1307

def hc1309 : HCert := HCert.base LibAOmega6Q7TC26.c1309
theorem hok1309 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨430, (some 430), 1, none⟩, ⟨432, none, 1, none⟩] hc1309 = true := base_okH LibAOmega6Q7TC26.ok1309

def hc1311 : HCert := HCert.base LibAOmega6Q7TC26.c1311
theorem hok1311 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, (some 1)⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨430, (some 430), 1, none⟩, ⟨432, none, 1, none⟩] hc1311 = true := base_okH LibAOmega6Q7TC26.ok1311

def hc1313 : HCert := HCert.base LibAOmega6Q7TC26.c1313
theorem hok1313 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, (some 1)⟩, ⟨430, (some 430), 1, none⟩, ⟨432, none, 1, none⟩] hc1313 = true := base_okH LibAOmega6Q7TC26.ok1313

def hc1315 : HCert := HCert.base LibAOmega6Q7TC26.c1315
theorem hok1315 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 1, (some 1)⟩, ⟨432, none, 1, none⟩] hc1315 = true := base_okH LibAOmega6Q7TC26.ok1315

def hc1317 : HCert := HCert.base LibAOmega6Q7TC26.c1317
theorem hok1317 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] hc1317 = true := base_okH LibAOmega6Q7TC26.ok1317

def hc1319 : HCert := HCert.base LibAOmega6Q7TC26.c1319
theorem hok1319 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] hc1319 = true := base_okH LibAOmega6Q7TC26.ok1319

def hc1321 : HCert := HCert.base LibAOmega6Q7TC26.c1321
theorem hok1321 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] hc1321 = true := base_okH LibAOmega6Q7TC26.ok1321

def hc1324 : HCert := HCert.base LibAOmega6Q7TC26.c1324
theorem hok1324 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] hc1324 = true := base_okH LibAOmega6Q7TC26.ok1324

def hc1326 : HCert := HCert.base LibAOmega6Q7TC26.c1326
theorem hok1326 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 3, (some 3)⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] hc1326 = true := base_okH LibAOmega6Q7TC26.ok1326

def hc1328 : HCert := HCert.base LibAOmega6Q7TC26.c1328
theorem hok1328 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 2, (some 2)⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] hc1328 = true := base_okH LibAOmega6Q7TC26.ok1328

def hc1330 : HCert := HCert.base LibAOmega6Q7TC26.c1330
theorem hok1330 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 3, (some 3)⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] hc1330 = true := base_okH LibAOmega6Q7TC26.ok1330

def hc1332 : HCert := HCert.base LibAOmega6Q7TC26.c1332
theorem hok1332 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨430, (some 430), 2, (some 2)⟩, ⟨432, none, 1, none⟩] hc1332 = true := base_okH LibAOmega6Q7TC26.ok1332

def hc1334 : HCert := HCert.base LibAOmega6Q7TC26.c1334
theorem hok1334 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨430, (some 430), 3, (some 3)⟩, ⟨432, none, 1, none⟩] hc1334 = true := base_okH LibAOmega6Q7TC26.ok1334

def hc1336 : HCert := HCert.base LibAOmega6Q7TC26.c1336
theorem hok1336 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨430, (some 430), 4, none⟩, ⟨432, none, 1, none⟩] hc1336 = true := base_okH LibAOmega6Q7TC26.ok1336

def hc1338 : HCert := HCert.base LibAOmega6Q7TC26.c1338
theorem hok1338 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨430, (some 430), 4, none⟩, ⟨432, none, 1, none⟩] hc1338 = true := base_okH LibAOmega6Q7TC26.ok1338

def hc1340 : HCert := HCert.base LibAOmega6Q7TC26.c1340
theorem hok1340 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, (some 4)⟩, ⟨18, (some 18), 4, none⟩, ⟨430, (some 430), 4, none⟩, ⟨432, none, 1, none⟩] hc1340 = true := base_okH LibAOmega6Q7TC26.ok1340

def hc1342 : HCert := HCert.base LibAOmega6Q7TC26.c1342
theorem hok1342 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 4, (some 4)⟩, ⟨430, (some 430), 4, none⟩, ⟨432, none, 1, none⟩] hc1342 = true := base_okH LibAOmega6Q7TC26.ok1342

def hc1344 : HCert := HCert.base LibAOmega6Q7TC26.c1344
theorem hok1344 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 5, (some 5)⟩, ⟨430, (some 430), 4, none⟩, ⟨432, none, 1, none⟩] hc1344 = true := base_okH LibAOmega6Q7TC26.ok1344

def hc1346 : HCert := HCert.base LibAOmega6Q7TC26.c1346
theorem hok1346 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 4, (some 4)⟩, ⟨432, none, 1, none⟩] hc1346 = true := base_okH LibAOmega6Q7TC26.ok1346

def hc1348 : HCert := HCert.base LibAOmega6Q7TC26.c1348
theorem hok1348 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 5, (some 5)⟩, ⟨432, none, 1, none⟩] hc1348 = true := base_okH LibAOmega6Q7TC26.ok1348

def hc1350 : HCert := HCert.base LibAOmega6Q7TC26.c1350
theorem hok1350 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, (some 5)⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] hc1350 = true := base_okH LibAOmega6Q7TC26.ok1350

def hc1352 : HCert := HCert.base LibAOmega6Q7TC26.c1352
theorem hok1352 : checkH holes [⟨2, (some 2), 6, (some 6)⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] hc1352 = true := base_okH LibAOmega6Q7TC26.ok1352

def hc1354 : HCert := HCert.base LibAOmega6Q7TC26.c1354
theorem hok1354 : checkH holes [⟨2, (some 2), 7, (some 7)⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] hc1354 = true := base_okH LibAOmega6Q7TC26.ok1354

def hc1356 : HCert := HCert.base LibAOmega6Q7TC26.c1356
theorem hok1356 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, (some 6)⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] hc1356 = true := base_okH LibAOmega6Q7TC26.ok1356

def hc1358 : HCert := HCert.base LibAOmega6Q7TC26.c1358
theorem hok1358 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 7, (some 7)⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] hc1358 = true := base_okH LibAOmega6Q7TC26.ok1358

def hc1360 : HCert := HCert.base LibAOmega6Q7TC26.c1360
theorem hok1360 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 6, (some 6)⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] hc1360 = true := base_okH LibAOmega6Q7TC26.ok1360

def hc1362 : HCert := HCert.base LibAOmega6Q7TC26.c1362
theorem hok1362 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 7, (some 7)⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] hc1362 = true := base_okH LibAOmega6Q7TC26.ok1362

def hc1364 : HCert := HCert.base LibAOmega6Q7TC26.c1364
theorem hok1364 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 6, (some 6)⟩, ⟨432, none, 1, none⟩] hc1364 = true := base_okH LibAOmega6Q7TC26.ok1364

def hc1366 : HCert := HCert.base LibAOmega6Q7TC26.c1366
theorem hok1366 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 7, (some 7)⟩, ⟨432, none, 1, none⟩] hc1366 = true := base_okH LibAOmega6Q7TC26.ok1366

def hc1368 : HCert := HCert.base LibAOmega6Q7TC26.c1368
theorem hok1368 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨432, (some 865), 1, none⟩] hc1368 = true := base_okH LibAOmega6Q7TC26.ok1368

def hc1370 : HCert := HCert.base LibAOmega6Q7TC26.c1370
theorem hok1370 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨866, (some 875), 1, none⟩] hc1370 = true := base_okH LibAOmega6Q7TC26.ok1370

def hc1372 : HCert := HCert.base LibAOmega6Q7TC26.c1372
theorem hok1372 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨876, (some 1753), 1, none⟩] hc1372 = true := base_okH LibAOmega6Q7TC26.ok1372

def hc1374 : HCert := HCert.base LibAOmega6Q7TC26.c1374
theorem hok1374 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨1754, (some 1757), 1, none⟩] hc1374 = true := base_okH LibAOmega6Q7TC26.ok1374

def hc1376 : HCert := HCert.base LibAOmega6Q7TC26.c1376
theorem hok1376 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨1758, (some 3517), 1, none⟩] hc1376 = true := base_okH LibAOmega6Q7TC26.ok1376

def hc1378 : HCert := HCert.base LibAOmega6Q7TC26.c1378
theorem hok1378 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨3518, (some 3525), 1, none⟩] hc1378 = true := base_okH LibAOmega6Q7TC26.ok1378

def hc1380 : HCert := HCert.base LibAOmega6Q7TC26.c1380
theorem hok1380 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨3526, (some 7053), 1, none⟩] hc1380 = true := base_okH LibAOmega6Q7TC26.ok1380

def hc1382 : HCert := HCert.base LibAOmega6Q7TC26.c1382
theorem hok1382 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨7054, (some 7055), 1, none⟩] hc1382 = true := base_okH LibAOmega6Q7TC26.ok1382

def hc1384 : HCert := HCert.base LibAOmega6Q7TC26.c1384
theorem hok1384 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨7056, (some 14113), 1, none⟩] hc1384 = true := base_okH LibAOmega6Q7TC26.ok1384

def hc1386 : HCert := HCert.base LibAOmega6Q7TC26.c1386
theorem hok1386 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨14114, (some 14141), 1, none⟩] hc1386 = true := base_okH LibAOmega6Q7TC26.ok1386

def hc1390 : HCert := HCert.base LibAOmega6Q7TC26.c1390
theorem hok1390 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨14142, (some 21212), 1, none⟩] hc1390 = true := base_okH LibAOmega6Q7TC26.ok1390

def hc1391 : HCert := HCert.base LibAOmega6Q7TC27.c1391
theorem hok1391 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨21213, (some 28282), 1, none⟩] hc1391 = true := base_okH LibAOmega6Q7TC27.ok1391

def hc1392 : HCert := HCert.base LibAOmega6Q7TC27.c1392
theorem hok1392 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨28283, (some 28285), 1, none⟩] hc1392 = true := base_okH LibAOmega6Q7TC27.ok1392

def hc1394 : HCert := HCert.base LibAOmega6Q7TC27.c1394
theorem hok1394 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨28286, (some 28287), 1, none⟩] hc1394 = true := base_okH LibAOmega6Q7TC27.ok1394

def hc1400 : HCert := HCert.base LibAOmega6Q7TC28.c1400
theorem hok1400 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨28288, (some 35348), 1, none⟩] hc1400 = true := base_okH LibAOmega6Q7TC28.ok1400

def hc1401 : HCert := HCert.base LibAOmega6Q7TC29.c1401
theorem hok1401 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨35349, (some 42408), 1, none⟩] hc1401 = true := base_okH LibAOmega6Q7TC29.ok1401

def hc1402 : HCert := HCert.base LibAOmega6Q7TC29.c1402
theorem hok1402 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨42409, (some 42428), 1, none⟩] hc1402 = true := base_okH LibAOmega6Q7TC29.ok1402

def hc1404 : HCert := HCert.base LibAOmega6Q7TC29.c1404
theorem hok1404 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨42429, (some 42431), 1, none⟩] hc1404 = true := base_okH LibAOmega6Q7TC29.ok1404

def hc1408 : HCert := HCert.base LibAOmega6Q7TC30.c1408
theorem hok1408 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨42432, (some 45965), 1, none⟩] hc1408 = true := base_okH LibAOmega6Q7TC30.ok1408

def hc1409 : HCert := HCert.base LibAOmega6Q7TC31.c1409
theorem hok1409 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨45966, (some 49498), 1, none⟩] hc1409 = true := base_okH LibAOmega6Q7TC31.ok1409

def hc1410 : HCert := HCert.base LibAOmega6Q7TC31.c1410
theorem hok1410 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨49499, (some 49500), 1, none⟩] hc1410 = true := base_okH LibAOmega6Q7TC31.ok1410

def hc1412 : HCert := HCert.base LibAOmega6Q7TC31.c1412
theorem hok1412 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨49501, (some 49521), 1, none⟩] hc1412 = true := base_okH LibAOmega6Q7TC31.ok1412

def hc1414 : HCert := HCert.base LibAOmega6Q7TC32.c1414
theorem hok1414 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨49522, (some 53045), 1, none⟩] hc1414 = true := base_okH LibAOmega6Q7TC32.ok1414

def hc1415 : HCert := HCert.base LibAOmega6Q7TC33.c1415
theorem hok1415 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨53046, (some 56568), 1, none⟩] hc1415 = true := base_okH LibAOmega6Q7TC33.ok1415

def hc1416 : HCert := HCert.base LibAOmega6Q7TC33.c1416
theorem hok1416 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨56569, (some 56577), 1, none⟩] hc1416 = true := base_okH LibAOmega6Q7TC33.ok1416

def hc1417 : HCert := HCert.base LibAOmega6Q7TC33.c1417
theorem hok1417 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨56578, none, 1, none⟩] hc1417 = true := base_okH LibAOmega6Q7TC33.ok1417

def hc1418 : HCert := HCert.base LibAOmega6Q7TC33.c1418
theorem hok1418 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] hc1418 = true := base_okH LibAOmega6Q7TC33.ok1418

def hc1420 : HCert := HCert.base LibAOmega6Q7TC33.c1420
theorem hok1420 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨431, (some 431), 1, none⟩, ⟨20, none, 1, none⟩] hc1420 = true := base_okH LibAOmega6Q7TC33.ok1420

def hc1424 : HCert := HCert.base LibAOmega6Q7TC33.c1424
theorem hok1424 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨433, (some 437), 1, none⟩] hc1424 = true := base_okH LibAOmega6Q7TC33.ok1424

def hc1426 : HCert := HCert.base LibAOmega6Q7TC33.c1426
theorem hok1426 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨438, none, 1, none⟩] hc1426 = true := base_okH LibAOmega6Q7TC33.ok1426

def hc1428 : HCert := HCert.base LibAOmega6Q7TC33.c1428
theorem hok1428 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, (some 1)⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨438, none, 1, none⟩] hc1428 = true := base_okH LibAOmega6Q7TC33.ok1428

def hc1430 : HCert := HCert.base LibAOmega6Q7TC33.c1430
theorem hok1430 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, (some 1)⟩, ⟨432, (some 432), 1, none⟩, ⟨438, none, 1, none⟩] hc1430 = true := base_okH LibAOmega6Q7TC33.ok1430

def hc1432 : HCert := HCert.base LibAOmega6Q7TC33.c1432
theorem hok1432 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 1, none⟩, ⟨438, none, 1, none⟩] hc1432 = true := base_okH LibAOmega6Q7TC33.ok1432

def hc1434 : HCert := HCert.base LibAOmega6Q7TC33.c1434
theorem hok1434 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 1, (some 1)⟩, ⟨438, none, 1, none⟩] hc1434 = true := base_okH LibAOmega6Q7TC33.ok1434

def hc1436 : HCert := HCert.base LibAOmega6Q7TC33.c1436
theorem hok1436 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] hc1436 = true := base_okH LibAOmega6Q7TC33.ok1436

def hc1438 : HCert := HCert.base LibAOmega6Q7TC33.c1438
theorem hok1438 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] hc1438 = true := base_okH LibAOmega6Q7TC33.ok1438

def hc1441 : HCert := HCert.base LibAOmega6Q7TC33.c1441
theorem hok1441 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] hc1441 = true := base_okH LibAOmega6Q7TC33.ok1441

def hc1443 : HCert := HCert.base LibAOmega6Q7TC33.c1443
theorem hok1443 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 3, (some 3)⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] hc1443 = true := base_okH LibAOmega6Q7TC33.ok1443

def hc1445 : HCert := HCert.base LibAOmega6Q7TC33.c1445
theorem hok1445 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 2, (some 2)⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] hc1445 = true := base_okH LibAOmega6Q7TC33.ok1445

def hc1447 : HCert := HCert.base LibAOmega6Q7TC33.c1447
theorem hok1447 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 3, (some 3)⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] hc1447 = true := base_okH LibAOmega6Q7TC33.ok1447

def hc1449 : HCert := HCert.base LibAOmega6Q7TC33.c1449
theorem hok1449 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨432, (some 432), 2, (some 2)⟩, ⟨438, none, 1, none⟩] hc1449 = true := base_okH LibAOmega6Q7TC33.ok1449

def hc1451 : HCert := HCert.base LibAOmega6Q7TC33.c1451
theorem hok1451 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨432, (some 432), 3, (some 3)⟩, ⟨438, none, 1, none⟩] hc1451 = true := base_okH LibAOmega6Q7TC33.ok1451

def hc1453 : HCert := HCert.base LibAOmega6Q7TC33.c1453
theorem hok1453 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨432, (some 432), 4, none⟩, ⟨438, none, 1, none⟩] hc1453 = true := base_okH LibAOmega6Q7TC33.ok1453

def hc1455 : HCert := HCert.base LibAOmega6Q7TC33.c1455
theorem hok1455 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨432, (some 432), 4, none⟩, ⟨438, none, 1, none⟩] hc1455 = true := base_okH LibAOmega6Q7TC33.ok1455

def hc1457 : HCert := HCert.base LibAOmega6Q7TC33.c1457
theorem hok1457 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, (some 4)⟩, ⟨18, (some 18), 4, none⟩, ⟨432, (some 432), 4, none⟩, ⟨438, none, 1, none⟩] hc1457 = true := base_okH LibAOmega6Q7TC33.ok1457

def hc1459 : HCert := HCert.base LibAOmega6Q7TC33.c1459
theorem hok1459 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 4, (some 4)⟩, ⟨432, (some 432), 4, none⟩, ⟨438, none, 1, none⟩] hc1459 = true := base_okH LibAOmega6Q7TC33.ok1459

def hc1461 : HCert := HCert.base LibAOmega6Q7TC33.c1461
theorem hok1461 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 5, (some 5)⟩, ⟨432, (some 432), 4, none⟩, ⟨438, none, 1, none⟩] hc1461 = true := base_okH LibAOmega6Q7TC33.ok1461

def hc1463 : HCert := HCert.base LibAOmega6Q7TC33.c1463
theorem hok1463 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 4, (some 4)⟩, ⟨438, none, 1, none⟩] hc1463 = true := base_okH LibAOmega6Q7TC33.ok1463

def hc1465 : HCert := HCert.base LibAOmega6Q7TC33.c1465
theorem hok1465 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, (some 5)⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 5, none⟩, ⟨438, none, 1, none⟩] hc1465 = true := base_okH LibAOmega6Q7TC33.ok1465

def hc1467 : HCert := HCert.base LibAOmega6Q7TC33.c1467
theorem hok1467 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 5, (some 5)⟩, ⟨438, none, 1, none⟩] hc1467 = true := base_okH LibAOmega6Q7TC33.ok1467

def hc1469 : HCert := HCert.base LibAOmega6Q7TC33.c1469
theorem hok1469 : checkH holes [⟨2, (some 2), 6, (some 6)⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 6, none⟩, ⟨438, none, 1, none⟩] hc1469 = true := base_okH LibAOmega6Q7TC33.ok1469

def hc1471 : HCert := HCert.base LibAOmega6Q7TC33.c1471
theorem hok1471 : checkH holes [⟨2, (some 2), 7, (some 7)⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 6, none⟩, ⟨438, none, 1, none⟩] hc1471 = true := base_okH LibAOmega6Q7TC33.ok1471

def hc1473 : HCert := HCert.base LibAOmega6Q7TC33.c1473
theorem hok1473 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, (some 6)⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 6, none⟩, ⟨438, none, 1, none⟩] hc1473 = true := base_okH LibAOmega6Q7TC33.ok1473

def hc1475 : HCert := HCert.base LibAOmega6Q7TC33.c1475
theorem hok1475 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 7, (some 7)⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 6, none⟩, ⟨438, none, 1, none⟩] hc1475 = true := base_okH LibAOmega6Q7TC33.ok1475

def hc1477 : HCert := HCert.base LibAOmega6Q7TC33.c1477
theorem hok1477 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 6, (some 6)⟩, ⟨432, (some 432), 6, none⟩, ⟨438, none, 1, none⟩] hc1477 = true := base_okH LibAOmega6Q7TC33.ok1477

def hc1479 : HCert := HCert.base LibAOmega6Q7TC33.c1479
theorem hok1479 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 7, (some 7)⟩, ⟨432, (some 432), 6, none⟩, ⟨438, none, 1, none⟩] hc1479 = true := base_okH LibAOmega6Q7TC33.ok1479

def hc1481 : HCert := HCert.base LibAOmega6Q7TC33.c1481
theorem hok1481 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 6, (some 6)⟩, ⟨438, none, 1, none⟩] hc1481 = true := base_okH LibAOmega6Q7TC33.ok1481

def hc1483 : HCert := HCert.base LibAOmega6Q7TC33.c1483
theorem hok1483 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 7, (some 7)⟩, ⟨438, none, 1, none⟩] hc1483 = true := base_okH LibAOmega6Q7TC33.ok1483

def hc1485 : HCert := HCert.base LibAOmega6Q7TC33.c1485
theorem hok1485 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨438, (some 877), 1, none⟩] hc1485 = true := base_okH LibAOmega6Q7TC33.ok1485

def hc1487 : HCert := HCert.base LibAOmega6Q7TC33.c1487
theorem hok1487 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨878, (some 879), 1, none⟩] hc1487 = true := base_okH LibAOmega6Q7TC33.ok1487

def hc1489 : HCert := HCert.base LibAOmega6Q7TC33.c1489
theorem hok1489 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨880, (some 1761), 1, none⟩] hc1489 = true := base_okH LibAOmega6Q7TC33.ok1489

def hc1491 : HCert := HCert.base LibAOmega6Q7TC33.c1491
theorem hok1491 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨1762, (some 1775), 1, none⟩] hc1491 = true := base_okH LibAOmega6Q7TC33.ok1491

def hc1493 : HCert := HCert.base LibAOmega6Q7TC33.c1493
theorem hok1493 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨1776, (some 3553), 1, none⟩] hc1493 = true := base_okH LibAOmega6Q7TC33.ok1493

def hc1495 : HCert := HCert.base LibAOmega6Q7TC33.c1495
theorem hok1495 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨3554, (some 3555), 1, none⟩] hc1495 = true := base_okH LibAOmega6Q7TC33.ok1495

def hc1497 : HCert := HCert.base LibAOmega6Q7TC33.c1497
theorem hok1497 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨3556, (some 7113), 1, none⟩] hc1497 = true := base_okH LibAOmega6Q7TC33.ok1497

def hc1499 : HCert := HCert.base LibAOmega6Q7TC33.c1499
theorem hok1499 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨7114, (some 7119), 1, none⟩] hc1499 = true := base_okH LibAOmega6Q7TC33.ok1499

def hc1501 : HCert := HCert.base LibAOmega6Q7TC33.c1501
theorem hok1501 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨7120, (some 14241), 1, none⟩] hc1501 = true := base_okH LibAOmega6Q7TC33.ok1501

def hc1505 : HCert := HCert.base LibAOmega6Q7TC34.c1505
theorem hok1505 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨14242, (some 21359), 1, none⟩] hc1505 = true := base_okH LibAOmega6Q7TC34.ok1505

def hc1506 : HCert := HCert.base LibAOmega6Q7TC35.c1506
theorem hok1506 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨21360, (some 28476), 1, none⟩] hc1506 = true := base_okH LibAOmega6Q7TC35.ok1506

def hc1507 : HCert := HCert.base LibAOmega6Q7TC35.c1507
theorem hok1507 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨28477, (some 28485), 1, none⟩] hc1507 = true := base_okH LibAOmega6Q7TC35.ok1507

def hc1509 : HCert := HCert.base LibAOmega6Q7TC35.c1509
theorem hok1509 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨28486, (some 28491), 1, none⟩] hc1509 = true := base_okH LibAOmega6Q7TC35.ok1509

def hc1517 : HCert := HCert.base LibAOmega6Q7TC36.c1517
theorem hok1517 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨28492, (some 32047), 1, none⟩] hc1517 = true := base_okH LibAOmega6Q7TC36.ok1517

def hc1518 : HCert := HCert.base LibAOmega6Q7TC37.c1518
theorem hok1518 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨32048, (some 35602), 1, none⟩] hc1518 = true := base_okH LibAOmega6Q7TC37.ok1518

def hc1519 : HCert := HCert.base LibAOmega6Q7TC37.c1519
theorem hok1519 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨35603, (some 35614), 1, none⟩] hc1519 = true := base_okH LibAOmega6Q7TC37.ok1519

def hc1520 : HCert := HCert.base LibAOmega6Q7TC37.c1520
theorem hok1520 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨35615, (some 42736), 1, none⟩] hc1520 = true := base_okH LibAOmega6Q7TC37.ok1520

def hc1521 : HCert := HCert.base LibAOmega6Q7TC37.c1521
theorem hok1521 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨42737, (some 42737), 1, none⟩] hc1521 = true := base_okH LibAOmega6Q7TC37.ok1521

def hc1522 : HCert := HCert.base LibAOmega6Q7TC37.c1522
theorem hok1522 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨42738, (some 56982), 1, none⟩] hc1522 = true := base_okH LibAOmega6Q7TC37.ok1522

def hc1523 : HCert := HCert.base LibAOmega6Q7TC37.c1523
theorem hok1523 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨56983, (some 56985), 1, none⟩] hc1523 = true := base_okH LibAOmega6Q7TC37.ok1523

def hc1524 : HCert := HCert.base LibAOmega6Q7TC37.c1524
theorem hok1524 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨56986, none, 1, none⟩] hc1524 = true := base_okH LibAOmega6Q7TC37.ok1524

def hc1525 : HCert := HCert.base LibAOmega6Q7TC37.c1525
theorem hok1525 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] hc1525 = true := base_okH LibAOmega6Q7TC37.ok1525

def hc1527 : HCert := HCert.base LibAOmega6Q7TC37.c1527
theorem hok1527 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨433, (some 437), 1, none⟩, ⟨20, none, 1, none⟩] hc1527 = true := base_okH LibAOmega6Q7TC37.ok1527

def hc1531 : HCert := HCert.base LibAOmega6Q7TC37.c1531
theorem hok1531 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨439, (some 441), 1, none⟩] hc1531 = true := base_okH LibAOmega6Q7TC37.ok1531

def hc1533 : HCert := HCert.base LibAOmega6Q7TC37.c1533
theorem hok1533 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨442, none, 1, none⟩] hc1533 = true := base_okH LibAOmega6Q7TC37.ok1533

def hc1535 : HCert := HCert.base LibAOmega6Q7TC37.c1535
theorem hok1535 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, (some 1)⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨442, none, 1, none⟩] hc1535 = true := base_okH LibAOmega6Q7TC37.ok1535

def hc1537 : HCert := HCert.base LibAOmega6Q7TC37.c1537
theorem hok1537 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, (some 1)⟩, ⟨438, (some 438), 1, none⟩, ⟨442, none, 1, none⟩] hc1537 = true := base_okH LibAOmega6Q7TC37.ok1537

def hc1539 : HCert := HCert.base LibAOmega6Q7TC37.c1539
theorem hok1539 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 1, (some 1)⟩, ⟨442, none, 1, none⟩] hc1539 = true := base_okH LibAOmega6Q7TC37.ok1539

def hc1541 : HCert := HCert.base LibAOmega6Q7TC37.c1541
theorem hok1541 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] hc1541 = true := base_okH LibAOmega6Q7TC37.ok1541

def hc1543 : HCert := HCert.base LibAOmega6Q7TC37.c1543
theorem hok1543 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] hc1543 = true := base_okH LibAOmega6Q7TC37.ok1543

def hc1545 : HCert := HCert.base LibAOmega6Q7TC37.c1545
theorem hok1545 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] hc1545 = true := base_okH LibAOmega6Q7TC37.ok1545

def hc1548 : HCert := HCert.base LibAOmega6Q7TC37.c1548
theorem hok1548 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] hc1548 = true := base_okH LibAOmega6Q7TC37.ok1548

def hc1550 : HCert := HCert.base LibAOmega6Q7TC37.c1550
theorem hok1550 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 3, (some 3)⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] hc1550 = true := base_okH LibAOmega6Q7TC37.ok1550

def hc1552 : HCert := HCert.base LibAOmega6Q7TC37.c1552
theorem hok1552 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 2, (some 2)⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] hc1552 = true := base_okH LibAOmega6Q7TC37.ok1552

def hc1554 : HCert := HCert.base LibAOmega6Q7TC37.c1554
theorem hok1554 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 3, (some 3)⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] hc1554 = true := base_okH LibAOmega6Q7TC37.ok1554

def hc1556 : HCert := HCert.base LibAOmega6Q7TC37.c1556
theorem hok1556 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨438, (some 438), 2, (some 2)⟩, ⟨442, none, 1, none⟩] hc1556 = true := base_okH LibAOmega6Q7TC37.ok1556

def hc1558 : HCert := HCert.base LibAOmega6Q7TC37.c1558
theorem hok1558 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨438, (some 438), 3, (some 3)⟩, ⟨442, none, 1, none⟩] hc1558 = true := base_okH LibAOmega6Q7TC37.ok1558

def hc1560 : HCert := HCert.base LibAOmega6Q7TC37.c1560
theorem hok1560 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨438, (some 438), 4, none⟩, ⟨442, none, 1, none⟩] hc1560 = true := base_okH LibAOmega6Q7TC37.ok1560

def hc1562 : HCert := HCert.base LibAOmega6Q7TC37.c1562
theorem hok1562 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨438, (some 438), 4, none⟩, ⟨442, none, 1, none⟩] hc1562 = true := base_okH LibAOmega6Q7TC37.ok1562

def hc1564 : HCert := HCert.base LibAOmega6Q7TC37.c1564
theorem hok1564 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, (some 4)⟩, ⟨18, (some 18), 4, none⟩, ⟨438, (some 438), 4, none⟩, ⟨442, none, 1, none⟩] hc1564 = true := base_okH LibAOmega6Q7TC37.ok1564

def hc1566 : HCert := HCert.base LibAOmega6Q7TC37.c1566
theorem hok1566 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 4, (some 4)⟩, ⟨438, (some 438), 4, none⟩, ⟨442, none, 1, none⟩] hc1566 = true := base_okH LibAOmega6Q7TC37.ok1566

def hc1568 : HCert := HCert.base LibAOmega6Q7TC37.c1568
theorem hok1568 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 5, (some 5)⟩, ⟨438, (some 438), 4, none⟩, ⟨442, none, 1, none⟩] hc1568 = true := base_okH LibAOmega6Q7TC37.ok1568

def hc1570 : HCert := HCert.base LibAOmega6Q7TC38.c1570
theorem hok1570 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 4, (some 4)⟩, ⟨442, none, 1, none⟩] hc1570 = true := base_okH LibAOmega6Q7TC38.ok1570

def hc1572 : HCert := HCert.base LibAOmega6Q7TC38.c1572
theorem hok1572 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 5, (some 5)⟩, ⟨442, none, 1, none⟩] hc1572 = true := base_okH LibAOmega6Q7TC38.ok1572

def hc1574 : HCert := HCert.base LibAOmega6Q7TC38.c1574
theorem hok1574 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, (some 5)⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] hc1574 = true := base_okH LibAOmega6Q7TC38.ok1574

def hc1576 : HCert := HCert.base LibAOmega6Q7TC38.c1576
theorem hok1576 : checkH holes [⟨2, (some 2), 6, (some 6)⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] hc1576 = true := base_okH LibAOmega6Q7TC38.ok1576

def hc1578 : HCert := HCert.base LibAOmega6Q7TC38.c1578
theorem hok1578 : checkH holes [⟨2, (some 2), 7, (some 7)⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] hc1578 = true := base_okH LibAOmega6Q7TC38.ok1578

def hc1580 : HCert := HCert.base LibAOmega6Q7TC38.c1580
theorem hok1580 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, (some 6)⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] hc1580 = true := base_okH LibAOmega6Q7TC38.ok1580

def hc1582 : HCert := HCert.base LibAOmega6Q7TC38.c1582
theorem hok1582 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 7, (some 7)⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] hc1582 = true := base_okH LibAOmega6Q7TC38.ok1582

def hc1584 : HCert := HCert.base LibAOmega6Q7TC38.c1584
theorem hok1584 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 6, (some 6)⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] hc1584 = true := base_okH LibAOmega6Q7TC38.ok1584

def hc1586 : HCert := HCert.base LibAOmega6Q7TC38.c1586
theorem hok1586 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 7, (some 7)⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] hc1586 = true := base_okH LibAOmega6Q7TC38.ok1586

def hc1588 : HCert := HCert.base LibAOmega6Q7TC38.c1588
theorem hok1588 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 6, (some 6)⟩, ⟨442, none, 1, none⟩] hc1588 = true := base_okH LibAOmega6Q7TC38.ok1588

def hc1590 : HCert := HCert.base LibAOmega6Q7TC38.c1590
theorem hok1590 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 7, (some 7)⟩, ⟨442, none, 1, none⟩] hc1590 = true := base_okH LibAOmega6Q7TC38.ok1590

def hc1592 : HCert := HCert.base LibAOmega6Q7TC38.c1592
theorem hok1592 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨442, (some 885), 1, none⟩] hc1592 = true := base_okH LibAOmega6Q7TC38.ok1592

def hc1594 : HCert := HCert.base LibAOmega6Q7TC38.c1594
theorem hok1594 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨886, (some 1773), 1, none⟩] hc1594 = true := base_okH LibAOmega6Q7TC38.ok1594

def hc1596 : HCert := HCert.base LibAOmega6Q7TC38.c1596
theorem hok1596 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨1774, (some 1775), 1, none⟩] hc1596 = true := base_okH LibAOmega6Q7TC38.ok1596

def hc1598 : HCert := HCert.base LibAOmega6Q7TC39.c1598
theorem hok1598 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨1776, (some 3553), 1, none⟩] hc1598 = true := base_okH LibAOmega6Q7TC39.ok1598

def hc1600 : HCert := HCert.base LibAOmega6Q7TC39.c1600
theorem hok1600 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨3554, (some 3555), 1, none⟩] hc1600 = true := base_okH LibAOmega6Q7TC39.ok1600

def hc1602 : HCert := HCert.base LibAOmega6Q7TC39.c1602
theorem hok1602 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨3556, (some 7113), 1, none⟩] hc1602 = true := base_okH LibAOmega6Q7TC39.ok1602

def hc1604 : HCert := HCert.base LibAOmega6Q7TC39.c1604
theorem hok1604 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨7114, (some 7119), 1, none⟩] hc1604 = true := base_okH LibAOmega6Q7TC39.ok1604

def hc1606 : HCert := HCert.base LibAOmega6Q7TC39.c1606
theorem hok1606 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨7120, (some 14241), 1, none⟩] hc1606 = true := base_okH LibAOmega6Q7TC39.ok1606

def hc1607 : HCert := HCert.base LibAOmega6Q7TC40.c1607
theorem hok1607 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨14242, none, 1, none⟩] hc1607 = true := base_okH LibAOmega6Q7TC40.ok1607

def hc1608 : HCert := HCert.base LibAOmega6Q7TC40.c1608
theorem hok1608 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] hc1608 = true := base_okH LibAOmega6Q7TC40.ok1608

def hc1610 : HCert := HCert.base LibAOmega6Q7TC40.c1610
theorem hok1610 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨439, (some 441), 1, none⟩, ⟨20, none, 1, none⟩] hc1610 = true := base_okH LibAOmega6Q7TC40.ok1610

def hc1614 : HCert := HCert.base LibAOmega6Q7TC40.c1614
theorem hok1614 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨443, (some 447), 1, none⟩] hc1614 = true := base_okH LibAOmega6Q7TC40.ok1614

def hc1616 : HCert := HCert.base LibAOmega6Q7TC40.c1616
theorem hok1616 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨448, none, 1, none⟩] hc1616 = true := base_okH LibAOmega6Q7TC40.ok1616

def hc1618 : HCert := HCert.base LibAOmega6Q7TC40.c1618
theorem hok1618 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, (some 1)⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨448, none, 1, none⟩] hc1618 = true := base_okH LibAOmega6Q7TC40.ok1618

def hc1620 : HCert := HCert.base LibAOmega6Q7TC40.c1620
theorem hok1620 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, (some 1)⟩, ⟨442, (some 442), 1, none⟩, ⟨448, none, 1, none⟩] hc1620 = true := base_okH LibAOmega6Q7TC40.ok1620

def hc1622 : HCert := HCert.base LibAOmega6Q7TC40.c1622
theorem hok1622 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 1, (some 1)⟩, ⟨448, none, 1, none⟩] hc1622 = true := base_okH LibAOmega6Q7TC40.ok1622

def hc1624 : HCert := HCert.base LibAOmega6Q7TC40.c1624
theorem hok1624 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] hc1624 = true := base_okH LibAOmega6Q7TC40.ok1624

def hc1626 : HCert := HCert.base LibAOmega6Q7TC40.c1626
theorem hok1626 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] hc1626 = true := base_okH LibAOmega6Q7TC40.ok1626

def hc1628 : HCert := HCert.base LibAOmega6Q7TC40.c1628
theorem hok1628 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] hc1628 = true := base_okH LibAOmega6Q7TC40.ok1628

def hc1631 : HCert := HCert.base LibAOmega6Q7TC40.c1631
theorem hok1631 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 2, (some 2)⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] hc1631 = true := base_okH LibAOmega6Q7TC40.ok1631

def hc1633 : HCert := HCert.base LibAOmega6Q7TC40.c1633
theorem hok1633 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 3, (some 3)⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] hc1633 = true := base_okH LibAOmega6Q7TC40.ok1633

def hc1635 : HCert := HCert.base LibAOmega6Q7TC40.c1635
theorem hok1635 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 2, (some 2)⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] hc1635 = true := base_okH LibAOmega6Q7TC40.ok1635

def hc1637 : HCert := HCert.base LibAOmega6Q7TC40.c1637
theorem hok1637 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 3, (some 3)⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] hc1637 = true := base_okH LibAOmega6Q7TC40.ok1637

def hc1639 : HCert := HCert.base LibAOmega6Q7TC40.c1639
theorem hok1639 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨442, (some 442), 2, (some 2)⟩, ⟨448, none, 1, none⟩] hc1639 = true := base_okH LibAOmega6Q7TC40.ok1639

def hc1641 : HCert := HCert.base LibAOmega6Q7TC40.c1641
theorem hok1641 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨442, (some 442), 3, (some 3)⟩, ⟨448, none, 1, none⟩] hc1641 = true := base_okH LibAOmega6Q7TC40.ok1641

def hc1643 : HCert := HCert.base LibAOmega6Q7TC40.c1643
theorem hok1643 : checkH holes [⟨2, (some 2), 4, (some 4)⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] hc1643 = true := base_okH LibAOmega6Q7TC40.ok1643

def hc1645 : HCert := HCert.base LibAOmega6Q7TC40.c1645
theorem hok1645 : checkH holes [⟨2, (some 2), 5, (some 5)⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] hc1645 = true := base_okH LibAOmega6Q7TC40.ok1645

def hc1647 : HCert := HCert.base LibAOmega6Q7TC40.c1647
theorem hok1647 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, (some 4)⟩, ⟨18, (some 18), 4, none⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] hc1647 = true := base_okH LibAOmega6Q7TC40.ok1647

def hc1649 : HCert := HCert.base LibAOmega6Q7TC40.c1649
theorem hok1649 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 4, (some 4)⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] hc1649 = true := base_okH LibAOmega6Q7TC40.ok1649

def hc1651 : HCert := HCert.base LibAOmega6Q7TC40.c1651
theorem hok1651 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 5, (some 5)⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] hc1651 = true := base_okH LibAOmega6Q7TC40.ok1651

def hc1653 : HCert := HCert.base LibAOmega6Q7TC40.c1653
theorem hok1653 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 4, (some 4)⟩, ⟨448, none, 1, none⟩] hc1653 = true := base_okH LibAOmega6Q7TC40.ok1653

def hc1655 : HCert := HCert.base LibAOmega6Q7TC40.c1655
theorem hok1655 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 5, (some 5)⟩, ⟨448, none, 1, none⟩] hc1655 = true := base_okH LibAOmega6Q7TC40.ok1655

def hc1657 : HCert := HCert.base LibAOmega6Q7TC40.c1657
theorem hok1657 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, (some 5)⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] hc1657 = true := base_okH LibAOmega6Q7TC40.ok1657

def hc1659 : HCert := HCert.base LibAOmega6Q7TC40.c1659
theorem hok1659 : checkH holes [⟨2, (some 2), 6, (some 6)⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] hc1659 = true := base_okH LibAOmega6Q7TC40.ok1659

def hc1661 : HCert := HCert.base LibAOmega6Q7TC40.c1661
theorem hok1661 : checkH holes [⟨2, (some 2), 7, (some 7)⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] hc1661 = true := base_okH LibAOmega6Q7TC40.ok1661

def hc1663 : HCert := HCert.base LibAOmega6Q7TC40.c1663
theorem hok1663 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, (some 6)⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] hc1663 = true := base_okH LibAOmega6Q7TC40.ok1663

def hc1665 : HCert := HCert.base LibAOmega6Q7TC40.c1665
theorem hok1665 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 7, (some 7)⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] hc1665 = true := base_okH LibAOmega6Q7TC40.ok1665

def hc1667 : HCert := HCert.base LibAOmega6Q7TC40.c1667
theorem hok1667 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 6, (some 6)⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] hc1667 = true := base_okH LibAOmega6Q7TC40.ok1667

def hc1669 : HCert := HCert.base LibAOmega6Q7TC40.c1669
theorem hok1669 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 7, (some 7)⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] hc1669 = true := base_okH LibAOmega6Q7TC40.ok1669

def hc1671 : HCert := HCert.base LibAOmega6Q7TC41.c1671
theorem hok1671 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨448, none, 1, none⟩] hc1671 = true := base_okH LibAOmega6Q7TC41.ok1671

def hc1672 : HCert := HCert.base LibAOmega6Q7TC42.c1672
theorem hok1672 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨442, (some 442), 7, none⟩, ⟨448, none, 1, none⟩] hc1672 = true := base_okH LibAOmega6Q7TC42.ok1672

def hc1673 : HCert := HCert.base LibAOmega6Q7TC42.c1673
theorem hok1673 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] hc1673 = true := base_okH LibAOmega6Q7TC42.ok1673

def hc1675 : HCert := HCert.base LibAOmega6Q7TC42.c1675
theorem hok1675 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨443, (some 447), 1, none⟩, ⟨20, none, 1, none⟩] hc1675 = true := base_okH LibAOmega6Q7TC42.ok1675

def hc1677 : HCert := HCert.base LibAOmega6Q7TC43.c1677
theorem hok1677 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨448, (some 448), 1, none⟩, ⟨20, none, 1, none⟩] hc1677 = true := base_okH LibAOmega6Q7TC43.ok1677

def hc1679 : HCert := HCert.base LibAOmega6Q7TC43.c1679
theorem hok1679 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨449, (some 455), 1, none⟩, ⟨20, none, 1, none⟩] hc1679 = true := base_okH LibAOmega6Q7TC43.ok1679

def hc1681 : HCert := HCert.base LibAOmega6Q7TC43.c1681
theorem hok1681 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨456, (some 456), 1, none⟩, ⟨20, none, 1, none⟩] hc1681 = true := base_okH LibAOmega6Q7TC43.ok1681

def hc1683 : HCert := HCert.base LibAOmega6Q7TC43.c1683
theorem hok1683 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨457, (some 459), 1, none⟩, ⟨20, none, 1, none⟩] hc1683 = true := base_okH LibAOmega6Q7TC43.ok1683

def hc1685 : HCert := HCert.base LibAOmega6Q7TC44.c1685
theorem hok1685 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨460, (some 460), 1, none⟩, ⟨20, none, 1, none⟩] hc1685 = true := base_okH LibAOmega6Q7TC44.ok1685

def hc1687 : HCert := HCert.base LibAOmega6Q7TC44.c1687
theorem hok1687 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨461, (some 461), 1, none⟩, ⟨20, none, 1, none⟩] hc1687 = true := base_okH LibAOmega6Q7TC44.ok1687

def hc1689 : HCert := HCert.base LibAOmega6Q7TC44.c1689
theorem hok1689 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨462, (some 462), 1, none⟩, ⟨20, none, 1, none⟩] hc1689 = true := base_okH LibAOmega6Q7TC44.ok1689

def hc1691 : HCert := HCert.base LibAOmega6Q7TC44.c1691
theorem hok1691 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨463, (some 465), 1, none⟩, ⟨20, none, 1, none⟩] hc1691 = true := base_okH LibAOmega6Q7TC44.ok1691

def hc1693 : HCert := HCert.base LibAOmega6Q7TC44.c1693
theorem hok1693 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨466, (some 466), 1, none⟩, ⟨20, none, 1, none⟩] hc1693 = true := base_okH LibAOmega6Q7TC44.ok1693

def hc1695 : HCert := HCert.base LibAOmega6Q7TC44.c1695
theorem hok1695 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨467, (some 477), 1, none⟩, ⟨20, none, 1, none⟩] hc1695 = true := base_okH LibAOmega6Q7TC44.ok1695

def hc1697 : HCert := HCert.base LibAOmega6Q7TC44.c1697
theorem hok1697 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨478, (some 478), 1, none⟩, ⟨20, none, 1, none⟩] hc1697 = true := base_okH LibAOmega6Q7TC44.ok1697

def hc1699 : HCert := HCert.base LibAOmega6Q7TC44.c1699
theorem hok1699 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨479, (some 485), 1, none⟩, ⟨20, none, 1, none⟩] hc1699 = true := base_okH LibAOmega6Q7TC44.ok1699

def hc1701 : HCert := HCert.base LibAOmega6Q7TC45.c1701
theorem hok1701 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨486, (some 486), 1, none⟩, ⟨20, none, 1, none⟩] hc1701 = true := base_okH LibAOmega6Q7TC45.ok1701

def hc1703 : HCert := HCert.base LibAOmega6Q7TC45.c1703
theorem hok1703 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨487, (some 489), 1, none⟩, ⟨20, none, 1, none⟩] hc1703 = true := base_okH LibAOmega6Q7TC45.ok1703

def hc1705 : HCert := HCert.base LibAOmega6Q7TC45.c1705
theorem hok1705 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨490, (some 490), 1, none⟩, ⟨20, none, 1, none⟩] hc1705 = true := base_okH LibAOmega6Q7TC45.ok1705

def hc1707 : HCert := HCert.base LibAOmega6Q7TC45.c1707
theorem hok1707 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨491, (some 497), 1, none⟩, ⟨20, none, 1, none⟩] hc1707 = true := base_okH LibAOmega6Q7TC45.ok1707

def hc1709 : HCert := HCert.base LibAOmega6Q7TC45.c1709
theorem hok1709 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨498, (some 498), 1, none⟩, ⟨20, none, 1, none⟩] hc1709 = true := base_okH LibAOmega6Q7TC45.ok1709

def hc1711 : HCert := HCert.base LibAOmega6Q7TC45.c1711
theorem hok1711 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨499, (some 501), 1, none⟩, ⟨20, none, 1, none⟩] hc1711 = true := base_okH LibAOmega6Q7TC45.ok1711

def hc1713 : HCert := HCert.base LibAOmega6Q7TC45.c1713
theorem hok1713 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨502, (some 502), 1, none⟩, ⟨20, none, 1, none⟩] hc1713 = true := base_okH LibAOmega6Q7TC45.ok1713

def hc1715 : HCert := HCert.base LibAOmega6Q7TC45.c1715
theorem hok1715 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨503, (some 507), 1, none⟩, ⟨20, none, 1, none⟩] hc1715 = true := base_okH LibAOmega6Q7TC45.ok1715

def hc1717 : HCert := HCert.base LibAOmega6Q7TC45.c1717
theorem hok1717 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨508, (some 508), 1, none⟩, ⟨20, none, 1, none⟩] hc1717 = true := base_okH LibAOmega6Q7TC45.ok1717

def hc1719 : HCert := HCert.base LibAOmega6Q7TC45.c1719
theorem hok1719 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨509, (some 519), 1, none⟩, ⟨20, none, 1, none⟩] hc1719 = true := base_okH LibAOmega6Q7TC45.ok1719

def hc1721 : HCert := HCert.base LibAOmega6Q7TC45.c1721
theorem hok1721 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨520, (some 520), 1, none⟩, ⟨20, none, 1, none⟩] hc1721 = true := base_okH LibAOmega6Q7TC45.ok1721

def hc1723 : HCert := HCert.base LibAOmega6Q7TC45.c1723
theorem hok1723 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨521, (some 521), 1, none⟩, ⟨20, none, 1, none⟩] hc1723 = true := base_okH LibAOmega6Q7TC45.ok1723

def hc1725 : HCert := HCert.base LibAOmega6Q7TC45.c1725
theorem hok1725 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨522, (some 522), 1, none⟩, ⟨20, none, 1, none⟩] hc1725 = true := base_okH LibAOmega6Q7TC45.ok1725

def hc1727 : HCert := HCert.base LibAOmega6Q7TC45.c1727
theorem hok1727 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨523, (some 539), 1, none⟩, ⟨20, none, 1, none⟩] hc1727 = true := base_okH LibAOmega6Q7TC45.ok1727

def hc1729 : HCert := HCert.base LibAOmega6Q7TC45.c1729
theorem hok1729 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨540, (some 540), 1, none⟩, ⟨20, none, 1, none⟩] hc1729 = true := base_okH LibAOmega6Q7TC45.ok1729

def hc1731 : HCert := HCert.base LibAOmega6Q7TC45.c1731
theorem hok1731 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨541, (some 545), 1, none⟩, ⟨20, none, 1, none⟩] hc1731 = true := base_okH LibAOmega6Q7TC45.ok1731

def hc1733 : HCert := HCert.base LibAOmega6Q7TC45.c1733
theorem hok1733 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨546, (some 546), 1, none⟩, ⟨20, none, 1, none⟩] hc1733 = true := base_okH LibAOmega6Q7TC45.ok1733

def hc1735 : HCert := HCert.base LibAOmega6Q7TC45.c1735
theorem hok1735 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨547, (some 555), 1, none⟩, ⟨20, none, 1, none⟩] hc1735 = true := base_okH LibAOmega6Q7TC45.ok1735

def hc1737 : HCert := HCert.base LibAOmega6Q7TC45.c1737
theorem hok1737 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨556, (some 556), 1, none⟩, ⟨20, none, 1, none⟩] hc1737 = true := base_okH LibAOmega6Q7TC45.ok1737

def hc1739 : HCert := HCert.base LibAOmega6Q7TC45.c1739
theorem hok1739 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨557, (some 561), 1, none⟩, ⟨20, none, 1, none⟩] hc1739 = true := base_okH LibAOmega6Q7TC45.ok1739

def hc1741 : HCert := HCert.base LibAOmega6Q7TC45.c1741
theorem hok1741 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨562, (some 562), 1, none⟩, ⟨20, none, 1, none⟩] hc1741 = true := base_okH LibAOmega6Q7TC45.ok1741

def hc1742 : HCert := HCert.base LibAOmega6Q7TC46.c1742
theorem hok1742 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨563, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1742 = true := base_okH LibAOmega6Q7TC46.ok1742

def hc1744 : HCert := HCert.base LibAOmega6Q7TC46.c1744
theorem hok1744 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨19, (some 21), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc1744 = true := base_okH LibAOmega6Q7TC46.ok1744

def hc1746 : HCert := HCert.base LibAOmega6Q7TC47.c1746
theorem hok1746 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨22, (some 22), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc1746 = true := base_okH LibAOmega6Q7TC47.ok1746

def hc1748 : HCert := HCert.base LibAOmega6Q7TC47.c1748
theorem hok1748 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨23, (some 27), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc1748 = true := base_okH LibAOmega6Q7TC47.ok1748

def hc1750 : HCert := HCert.base LibAOmega6Q7TC48.c1750
theorem hok1750 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc1750 = true := base_okH LibAOmega6Q7TC48.ok1750

def hc1751 : HCert := HCert.base LibAOmega6Q7TC49.c1751
theorem hok1751 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨29, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc1751 = true := base_okH LibAOmega6Q7TC49.ok1751

def hc1753 : HCert := HCert.base LibAOmega6Q7TC49.c1753
theorem hok1753 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨13, (some 15), 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc1753 = true := base_okH LibAOmega6Q7TC49.ok1753

def hc1759 : HCert := HCert.base LibAOmega6Q7TC49.c1759
theorem hok1759 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, (some 17), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc1759 = true := base_okH LibAOmega6Q7TC49.ok1759

def hc1763 : HCert := HCert.base LibAOmega6Q7TC49.c1763
theorem hok1763 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, (some 21), 1, none⟩, ⟨20, none, 1, none⟩] hc1763 = true := base_okH LibAOmega6Q7TC49.ok1763

def hc1766 : HCert := HCert.base LibAOmega6Q7TC49.c1766
theorem hok1766 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨23, (some 27), 1, none⟩] hc1766 = true := base_okH LibAOmega6Q7TC49.ok1766

def hc1768 : HCert := HCert.base LibAOmega6Q7TC49.c1768
theorem hok1768 : checkH holes [⟨2, (some 2), 1, (some 1)⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc1768 = true := base_okH LibAOmega6Q7TC49.ok1768

def hc1770 : HCert := HCert.base LibAOmega6Q7TC49.c1770
theorem hok1770 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, (some 1)⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc1770 = true := base_okH LibAOmega6Q7TC49.ok1770

def hc1772 : HCert := HCert.base LibAOmega6Q7TC49.c1772
theorem hok1772 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc1772 = true := base_okH LibAOmega6Q7TC49.ok1772

def hc1774 : HCert := HCert.base LibAOmega6Q7TC49.c1774
theorem hok1774 : checkH holes [⟨2, (some 2), 2, (some 2)⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc1774 = true := base_okH LibAOmega6Q7TC49.ok1774

def hc1776 : HCert := HCert.base LibAOmega6Q7TC49.c1776
theorem hok1776 : checkH holes [⟨2, (some 2), 3, (some 3)⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc1776 = true := base_okH LibAOmega6Q7TC49.ok1776

def hc1778 : HCert := HCert.base LibAOmega6Q7TC50.c1778
theorem hok1778 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc1778 = true := base_okH LibAOmega6Q7TC50.ok1778

def hc1779 : HCert := HCert.base LibAOmega6Q7TC51.c1779
theorem hok1779 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, none⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc1779 = true := base_okH LibAOmega6Q7TC51.ok1779

def hc1780 : HCert := HCert.base LibAOmega6Q7TC52.c1780
theorem hok1780 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨17, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc1780 = true := base_okH LibAOmega6Q7TC52.ok1780

def hc251 : HCert := HCert.hole
theorem hok251 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨316, (some 316), 1, none⟩, ⟨317, none, 1, none⟩] hc251 = true := hole_okH (by decide)

def hc789 : HCert := HCert.hole
theorem hok789 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨433, none, 1, none⟩] hc789 = true := hole_okH (by decide)

def hc794 : HCert := HCert.hole
theorem hok794 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨439, none, 1, none⟩] hc794 = true := hole_okH (by decide)

def hc799 : HCert := HCert.hole
theorem hok799 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨443, none, 1, none⟩] hc799 = true := hole_okH (by decide)

def hc1296 : HCert := HCert.hole
theorem hok1296 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨418, (some 418), 1, none⟩, ⟨419, none, 1, none⟩] hc1296 = true := hole_okH (by decide)

def hc1301 : HCert := HCert.hole
theorem hok1301 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨420, (some 420), 1, none⟩, ⟨421, none, 1, none⟩] hc1301 = true := hole_okH (by decide)

def hc250 : HCert := HCert.tight 4 hc251
theorem hok250 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨316, (some 316), 1, none⟩, ⟨30, none, 1, none⟩] hc250 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨316, (some 316), 1, none⟩, ⟨30, none, 1, none⟩] 4 hc251 (by decide) hok251

def hc320 : HCert := HCert.splitE 3 6 hc321 hc322
theorem hok320 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨28, (some 28), 6, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] hc320 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨28, (some 28), 6, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] 3 6 hc321 hc322 (by decide) hok321 hok322

def hc318 : HCert := HCert.splitE 2 7 hc319 hc320
theorem hok318 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 7, none⟩, ⟨28, (some 28), 6, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] hc318 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 7, none⟩, ⟨28, (some 28), 6, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] 2 7 hc319 hc320 (by decide) hok319 hok320

def hc316 : HCert := HCert.splitE 2 6 hc317 hc318
theorem hok316 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] hc316 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] 2 6 hc317 hc318 (by decide) hok317 hok318

def hc314 : HCert := HCert.splitE 1 7 hc315 hc316
theorem hok314 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 7, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] hc314 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 7, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] 1 7 hc315 hc316 (by decide) hok315 hok316

def hc312 : HCert := HCert.splitE 1 6 hc313 hc314
theorem hok312 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] hc312 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] 1 6 hc313 hc314 (by decide) hok313 hok314

def hc310 : HCert := HCert.splitE 0 7 hc311 hc312
theorem hok310 : checkH holes [⟨2, (some 2), 7, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] hc310 = true :=
  @splitE_okH holes [⟨2, (some 2), 7, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] 0 7 hc311 hc312 (by decide) hok311 hok312

def hc308 : HCert := HCert.splitE 0 6 hc309 hc310
theorem hok308 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] hc308 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 6, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] 0 6 hc309 hc310 (by decide) hok309 hok310

def hc306 : HCert := HCert.splitE 3 5 hc307 hc308
theorem hok306 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 5, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] hc306 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 5, none⟩, ⟨330, (some 330), 6, none⟩, ⟨336, none, 1, none⟩] 3 5 hc307 hc308 (by decide) hok307 hok308

def hc304 : HCert := HCert.splitE 4 5 hc305 hc306
theorem hok304 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 5, none⟩, ⟨330, (some 330), 5, none⟩, ⟨336, none, 1, none⟩] hc304 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 5, none⟩, ⟨330, (some 330), 5, none⟩, ⟨336, none, 1, none⟩] 4 5 hc305 hc306 (by decide) hok305 hok306

def hc302 : HCert := HCert.splitE 4 4 hc303 hc304
theorem hok302 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 5, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] hc302 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 5, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] 4 4 hc303 hc304 (by decide) hok303 hok304

def hc300 : HCert := HCert.splitE 3 4 hc301 hc302
theorem hok300 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] hc300 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] 3 4 hc301 hc302 (by decide) hok301 hok302

def hc298 : HCert := HCert.splitE 2 5 hc299 hc300
theorem hok298 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 5, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] hc298 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 5, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] 2 5 hc299 hc300 (by decide) hok299 hok300

def hc296 : HCert := HCert.splitE 2 4 hc297 hc298
theorem hok296 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] hc296 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] 2 4 hc297 hc298 (by decide) hok297 hok298

def hc294 : HCert := HCert.splitE 1 5 hc295 hc296
theorem hok294 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 5, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] hc294 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 5, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] 1 5 hc295 hc296 (by decide) hok295 hok296

def hc292 : HCert := HCert.splitE 1 4 hc293 hc294
theorem hok292 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] hc292 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] 1 4 hc293 hc294 (by decide) hok293 hok294

def hc290 : HCert := HCert.splitE 0 5 hc291 hc292
theorem hok290 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] hc290 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] 0 5 hc291 hc292 (by decide) hok291 hok292

def hc288 : HCert := HCert.splitE 0 4 hc289 hc290
theorem hok288 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] hc288 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 4, none⟩, ⟨336, none, 1, none⟩] 0 4 hc289 hc290 (by decide) hok289 hok290

def hc286 : HCert := HCert.splitE 4 3 hc287 hc288
theorem hok286 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 3, none⟩, ⟨336, none, 1, none⟩] hc286 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 3, none⟩, ⟨336, none, 1, none⟩] 4 3 hc287 hc288 (by decide) hok287 hok288

def hc284 : HCert := HCert.splitE 4 2 hc285 hc286
theorem hok284 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] hc284 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 4, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] 4 2 hc285 hc286 (by decide) hok285 hok286

def hc282 : HCert := HCert.splitE 3 3 hc283 hc284
theorem hok282 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 3, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] hc282 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 3, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] 3 3 hc283 hc284 (by decide) hok283 hok284

def hc280 : HCert := HCert.splitE 3 2 hc281 hc282
theorem hok280 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 2, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] hc280 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨28, (some 28), 2, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] 3 2 hc281 hc282 (by decide) hok281 hok282

def hc278 : HCert := HCert.splitE 2 3 hc279 hc280
theorem hok278 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 3, none⟩, ⟨28, (some 28), 2, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] hc278 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 3, none⟩, ⟨28, (some 28), 2, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] 2 3 hc279 hc280 (by decide) hok279 hok280

def hc276 : HCert := HCert.splitE 2 2 hc277 hc278
theorem hok276 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] hc276 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] 2 2 hc277 hc278 (by decide) hok277 hok278

def hc274 : HCert := HCert.splitE 1 3 hc275 hc276
theorem hok274 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, none⟩, ⟨10, (some 10), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] hc274 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, none⟩, ⟨10, (some 10), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] 1 3 hc275 hc276 (by decide) hok275 hok276

def hc272 : HCert := HCert.splitE 1 2 hc273 hc274
theorem hok272 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] hc272 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] 1 2 hc273 hc274 (by decide) hok273 hok274

def hc270 : HCert := HCert.splitE 0 3 hc271 hc272
theorem hok270 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] hc270 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] 0 3 hc271 hc272 (by decide) hok271 hok272

def hc268 : HCert := HCert.splitE 0 2 hc269 hc270
theorem hok268 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] hc268 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨28, (some 28), 2, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] 0 2 hc269 hc270 (by decide) hok269 hok270

def hc266 : HCert := HCert.splitE 3 1 hc267 hc268
theorem hok266 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨28, (some 28), 1, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] hc266 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨28, (some 28), 1, none⟩, ⟨330, (some 330), 2, none⟩, ⟨336, none, 1, none⟩] 3 1 hc267 hc268 (by decide) hok267 hok268

def hc264 : HCert := HCert.splitE 4 1 hc265 hc266
theorem hok264 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨28, (some 28), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨336, none, 1, none⟩] hc264 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨28, (some 28), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨336, none, 1, none⟩] 4 1 hc265 hc266 (by decide) hok265 hok266

def hc262 : HCert := HCert.splitE 2 1 hc263 hc264
theorem hok262 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨336, none, 1, none⟩] hc262 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨336, none, 1, none⟩] 2 1 hc263 hc264 (by decide) hok263 hok264

def hc260 : HCert := HCert.splitE 1 1 hc261 hc262
theorem hok260 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨336, none, 1, none⟩] hc260 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨336, none, 1, none⟩] 1 1 hc261 hc262 (by decide) hok261 hok262

def hc258 : HCert := HCert.splitE 0 1 hc259 hc260
theorem hok258 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨336, none, 1, none⟩] hc258 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨336, none, 1, none⟩] 0 1 hc259 hc260 (by decide) hok259 hok260

def hc256 : HCert := HCert.splitP 5 335 hc257 hc258
theorem hok256 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨331, none, 1, none⟩] hc256 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨331, none, 1, none⟩] 5 335 hc257 hc258 (by decide) hok257 hok258

def hc255 : HCert := HCert.tight 4 hc256
theorem hok255 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨30, none, 1, none⟩] hc255 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨330, (some 330), 1, none⟩, ⟨30, none, 1, none⟩] 4 hc256 (by decide) hok256

def hc393 : HCert := HCert.splitP 4 438 hc394 hc395
theorem hok393 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨438, none, 1, none⟩, ⟨30, none, 1, none⟩] hc393 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨438, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 438 hc394 hc395 (by decide) hok394 hok395

def hc391 : HCert := HCert.splitP 4 437 hc392 hc393
theorem hok391 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨433, none, 1, none⟩, ⟨30, none, 1, none⟩] hc391 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨433, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 437 hc392 hc393 (by decide) hok392 hok393

def hc389 : HCert := HCert.splitP 4 432 hc390 hc391
theorem hok389 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨432, none, 1, none⟩, ⟨30, none, 1, none⟩] hc389 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨432, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 432 hc390 hc391 (by decide) hok390 hok391

def hc387 : HCert := HCert.splitP 4 431 hc388 hc389
theorem hok387 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨431, none, 1, none⟩, ⟨30, none, 1, none⟩] hc387 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨431, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 431 hc388 hc389 (by decide) hok388 hok389

def hc385 : HCert := HCert.splitP 4 430 hc386 hc387
theorem hok385 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨430, none, 1, none⟩, ⟨30, none, 1, none⟩] hc385 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨430, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 430 hc386 hc387 (by decide) hok386 hok387

def hc383 : HCert := HCert.splitP 4 429 hc384 hc385
theorem hok383 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨421, none, 1, none⟩, ⟨30, none, 1, none⟩] hc383 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨421, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 429 hc384 hc385 (by decide) hok384 hok385

def hc381 : HCert := HCert.splitP 4 420 hc382 hc383
theorem hok381 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨420, none, 1, none⟩, ⟨30, none, 1, none⟩] hc381 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨420, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 420 hc382 hc383 (by decide) hok382 hok383

def hc379 : HCert := HCert.splitP 4 419 hc380 hc381
theorem hok379 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨419, none, 1, none⟩, ⟨30, none, 1, none⟩] hc379 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨419, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 419 hc380 hc381 (by decide) hok380 hok381

def hc377 : HCert := HCert.splitP 4 418 hc378 hc379
theorem hok377 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨418, none, 1, none⟩, ⟨30, none, 1, none⟩] hc377 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨418, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 418 hc378 hc379 (by decide) hok378 hok379

def hc375 : HCert := HCert.splitP 4 417 hc376 hc377
theorem hok375 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨409, none, 1, none⟩, ⟨30, none, 1, none⟩] hc375 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨409, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 417 hc376 hc377 (by decide) hok376 hok377

def hc373 : HCert := HCert.splitP 4 408 hc374 hc375
theorem hok373 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨408, none, 1, none⟩, ⟨30, none, 1, none⟩] hc373 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨408, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 408 hc374 hc375 (by decide) hok374 hok375

def hc371 : HCert := HCert.splitP 4 407 hc372 hc373
theorem hok371 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨401, none, 1, none⟩, ⟨30, none, 1, none⟩] hc371 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨401, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 407 hc372 hc373 (by decide) hok372 hok373

def hc369 : HCert := HCert.splitP 4 400 hc370 hc371
theorem hok369 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨400, none, 1, none⟩, ⟨30, none, 1, none⟩] hc369 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨400, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 400 hc370 hc371 (by decide) hok370 hok371

def hc367 : HCert := HCert.splitP 4 399 hc368 hc369
theorem hok367 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨397, none, 1, none⟩, ⟨30, none, 1, none⟩] hc367 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨397, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 399 hc368 hc369 (by decide) hok368 hok369

def hc365 : HCert := HCert.splitP 4 396 hc366 hc367
theorem hok365 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨396, none, 1, none⟩, ⟨30, none, 1, none⟩] hc365 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨396, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 396 hc366 hc367 (by decide) hok366 hok367

def hc363 : HCert := HCert.splitP 4 395 hc364 hc365
theorem hok363 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨389, none, 1, none⟩, ⟨30, none, 1, none⟩] hc363 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨389, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 395 hc364 hc365 (by decide) hok364 hok365

def hc361 : HCert := HCert.splitP 4 388 hc362 hc363
theorem hok361 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨388, none, 1, none⟩, ⟨30, none, 1, none⟩] hc361 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨388, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 388 hc362 hc363 (by decide) hok362 hok363

def hc359 : HCert := HCert.splitP 4 387 hc360 hc361
theorem hok359 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨383, none, 1, none⟩, ⟨30, none, 1, none⟩] hc359 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨383, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 387 hc360 hc361 (by decide) hok360 hok361

def hc357 : HCert := HCert.splitP 4 382 hc358 hc359
theorem hok357 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨382, none, 1, none⟩, ⟨30, none, 1, none⟩] hc357 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨382, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 382 hc358 hc359 (by decide) hok358 hok359

def hc355 : HCert := HCert.splitP 4 381 hc356 hc357
theorem hok355 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨379, none, 1, none⟩, ⟨30, none, 1, none⟩] hc355 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨379, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 381 hc356 hc357 (by decide) hok356 hok357

def hc353 : HCert := HCert.splitP 4 378 hc354 hc355
theorem hok353 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨378, none, 1, none⟩, ⟨30, none, 1, none⟩] hc353 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨378, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 378 hc354 hc355 (by decide) hok354 hok355

def hc351 : HCert := HCert.splitP 4 377 hc352 hc353
theorem hok351 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨373, none, 1, none⟩, ⟨30, none, 1, none⟩] hc351 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨373, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 377 hc352 hc353 (by decide) hok352 hok353

def hc349 : HCert := HCert.splitP 4 372 hc350 hc351
theorem hok349 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨372, none, 1, none⟩, ⟨30, none, 1, none⟩] hc349 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨372, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 372 hc350 hc351 (by decide) hok350 hok351

def hc347 : HCert := HCert.splitP 4 371 hc348 hc349
theorem hok347 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨367, none, 1, none⟩, ⟨30, none, 1, none⟩] hc347 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨367, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 371 hc348 hc349 (by decide) hok348 hok349

def hc345 : HCert := HCert.splitP 4 366 hc346 hc347
theorem hok345 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨366, none, 1, none⟩, ⟨30, none, 1, none⟩] hc345 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨366, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 366 hc346 hc347 (by decide) hok346 hok347

def hc343 : HCert := HCert.splitP 4 365 hc344 hc345
theorem hok343 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨359, none, 1, none⟩, ⟨30, none, 1, none⟩] hc343 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨359, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 365 hc344 hc345 (by decide) hok344 hok345

def hc341 : HCert := HCert.splitP 4 358 hc342 hc343
theorem hok341 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨358, none, 1, none⟩, ⟨30, none, 1, none⟩] hc341 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨358, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 358 hc342 hc343 (by decide) hok342 hok343

def hc339 : HCert := HCert.splitP 4 357 hc340 hc341
theorem hok339 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨353, none, 1, none⟩, ⟨30, none, 1, none⟩] hc339 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨353, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 357 hc340 hc341 (by decide) hok340 hok341

def hc337 : HCert := HCert.splitP 4 352 hc338 hc339
theorem hok337 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨352, none, 1, none⟩, ⟨30, none, 1, none⟩] hc337 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨352, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 352 hc338 hc339 (by decide) hok338 hok339

def hc335 : HCert := HCert.splitP 4 351 hc336 hc337
theorem hok335 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨349, none, 1, none⟩, ⟨30, none, 1, none⟩] hc335 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨349, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 351 hc336 hc337 (by decide) hok336 hok337

def hc333 : HCert := HCert.splitP 4 348 hc334 hc335
theorem hok333 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨348, none, 1, none⟩, ⟨30, none, 1, none⟩] hc333 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨348, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 348 hc334 hc335 (by decide) hok334 hok335

def hc331 : HCert := HCert.splitP 4 347 hc332 hc333
theorem hok331 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨347, none, 1, none⟩, ⟨30, none, 1, none⟩] hc331 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨347, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 347 hc332 hc333 (by decide) hok332 hok333

def hc329 : HCert := HCert.splitP 4 346 hc330 hc331
theorem hok329 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨346, none, 1, none⟩, ⟨30, none, 1, none⟩] hc329 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨346, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 346 hc330 hc331 (by decide) hok330 hok331

def hc327 : HCert := HCert.splitP 4 345 hc328 hc329
theorem hok327 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨337, none, 1, none⟩, ⟨30, none, 1, none⟩] hc327 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨337, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 345 hc328 hc329 (by decide) hok328 hok329

def hc325 : HCert := HCert.splitP 4 336 hc326 hc327
theorem hok325 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨336, none, 1, none⟩, ⟨30, none, 1, none⟩] hc325 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨336, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 336 hc326 hc327 (by decide) hok326 hok327

def hc323 : HCert := HCert.splitP 4 335 hc324 hc325
theorem hok323 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨331, none, 1, none⟩, ⟨30, none, 1, none⟩] hc323 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨331, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 335 hc324 hc325 (by decide) hok324 hok325

def hc254 : HCert := HCert.splitP 4 330 hc255 hc323
theorem hok254 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨330, none, 1, none⟩, ⟨30, none, 1, none⟩] hc254 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨330, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 330 hc255 hc323 (by decide) hok255 hok323

def hc252 : HCert := HCert.splitP 4 329 hc253 hc254
theorem hok252 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨317, none, 1, none⟩, ⟨30, none, 1, none⟩] hc252 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨317, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 329 hc253 hc254 (by decide) hok253 hok254

def hc249 : HCert := HCert.splitP 4 316 hc250 hc252
theorem hok249 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨316, none, 1, none⟩, ⟨30, none, 1, none⟩] hc249 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨316, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 316 hc250 hc252 (by decide) hok250 hok252

def hc247 : HCert := HCert.splitP 4 315 hc248 hc249
theorem hok247 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨313, none, 1, none⟩, ⟨30, none, 1, none⟩] hc247 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨313, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 315 hc248 hc249 (by decide) hok248 hok249

def hc245 : HCert := HCert.splitP 4 312 hc246 hc247
theorem hok245 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨312, none, 1, none⟩, ⟨30, none, 1, none⟩] hc245 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨312, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 312 hc246 hc247 (by decide) hok246 hok247

def hc243 : HCert := HCert.splitP 4 311 hc244 hc245
theorem hok243 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨311, none, 1, none⟩, ⟨30, none, 1, none⟩] hc243 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨311, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 311 hc244 hc245 (by decide) hok244 hok245

def hc241 : HCert := HCert.splitP 4 310 hc242 hc243
theorem hok241 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨310, none, 1, none⟩, ⟨30, none, 1, none⟩] hc241 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨310, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 310 hc242 hc243 (by decide) hok242 hok243

def hc239 : HCert := HCert.splitP 4 309 hc240 hc241
theorem hok239 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨307, none, 1, none⟩, ⟨30, none, 1, none⟩] hc239 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨307, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 309 hc240 hc241 (by decide) hok240 hok241

def hc237 : HCert := HCert.splitP 4 306 hc238 hc239
theorem hok237 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨306, none, 1, none⟩, ⟨30, none, 1, none⟩] hc237 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨306, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 306 hc238 hc239 (by decide) hok238 hok239

def hc235 : HCert := HCert.splitP 4 305 hc236 hc237
theorem hok235 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨293, none, 1, none⟩, ⟨30, none, 1, none⟩] hc235 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨293, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 305 hc236 hc237 (by decide) hok236 hok237

def hc233 : HCert := HCert.splitP 4 292 hc234 hc235
theorem hok233 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨292, none, 1, none⟩, ⟨30, none, 1, none⟩] hc233 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨292, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 292 hc234 hc235 (by decide) hok234 hok235

def hc231 : HCert := HCert.splitP 4 291 hc232 hc233
theorem hok231 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨283, none, 1, none⟩, ⟨30, none, 1, none⟩] hc231 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨283, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 291 hc232 hc233 (by decide) hok232 hok233

def hc229 : HCert := HCert.splitP 4 282 hc230 hc231
theorem hok229 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨282, none, 1, none⟩, ⟨30, none, 1, none⟩] hc229 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨282, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 282 hc230 hc231 (by decide) hok230 hok231

def hc227 : HCert := HCert.splitP 4 281 hc228 hc229
theorem hok227 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨281, none, 1, none⟩, ⟨30, none, 1, none⟩] hc227 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨281, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 281 hc228 hc229 (by decide) hok228 hok229

def hc225 : HCert := HCert.splitP 4 280 hc226 hc227
theorem hok225 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨280, none, 1, none⟩, ⟨30, none, 1, none⟩] hc225 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨280, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 280 hc226 hc227 (by decide) hok226 hok227

def hc223 : HCert := HCert.splitP 4 279 hc224 hc225
theorem hok223 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨277, none, 1, none⟩, ⟨30, none, 1, none⟩] hc223 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨277, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 279 hc224 hc225 (by decide) hok224 hok225

def hc221 : HCert := HCert.splitP 4 276 hc222 hc223
theorem hok221 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨276, none, 1, none⟩, ⟨30, none, 1, none⟩] hc221 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨276, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 276 hc222 hc223 (by decide) hok222 hok223

def hc219 : HCert := HCert.splitP 4 275 hc220 hc221
theorem hok219 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨271, none, 1, none⟩, ⟨30, none, 1, none⟩] hc219 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨271, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 275 hc220 hc221 (by decide) hok220 hok221

def hc217 : HCert := HCert.splitP 4 270 hc218 hc219
theorem hok217 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨270, none, 1, none⟩, ⟨30, none, 1, none⟩] hc217 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨270, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 270 hc218 hc219 (by decide) hok218 hok219

def hc215 : HCert := HCert.splitP 4 269 hc216 hc217
theorem hok215 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨269, none, 1, none⟩, ⟨30, none, 1, none⟩] hc215 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨269, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 269 hc216 hc217 (by decide) hok216 hok217

def hc213 : HCert := HCert.splitP 4 268 hc214 hc215
theorem hok213 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨268, none, 1, none⟩, ⟨30, none, 1, none⟩] hc213 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨268, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 268 hc214 hc215 (by decide) hok214 hok215

def hc211 : HCert := HCert.splitP 4 267 hc212 hc213
theorem hok211 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨263, none, 1, none⟩, ⟨30, none, 1, none⟩] hc211 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨263, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 267 hc212 hc213 (by decide) hok212 hok213

def hc209 : HCert := HCert.splitP 4 262 hc210 hc211
theorem hok209 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨262, none, 1, none⟩, ⟨30, none, 1, none⟩] hc209 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨262, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 262 hc210 hc211 (by decide) hok210 hok211

def hc207 : HCert := HCert.splitP 4 261 hc208 hc209
theorem hok207 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨257, none, 1, none⟩, ⟨30, none, 1, none⟩] hc207 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨257, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 261 hc208 hc209 (by decide) hok208 hok209

def hc205 : HCert := HCert.splitP 4 256 hc206 hc207
theorem hok205 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨256, none, 1, none⟩, ⟨30, none, 1, none⟩] hc205 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨256, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 256 hc206 hc207 (by decide) hok206 hok207

def hc203 : HCert := HCert.splitP 4 255 hc204 hc205
theorem hok203 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨251, none, 1, none⟩, ⟨30, none, 1, none⟩] hc203 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨251, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 255 hc204 hc205 (by decide) hok204 hok205

def hc201 : HCert := HCert.splitP 4 250 hc202 hc203
theorem hok201 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨250, none, 1, none⟩, ⟨30, none, 1, none⟩] hc201 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨250, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 250 hc202 hc203 (by decide) hok202 hok203

def hc199 : HCert := HCert.splitP 4 249 hc200 hc201
theorem hok199 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨241, none, 1, none⟩, ⟨30, none, 1, none⟩] hc199 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨241, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 249 hc200 hc201 (by decide) hok200 hok201

def hc197 : HCert := HCert.splitP 4 240 hc198 hc199
theorem hok197 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨240, none, 1, none⟩, ⟨30, none, 1, none⟩] hc197 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨240, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 240 hc198 hc199 (by decide) hok198 hok199

def hc195 : HCert := HCert.splitP 4 239 hc196 hc197
theorem hok195 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨239, none, 1, none⟩, ⟨30, none, 1, none⟩] hc195 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨239, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 239 hc196 hc197 (by decide) hok196 hok197

def hc193 : HCert := HCert.splitP 4 238 hc194 hc195
theorem hok193 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨238, none, 1, none⟩, ⟨30, none, 1, none⟩] hc193 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨238, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 238 hc194 hc195 (by decide) hok194 hok195

def hc191 : HCert := HCert.splitP 4 237 hc192 hc193
theorem hok191 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨233, none, 1, none⟩, ⟨30, none, 1, none⟩] hc191 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨233, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 237 hc192 hc193 (by decide) hok192 hok193

def hc189 : HCert := HCert.splitP 4 232 hc190 hc191
theorem hok189 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨232, none, 1, none⟩, ⟨30, none, 1, none⟩] hc189 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨232, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 232 hc190 hc191 (by decide) hok190 hok191

def hc187 : HCert := HCert.splitP 4 231 hc188 hc189
theorem hok187 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨229, none, 1, none⟩, ⟨30, none, 1, none⟩] hc187 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨229, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 231 hc188 hc189 (by decide) hok188 hok189

def hc185 : HCert := HCert.splitP 4 228 hc186 hc187
theorem hok185 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨228, none, 1, none⟩, ⟨30, none, 1, none⟩] hc185 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨228, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 228 hc186 hc187 (by decide) hok186 hok187

def hc183 : HCert := HCert.splitP 4 227 hc184 hc185
theorem hok183 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨227, none, 1, none⟩, ⟨30, none, 1, none⟩] hc183 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨227, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 227 hc184 hc185 (by decide) hok184 hok185

def hc181 : HCert := HCert.splitP 4 226 hc182 hc183
theorem hok181 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨226, none, 1, none⟩, ⟨30, none, 1, none⟩] hc181 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨226, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 226 hc182 hc183 (by decide) hok182 hok183

def hc179 : HCert := HCert.splitP 4 225 hc180 hc181
theorem hok179 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨223, none, 1, none⟩, ⟨30, none, 1, none⟩] hc179 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨223, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 225 hc180 hc181 (by decide) hok180 hok181

def hc177 : HCert := HCert.splitP 4 222 hc178 hc179
theorem hok177 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨222, none, 1, none⟩, ⟨30, none, 1, none⟩] hc177 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨222, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 222 hc178 hc179 (by decide) hok178 hok179

def hc175 : HCert := HCert.splitP 4 221 hc176 hc177
theorem hok175 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨211, none, 1, none⟩, ⟨30, none, 1, none⟩] hc175 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨211, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 221 hc176 hc177 (by decide) hok176 hok177

def hc173 : HCert := HCert.splitP 4 210 hc174 hc175
theorem hok173 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨210, none, 1, none⟩, ⟨30, none, 1, none⟩] hc173 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨210, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 210 hc174 hc175 (by decide) hok174 hok175

def hc171 : HCert := HCert.splitP 4 209 hc172 hc173
theorem hok171 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨199, none, 1, none⟩, ⟨30, none, 1, none⟩] hc171 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨199, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 209 hc172 hc173 (by decide) hok172 hok173

def hc169 : HCert := HCert.splitP 4 198 hc170 hc171
theorem hok169 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨198, none, 1, none⟩, ⟨30, none, 1, none⟩] hc169 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨198, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 198 hc170 hc171 (by decide) hok170 hok171

def hc167 : HCert := HCert.splitP 4 197 hc168 hc169
theorem hok167 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨197, none, 1, none⟩, ⟨30, none, 1, none⟩] hc167 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨197, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 197 hc168 hc169 (by decide) hok168 hok169

def hc165 : HCert := HCert.splitP 4 196 hc166 hc167
theorem hok165 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨196, none, 1, none⟩, ⟨30, none, 1, none⟩] hc165 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨196, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 196 hc166 hc167 (by decide) hok166 hok167

def hc163 : HCert := HCert.splitP 4 195 hc164 hc165
theorem hok163 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨193, none, 1, none⟩, ⟨30, none, 1, none⟩] hc163 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨193, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 195 hc164 hc165 (by decide) hok164 hok165

def hc161 : HCert := HCert.splitP 4 192 hc162 hc163
theorem hok161 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨192, none, 1, none⟩, ⟨30, none, 1, none⟩] hc161 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨192, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 192 hc162 hc163 (by decide) hok162 hok163

def hc159 : HCert := HCert.splitP 4 191 hc160 hc161
theorem hok159 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨191, none, 1, none⟩, ⟨30, none, 1, none⟩] hc159 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨191, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 191 hc160 hc161 (by decide) hok160 hok161

def hc157 : HCert := HCert.splitP 4 190 hc158 hc159
theorem hok157 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨190, none, 1, none⟩, ⟨30, none, 1, none⟩] hc157 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨190, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 190 hc158 hc159 (by decide) hok158 hok159

def hc155 : HCert := HCert.splitP 4 189 hc156 hc157
theorem hok155 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨181, none, 1, none⟩, ⟨30, none, 1, none⟩] hc155 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨181, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 189 hc156 hc157 (by decide) hok156 hok157

def hc153 : HCert := HCert.splitP 4 180 hc154 hc155
theorem hok153 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨180, none, 1, none⟩, ⟨30, none, 1, none⟩] hc153 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨180, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 180 hc154 hc155 (by decide) hok154 hok155

def hc151 : HCert := HCert.splitP 4 179 hc152 hc153
theorem hok151 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨179, none, 1, none⟩, ⟨30, none, 1, none⟩] hc151 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨179, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 179 hc152 hc153 (by decide) hok152 hok153

def hc149 : HCert := HCert.splitP 4 178 hc150 hc151
theorem hok149 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨178, none, 1, none⟩, ⟨30, none, 1, none⟩] hc149 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨178, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 178 hc150 hc151 (by decide) hok150 hok151

def hc147 : HCert := HCert.splitP 4 177 hc148 hc149
theorem hok147 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨173, none, 1, none⟩, ⟨30, none, 1, none⟩] hc147 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨173, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 177 hc148 hc149 (by decide) hok148 hok149

def hc145 : HCert := HCert.splitP 4 172 hc146 hc147
theorem hok145 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨172, none, 1, none⟩, ⟨30, none, 1, none⟩] hc145 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨172, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 172 hc146 hc147 (by decide) hok146 hok147

def hc143 : HCert := HCert.splitP 4 171 hc144 hc145
theorem hok143 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨167, none, 1, none⟩, ⟨30, none, 1, none⟩] hc143 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨167, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 171 hc144 hc145 (by decide) hok144 hok145

def hc141 : HCert := HCert.splitP 4 166 hc142 hc143
theorem hok141 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨166, none, 1, none⟩, ⟨30, none, 1, none⟩] hc141 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨166, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 166 hc142 hc143 (by decide) hok142 hok143

def hc139 : HCert := HCert.splitP 4 165 hc140 hc141
theorem hok139 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨163, none, 1, none⟩, ⟨30, none, 1, none⟩] hc139 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨163, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 165 hc140 hc141 (by decide) hok140 hok141

def hc137 : HCert := HCert.splitP 4 162 hc138 hc139
theorem hok137 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨162, none, 1, none⟩, ⟨30, none, 1, none⟩] hc137 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨162, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 162 hc138 hc139 (by decide) hok138 hok139

def hc135 : HCert := HCert.splitP 4 161 hc136 hc137
theorem hok135 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨157, none, 1, none⟩, ⟨30, none, 1, none⟩] hc135 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨157, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 161 hc136 hc137 (by decide) hok136 hok137

def hc133 : HCert := HCert.splitP 4 156 hc134 hc135
theorem hok133 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨156, none, 1, none⟩, ⟨30, none, 1, none⟩] hc133 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨156, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 156 hc134 hc135 (by decide) hok134 hok135

def hc131 : HCert := HCert.splitP 4 155 hc132 hc133
theorem hok131 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨151, none, 1, none⟩, ⟨30, none, 1, none⟩] hc131 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨151, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 155 hc132 hc133 (by decide) hok132 hok133

def hc129 : HCert := HCert.splitP 4 150 hc130 hc131
theorem hok129 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨150, none, 1, none⟩, ⟨30, none, 1, none⟩] hc129 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨150, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 150 hc130 hc131 (by decide) hok130 hok131

def hc127 : HCert := HCert.splitP 4 149 hc128 hc129
theorem hok127 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨149, none, 1, none⟩, ⟨30, none, 1, none⟩] hc127 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨149, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 149 hc128 hc129 (by decide) hok128 hok129

def hc125 : HCert := HCert.splitP 4 148 hc126 hc127
theorem hok125 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨148, none, 1, none⟩, ⟨30, none, 1, none⟩] hc125 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨148, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 148 hc126 hc127 (by decide) hok126 hok127

def hc123 : HCert := HCert.splitP 4 147 hc124 hc125
theorem hok123 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨139, none, 1, none⟩, ⟨30, none, 1, none⟩] hc123 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨139, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 147 hc124 hc125 (by decide) hok124 hok125

def hc121 : HCert := HCert.splitP 4 138 hc122 hc123
theorem hok121 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨138, none, 1, none⟩, ⟨30, none, 1, none⟩] hc121 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨138, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 138 hc122 hc123 (by decide) hok122 hok123

def hc119 : HCert := HCert.splitP 4 137 hc120 hc121
theorem hok119 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨137, none, 1, none⟩, ⟨30, none, 1, none⟩] hc119 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨137, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 137 hc120 hc121 (by decide) hok120 hok121

def hc117 : HCert := HCert.splitP 4 136 hc118 hc119
theorem hok117 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨136, none, 1, none⟩, ⟨30, none, 1, none⟩] hc117 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨136, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 136 hc118 hc119 (by decide) hok118 hok119

def hc115 : HCert := HCert.splitP 4 135 hc116 hc117
theorem hok115 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨131, none, 1, none⟩, ⟨30, none, 1, none⟩] hc115 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨131, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 135 hc116 hc117 (by decide) hok116 hok117

def hc113 : HCert := HCert.splitP 4 130 hc114 hc115
theorem hok113 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨130, none, 1, none⟩, ⟨30, none, 1, none⟩] hc113 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨130, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 130 hc114 hc115 (by decide) hok114 hok115

def hc111 : HCert := HCert.splitP 4 129 hc112 hc113
theorem hok111 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨127, none, 1, none⟩, ⟨30, none, 1, none⟩] hc111 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨127, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 129 hc112 hc113 (by decide) hok112 hok113

def hc109 : HCert := HCert.splitP 4 126 hc110 hc111
theorem hok109 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨126, none, 1, none⟩, ⟨30, none, 1, none⟩] hc109 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨126, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 126 hc110 hc111 (by decide) hok110 hok111

def hc107 : HCert := HCert.splitP 4 125 hc108 hc109
theorem hok107 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨113, none, 1, none⟩, ⟨30, none, 1, none⟩] hc107 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨113, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 125 hc108 hc109 (by decide) hok108 hok109

def hc105 : HCert := HCert.splitP 4 112 hc106 hc107
theorem hok105 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨112, none, 1, none⟩, ⟨30, none, 1, none⟩] hc105 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨112, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 112 hc106 hc107 (by decide) hok106 hok107

def hc103 : HCert := HCert.splitP 4 111 hc104 hc105
theorem hok103 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨109, none, 1, none⟩, ⟨30, none, 1, none⟩] hc103 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨109, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 111 hc104 hc105 (by decide) hok104 hok105

def hc101 : HCert := HCert.splitP 4 108 hc102 hc103
theorem hok101 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨108, none, 1, none⟩, ⟨30, none, 1, none⟩] hc101 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨108, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 108 hc102 hc103 (by decide) hok102 hok103

def hc99 : HCert := HCert.splitP 4 107 hc100 hc101
theorem hok99 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨107, none, 1, none⟩, ⟨30, none, 1, none⟩] hc99 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨107, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 107 hc100 hc101 (by decide) hok100 hok101

def hc97 : HCert := HCert.splitP 4 106 hc98 hc99
theorem hok97 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨106, none, 1, none⟩, ⟨30, none, 1, none⟩] hc97 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨106, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 106 hc98 hc99 (by decide) hok98 hok99

def hc95 : HCert := HCert.splitP 4 105 hc96 hc97
theorem hok95 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨103, none, 1, none⟩, ⟨30, none, 1, none⟩] hc95 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨103, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 105 hc96 hc97 (by decide) hok96 hok97

def hc93 : HCert := HCert.splitP 4 102 hc94 hc95
theorem hok93 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨102, none, 1, none⟩, ⟨30, none, 1, none⟩] hc93 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨102, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 102 hc94 hc95 (by decide) hok94 hok95

def hc91 : HCert := HCert.splitP 4 101 hc92 hc93
theorem hok91 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨101, none, 1, none⟩, ⟨30, none, 1, none⟩] hc91 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨101, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 101 hc92 hc93 (by decide) hok92 hok93

def hc89 : HCert := HCert.splitP 4 100 hc90 hc91
theorem hok89 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨100, none, 1, none⟩, ⟨30, none, 1, none⟩] hc89 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨100, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 100 hc90 hc91 (by decide) hok90 hok91

def hc87 : HCert := HCert.splitP 4 99 hc88 hc89
theorem hok87 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨97, none, 1, none⟩, ⟨30, none, 1, none⟩] hc87 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨97, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 99 hc88 hc89 (by decide) hok88 hok89

def hc85 : HCert := HCert.splitP 4 96 hc86 hc87
theorem hok85 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨96, none, 1, none⟩, ⟨30, none, 1, none⟩] hc85 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨96, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 96 hc86 hc87 (by decide) hok86 hok87

def hc83 : HCert := HCert.splitP 4 95 hc84 hc85
theorem hok83 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨89, none, 1, none⟩, ⟨30, none, 1, none⟩] hc83 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨89, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 95 hc84 hc85 (by decide) hok84 hok85

def hc81 : HCert := HCert.splitP 4 88 hc82 hc83
theorem hok81 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨88, none, 1, none⟩, ⟨30, none, 1, none⟩] hc81 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨88, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 88 hc82 hc83 (by decide) hok82 hok83

def hc79 : HCert := HCert.splitP 4 87 hc80 hc81
theorem hok79 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨83, none, 1, none⟩, ⟨30, none, 1, none⟩] hc79 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨83, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 87 hc80 hc81 (by decide) hok80 hok81

def hc77 : HCert := HCert.splitP 4 82 hc78 hc79
theorem hok77 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨82, none, 1, none⟩, ⟨30, none, 1, none⟩] hc77 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨82, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 82 hc78 hc79 (by decide) hok78 hok79

def hc75 : HCert := HCert.splitP 4 81 hc76 hc77
theorem hok75 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨79, none, 1, none⟩, ⟨30, none, 1, none⟩] hc75 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨79, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 81 hc76 hc77 (by decide) hok76 hok77

def hc73 : HCert := HCert.splitP 4 78 hc74 hc75
theorem hok73 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨78, none, 1, none⟩, ⟨30, none, 1, none⟩] hc73 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨78, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 78 hc74 hc75 (by decide) hok74 hok75

def hc71 : HCert := HCert.splitP 4 77 hc72 hc73
theorem hok71 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨73, none, 1, none⟩, ⟨30, none, 1, none⟩] hc71 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨73, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 77 hc72 hc73 (by decide) hok72 hok73

def hc69 : HCert := HCert.splitP 4 72 hc70 hc71
theorem hok69 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨72, none, 1, none⟩, ⟨30, none, 1, none⟩] hc69 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨72, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 72 hc70 hc71 (by decide) hok70 hok71

def hc67 : HCert := HCert.splitP 4 71 hc68 hc69
theorem hok67 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨71, none, 1, none⟩, ⟨30, none, 1, none⟩] hc67 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨71, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 71 hc68 hc69 (by decide) hok68 hok69

def hc65 : HCert := HCert.splitP 4 70 hc66 hc67
theorem hok65 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨70, none, 1, none⟩, ⟨30, none, 1, none⟩] hc65 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨70, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 70 hc66 hc67 (by decide) hok66 hok67

def hc63 : HCert := HCert.splitP 4 69 hc64 hc65
theorem hok63 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨67, none, 1, none⟩, ⟨30, none, 1, none⟩] hc63 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨67, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 69 hc64 hc65 (by decide) hok64 hok65

def hc61 : HCert := HCert.splitP 4 66 hc62 hc63
theorem hok61 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨66, none, 1, none⟩, ⟨30, none, 1, none⟩] hc61 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨66, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 66 hc62 hc63 (by decide) hok62 hok63

def hc59 : HCert := HCert.splitP 4 65 hc60 hc61
theorem hok59 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨61, none, 1, none⟩, ⟨30, none, 1, none⟩] hc59 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨61, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 65 hc60 hc61 (by decide) hok60 hok61

def hc57 : HCert := HCert.splitP 4 60 hc58 hc59
theorem hok57 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, none, 1, none⟩, ⟨30, none, 1, none⟩] hc57 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨60, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 60 hc58 hc59 (by decide) hok58 hok59

def hc55 : HCert := HCert.splitP 4 59 hc56 hc57
theorem hok55 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨59, none, 1, none⟩, ⟨30, none, 1, none⟩] hc55 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨59, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 59 hc56 hc57 (by decide) hok56 hok57

def hc53 : HCert := HCert.splitP 4 58 hc54 hc55
theorem hok53 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨58, none, 1, none⟩, ⟨30, none, 1, none⟩] hc53 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨58, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 58 hc54 hc55 (by decide) hok54 hok55

def hc51 : HCert := HCert.splitP 4 57 hc52 hc53
theorem hok51 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨53, none, 1, none⟩, ⟨30, none, 1, none⟩] hc51 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨53, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 57 hc52 hc53 (by decide) hok52 hok53

def hc49 : HCert := HCert.splitP 4 52 hc50 hc51
theorem hok49 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, none, 1, none⟩, ⟨30, none, 1, none⟩] hc49 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨52, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 52 hc50 hc51 (by decide) hok50 hok51

def hc47 : HCert := HCert.splitP 4 51 hc48 hc49
theorem hok47 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨47, none, 1, none⟩, ⟨30, none, 1, none⟩] hc47 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨47, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 51 hc48 hc49 (by decide) hok48 hok49

def hc45 : HCert := HCert.splitP 4 46 hc46 hc47
theorem hok45 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨46, none, 1, none⟩, ⟨30, none, 1, none⟩] hc45 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨46, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 46 hc46 hc47 (by decide) hok46 hok47

def hc43 : HCert := HCert.splitP 4 45 hc44 hc45
theorem hok43 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨43, none, 1, none⟩, ⟨30, none, 1, none⟩] hc43 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨43, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 45 hc44 hc45 (by decide) hok44 hok45

def hc41 : HCert := HCert.splitP 4 42 hc42 hc43
theorem hok41 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, none, 1, none⟩, ⟨30, none, 1, none⟩] hc41 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨42, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 42 hc42 hc43 (by decide) hok42 hok43

def hc39 : HCert := HCert.splitP 4 41 hc40 hc41
theorem hok39 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨41, none, 1, none⟩, ⟨30, none, 1, none⟩] hc39 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨41, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 41 hc40 hc41 (by decide) hok40 hok41

def hc37 : HCert := HCert.splitP 4 40 hc38 hc39
theorem hok37 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨40, none, 1, none⟩, ⟨30, none, 1, none⟩] hc37 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨40, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 40 hc38 hc39 (by decide) hok38 hok39

def hc35 : HCert := HCert.splitP 4 39 hc36 hc37
theorem hok35 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨37, none, 1, none⟩, ⟨30, none, 1, none⟩] hc35 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨37, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 39 hc36 hc37 (by decide) hok36 hok37

def hc33 : HCert := HCert.splitP 4 36 hc34 hc35
theorem hok33 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨36, none, 1, none⟩, ⟨30, none, 1, none⟩] hc33 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨36, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 36 hc34 hc35 (by decide) hok34 hok35

def hc31 : HCert := HCert.splitP 4 35 hc32 hc33
theorem hok31 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨31, none, 1, none⟩, ⟨30, none, 1, none⟩] hc31 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨31, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 35 hc32 hc33 (by decide) hok32 hok33

def hc29 : HCert := HCert.splitP 4 30 hc30 hc31
theorem hok29 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, none, 1, none⟩, ⟨30, none, 1, none⟩] hc29 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨30, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 30 hc30 hc31 (by decide) hok30 hok31

def hc27 : HCert := HCert.splitP 4 29 hc28 hc29
theorem hok27 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨29, none, 1, none⟩, ⟨30, none, 1, none⟩] hc27 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨29, none, 1, none⟩, ⟨30, none, 1, none⟩] 4 29 hc28 hc29 (by decide) hok28 hok29

def hc26 : HCert := HCert.tight 4 hc27
theorem hok26 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨29, none, 1, none⟩, ⟨13, none, 1, none⟩] hc26 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨29, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc27 (by decide) hok27

def hc25 : HCert := HCert.tight 3 hc26
theorem hok25 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc25 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, (some 28), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc26 (by decide) hok26

def hc458 : HCert := HCert.splitE 3 6 hc459 hc460
theorem hok458 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc458 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 3 6 hc459 hc460 (by decide) hok459 hok460

def hc456 : HCert := HCert.splitE 2 7 hc457 hc458
theorem hok456 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 7, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc456 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 7, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 2 7 hc457 hc458 (by decide) hok457 hok458

def hc454 : HCert := HCert.splitE 2 6 hc455 hc456
theorem hok454 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc454 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 2 6 hc455 hc456 (by decide) hok455 hok456

def hc452 : HCert := HCert.splitE 1 7 hc453 hc454
theorem hok452 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 7, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc452 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 7, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 1 7 hc453 hc454 (by decide) hok453 hok454

def hc450 : HCert := HCert.splitE 1 6 hc451 hc452
theorem hok450 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc450 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 1 6 hc451 hc452 (by decide) hok451 hok452

def hc448 : HCert := HCert.splitE 0 7 hc449 hc450
theorem hok448 : checkH holes [⟨2, (some 2), 7, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc448 = true :=
  @splitE_okH holes [⟨2, (some 2), 7, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 0 7 hc449 hc450 (by decide) hok449 hok450

def hc446 : HCert := HCert.splitE 0 6 hc447 hc448
theorem hok446 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc446 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 6, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 0 6 hc447 hc448 (by decide) hok447 hok448

def hc444 : HCert := HCert.splitE 3 5 hc445 hc446
theorem hok444 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 5, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc444 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 5, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 3 5 hc445 hc446 (by decide) hok445 hok446

def hc442 : HCert := HCert.splitE 3 4 hc443 hc444
theorem hok442 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc442 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 3 4 hc443 hc444 (by decide) hok443 hok444

def hc440 : HCert := HCert.splitE 2 5 hc441 hc442
theorem hok440 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 5, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc440 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 5, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 2 5 hc441 hc442 (by decide) hok441 hok442

def hc438 : HCert := HCert.splitE 2 4 hc439 hc440
theorem hok438 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc438 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 2 4 hc439 hc440 (by decide) hok439 hok440

def hc436 : HCert := HCert.splitE 1 5 hc437 hc438
theorem hok436 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 5, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc436 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 5, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 1 5 hc437 hc438 (by decide) hok437 hok438

def hc434 : HCert := HCert.splitE 1 4 hc435 hc436
theorem hok434 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc434 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 1 4 hc435 hc436 (by decide) hok435 hok436

def hc432 : HCert := HCert.splitE 0 5 hc433 hc434
theorem hok432 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc432 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 0 5 hc433 hc434 (by decide) hok433 hok434

def hc430 : HCert := HCert.splitE 0 4 hc431 hc432
theorem hok430 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc430 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 4, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 0 4 hc431 hc432 (by decide) hok431 hok432

def hc428 : HCert := HCert.splitE 3 3 hc429 hc430
theorem hok428 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 3, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc428 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 3, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 3 3 hc429 hc430 (by decide) hok429 hok430

def hc426 : HCert := HCert.splitE 3 2 hc427 hc428
theorem hok426 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc426 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 3 2 hc427 hc428 (by decide) hok427 hok428

def hc424 : HCert := HCert.splitE 2 3 hc425 hc426
theorem hok424 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 3, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc424 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 3, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 2 3 hc425 hc426 (by decide) hok425 hok426

def hc422 : HCert := HCert.splitE 2 2 hc423 hc424
theorem hok422 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc422 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 2 2 hc423 hc424 (by decide) hok423 hok424

def hc420 : HCert := HCert.splitE 1 3 hc421 hc422
theorem hok420 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc420 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 1 3 hc421 hc422 (by decide) hok421 hok422

def hc418 : HCert := HCert.splitE 1 2 hc419 hc420
theorem hok418 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc418 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 1 2 hc419 hc420 (by decide) hok419 hok420

def hc416 : HCert := HCert.splitE 0 3 hc417 hc418
theorem hok416 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc416 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 0 3 hc417 hc418 (by decide) hok417 hok418

def hc414 : HCert := HCert.splitE 0 2 hc415 hc416
theorem hok414 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc414 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 2, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 0 2 hc415 hc416 (by decide) hok415 hok416

def hc412 : HCert := HCert.splitE 3 1 hc413 hc414
theorem hok412 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc412 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 3 1 hc413 hc414 (by decide) hok413 hok414

def hc410 : HCert := HCert.splitE 2 1 hc411 hc412
theorem hok410 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc410 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 2 1 hc411 hc412 (by decide) hok411 hok412

def hc408 : HCert := HCert.splitE 1 1 hc409 hc410
theorem hok408 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc408 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 1 1 hc409 hc410 (by decide) hok409 hok410

def hc406 : HCert := HCert.splitE 0 1 hc407 hc408
theorem hok406 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] hc406 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨40, none, 1, none⟩] 0 1 hc407 hc408 (by decide) hok407 hok408

def hc404 : HCert := HCert.splitP 5 39 hc405 hc406
theorem hok404 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨37, none, 1, none⟩] hc404 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨37, none, 1, none⟩] 5 39 hc405 hc406 (by decide) hok405 hok406

def hc403 : HCert := HCert.tight 4 hc404
theorem hok403 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨32, none, 1, none⟩] hc403 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨36, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 hc404 (by decide) hok404

def hc401 : HCert := HCert.splitP 4 35 hc402 hc403
theorem hok401 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, none, 1, none⟩, ⟨32, none, 1, none⟩] hc401 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, none, 1, none⟩, ⟨32, none, 1, none⟩] 4 35 hc402 hc403 (by decide) hok402 hok403

def hc400 : HCert := HCert.tight 4 hc401
theorem hok400 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, none, 1, none⟩, ⟨13, none, 1, none⟩] hc400 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨31, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 hc401 (by decide) hok401

def hc399 : HCert := HCert.tight 3 hc400
theorem hok399 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc399 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, (some 30), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 hc400 (by decide) hok400

def hc467 : HCert := HCert.splitP 3 40 hc468 hc469
theorem hok467 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨40, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc467 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨40, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 40 hc468 hc469 (by decide) hok468 hok469

def hc465 : HCert := HCert.splitP 3 39 hc466 hc467
theorem hok465 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨37, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc465 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨37, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 39 hc466 hc467 (by decide) hok466 hok467

def hc463 : HCert := HCert.splitP 3 36 hc464 hc465
theorem hok463 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨36, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc463 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨36, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 36 hc464 hc465 (by decide) hok464 hok465

def hc461 : HCert := HCert.splitP 3 35 hc462 hc463
theorem hok461 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨31, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc461 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨31, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 35 hc462 hc463 (by decide) hok462 hok463

def hc398 : HCert := HCert.splitP 3 30 hc399 hc461
theorem hok398 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc398 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨30, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 30 hc399 hc461 (by decide) hok399 hok461

def hc396 : HCert := HCert.splitP 3 29 hc397 hc398
theorem hok396 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨29, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc396 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨29, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 29 hc397 hc398 (by decide) hok397 hok398

def hc24 : HCert := HCert.splitP 3 28 hc25 hc396
theorem hok24 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc24 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨28, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 28 hc25 hc396 (by decide) hok25 hok396

def hc22 : HCert := HCert.splitP 3 27 hc23 hc24
theorem hok22 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨23, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc22 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨23, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 27 hc23 hc24 (by decide) hok23 hok24

def hc20 : HCert := HCert.splitP 3 22 hc21 hc22
theorem hok20 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨22, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc20 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨22, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 22 hc21 hc22 (by decide) hok21 hok22

def hc18 : HCert := HCert.splitP 3 21 hc19 hc20
theorem hok18 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨19, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc18 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨19, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 21 hc19 hc20 (by decide) hok19 hok20

def hc16 : HCert := HCert.splitP 3 18 hc17 hc18
theorem hok16 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨18, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc16 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨18, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 18 hc17 hc18 (by decide) hok17 hok18

def hc14 : HCert := HCert.splitP 3 17 hc15 hc16
theorem hok14 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨17, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc14 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨17, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 17 hc15 hc16 (by decide) hok15 hok16

def hc12 : HCert := HCert.splitP 3 16 hc13 hc14
theorem hok12 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨16, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc12 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨16, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 16 hc13 hc14 (by decide) hok13 hok14

def hc10 : HCert := HCert.splitP 3 15 hc11 hc12
theorem hok10 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨13, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc10 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨13, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 15 hc11 hc12 (by decide) hok11 hok12

def hc8 : HCert := HCert.splitP 3 12 hc9 hc10
theorem hok8 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc8 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 12 hc9 hc10 (by decide) hok9 hok10

def hc6 : HCert := HCert.splitP 3 11 hc7 hc8
theorem hok6 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] hc6 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 3 11 hc7 hc8 (by decide) hok7 hok8

def hc5 : HCert := HCert.tight 4 hc6
theorem hok5 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨10, none, 1, none⟩] hc5 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨10, none, 1, none⟩] 4 hc6 (by decide) hok6

def hc4 : HCert := HCert.tight 3 hc5
theorem hok4 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc4 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 3 hc5 (by decide) hok5

def hc3 : HCert := HCert.tight 2 hc4
theorem hok3 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc3 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 2 hc4 (by decide) hok4

def hc788 : HCert := HCert.tight 4 hc789
theorem hok788 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨18, none, 1, none⟩] hc788 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨18, none, 1, none⟩] 4 hc789 (by decide) hok789

def hc793 : HCert := HCert.tight 4 hc794
theorem hok793 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨18, none, 1, none⟩] hc793 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨18, none, 1, none⟩] 4 hc794 (by decide) hok794

def hc798 : HCert := HCert.tight 4 hc799
theorem hok798 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨18, none, 1, none⟩] hc798 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨18, none, 1, none⟩] 4 hc799 (by decide) hok799

def hc876 : HCert := HCert.splitP 5 25943 hc877 hc878
theorem hok876 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨22246, (some 29640), 1, none⟩] hc876 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨22246, (some 29640), 1, none⟩] 5 25943 hc877 hc878 (by decide) hok877 hok878

def hc874 : HCert := HCert.splitP 5 22245 hc875 hc876
theorem hok874 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨22234, (some 29640), 1, none⟩] hc874 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨22234, (some 29640), 1, none⟩] 5 22245 hc875 hc876 (by decide) hok875 hok876

def hc872 : HCert := HCert.splitP 5 22233 hc873 hc874
theorem hok872 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨14826, (some 29640), 1, none⟩] hc872 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨14826, (some 29640), 1, none⟩] 5 22233 hc873 hc874 (by decide) hok873 hok874

def hc871 : HCert := HCert.splitP 5 29640 hc872 hc879
theorem hok871 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨14826, (some 29653), 1, none⟩] hc871 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨14826, (some 29653), 1, none⟩] 5 29640 hc872 hc879 (by decide) hok872 hok879

def hc870 : HCert := HCert.splitP 5 29653 hc871 hc880
theorem hok870 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨14826, none, 1, none⟩] hc870 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨14826, none, 1, none⟩] 5 29653 hc871 hc880 (by decide) hok871 hok880

def hc868 : HCert := HCert.splitP 5 14825 hc869 hc870
theorem hok868 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨14822, none, 1, none⟩] hc868 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨14822, none, 1, none⟩] 5 14825 hc869 hc870 (by decide) hok869 hok870

def hc866 : HCert := HCert.splitP 5 14821 hc867 hc868
theorem hok866 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨7410, none, 1, none⟩] hc866 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨7410, none, 1, none⟩] 5 14821 hc867 hc868 (by decide) hok867 hok868

def hc864 : HCert := HCert.splitP 5 7409 hc865 hc866
theorem hok864 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨7394, none, 1, none⟩] hc864 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨7394, none, 1, none⟩] 5 7409 hc865 hc866 (by decide) hok865 hok866

def hc862 : HCert := HCert.splitP 5 7393 hc863 hc864
theorem hok862 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨3696, none, 1, none⟩] hc862 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨3696, none, 1, none⟩] 5 7393 hc863 hc864 (by decide) hok863 hok864

def hc860 : HCert := HCert.splitP 5 3695 hc861 hc862
theorem hok860 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨3694, none, 1, none⟩] hc860 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨3694, none, 1, none⟩] 5 3695 hc861 hc862 (by decide) hok861 hok862

def hc858 : HCert := HCert.splitP 5 3693 hc859 hc860
theorem hok858 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨1846, none, 1, none⟩] hc858 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨1846, none, 1, none⟩] 5 3693 hc859 hc860 (by decide) hok859 hok860

def hc856 : HCert := HCert.splitP 5 1845 hc857 hc858
theorem hok856 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨1838, none, 1, none⟩] hc856 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨1838, none, 1, none⟩] 5 1845 hc857 hc858 (by decide) hok857 hok858

def hc854 : HCert := HCert.splitP 5 1837 hc855 hc856
theorem hok854 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨918, none, 1, none⟩] hc854 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨918, none, 1, none⟩] 5 1837 hc855 hc856 (by decide) hok855 hok856

def hc852 : HCert := HCert.splitP 5 917 hc853 hc854
theorem hok852 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨914, none, 1, none⟩] hc852 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨914, none, 1, none⟩] 5 917 hc853 hc854 (by decide) hok853 hok854

def hc850 : HCert := HCert.splitP 5 913 hc851 hc852
theorem hok850 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨456, none, 1, none⟩] hc850 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 8, none⟩, ⟨456, none, 1, none⟩] 5 913 hc851 hc852 (by decide) hok851 hok852

def hc848 : HCert := HCert.splitE 4 7 hc849 hc850
theorem hok848 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 7, none⟩, ⟨456, none, 1, none⟩] hc848 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 7, none⟩, ⟨456, none, 1, none⟩] 4 7 hc849 hc850 (by decide) hok849 hok850

def hc846 : HCert := HCert.splitE 4 6 hc847 hc848
theorem hok846 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 6, none⟩, ⟨456, none, 1, none⟩] hc846 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 6, none⟩, ⟨456, none, 1, none⟩] 4 6 hc847 hc848 (by decide) hok847 hok848

def hc844 : HCert := HCert.splitE 1 7 hc845 hc846
theorem hok844 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 7, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 6, none⟩, ⟨456, none, 1, none⟩] hc844 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 7, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 6, none⟩, ⟨456, none, 1, none⟩] 1 7 hc845 hc846 (by decide) hok845 hok846

def hc842 : HCert := HCert.splitE 1 6 hc843 hc844
theorem hok842 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 6, none⟩, ⟨456, none, 1, none⟩] hc842 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 6, none⟩, ⟨456, none, 1, none⟩] 1 6 hc843 hc844 (by decide) hok843 hok844

def hc840 : HCert := HCert.splitE 0 7 hc841 hc842
theorem hok840 : checkH holes [⟨2, (some 2), 7, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 6, none⟩, ⟨456, none, 1, none⟩] hc840 = true :=
  @splitE_okH holes [⟨2, (some 2), 7, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 6, none⟩, ⟨456, none, 1, none⟩] 0 7 hc841 hc842 (by decide) hok841 hok842

def hc838 : HCert := HCert.splitE 0 6 hc839 hc840
theorem hok838 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 6, none⟩, ⟨456, none, 1, none⟩] hc838 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 6, none⟩, ⟨456, none, 1, none⟩] 0 6 hc839 hc840 (by decide) hok839 hok840

def hc836 : HCert := HCert.splitE 4 5 hc837 hc838
theorem hok836 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 5, none⟩, ⟨456, none, 1, none⟩] hc836 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 5, none⟩, ⟨456, none, 1, none⟩] 4 5 hc837 hc838 (by decide) hok837 hok838

def hc834 : HCert := HCert.splitE 4 4 hc835 hc836
theorem hok834 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 4, none⟩, ⟨456, none, 1, none⟩] hc834 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 4, none⟩, ⟨456, none, 1, none⟩] 4 4 hc835 hc836 (by decide) hok835 hok836

def hc832 : HCert := HCert.splitE 1 5 hc833 hc834
theorem hok832 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 5, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 4, none⟩, ⟨456, none, 1, none⟩] hc832 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 5, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 4, none⟩, ⟨456, none, 1, none⟩] 1 5 hc833 hc834 (by decide) hok833 hok834

def hc830 : HCert := HCert.splitE 1 4 hc831 hc832
theorem hok830 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 4, none⟩, ⟨456, none, 1, none⟩] hc830 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 4, none⟩, ⟨456, none, 1, none⟩] 1 4 hc831 hc832 (by decide) hok831 hok832

def hc828 : HCert := HCert.splitE 0 5 hc829 hc830
theorem hok828 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 4, none⟩, ⟨456, none, 1, none⟩] hc828 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 4, none⟩, ⟨456, none, 1, none⟩] 0 5 hc829 hc830 (by decide) hok829 hok830

def hc826 : HCert := HCert.splitE 0 4 hc827 hc828
theorem hok826 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 4, none⟩, ⟨456, none, 1, none⟩] hc826 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 4, none⟩, ⟨456, none, 1, none⟩] 0 4 hc827 hc828 (by decide) hok827 hok828

def hc824 : HCert := HCert.splitE 4 3 hc825 hc826
theorem hok824 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 3, none⟩, ⟨456, none, 1, none⟩] hc824 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 3, none⟩, ⟨456, none, 1, none⟩] 4 3 hc825 hc826 (by decide) hok825 hok826

def hc822 : HCert := HCert.splitE 4 2 hc823 hc824
theorem hok822 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 2, none⟩, ⟨456, none, 1, none⟩] hc822 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 2, none⟩, ⟨456, none, 1, none⟩] 4 2 hc823 hc824 (by decide) hok823 hok824

def hc820 : HCert := HCert.splitE 1 3 hc821 hc822
theorem hok820 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 2, none⟩, ⟨456, none, 1, none⟩] hc820 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 2, none⟩, ⟨456, none, 1, none⟩] 1 3 hc821 hc822 (by decide) hok821 hok822

def hc818 : HCert := HCert.splitE 1 2 hc819 hc820
theorem hok818 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 2, none⟩, ⟨456, none, 1, none⟩] hc818 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 2, none⟩, ⟨456, none, 1, none⟩] 1 2 hc819 hc820 (by decide) hok819 hok820

def hc816 : HCert := HCert.splitE 0 3 hc817 hc818
theorem hok816 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 2, none⟩, ⟨456, none, 1, none⟩] hc816 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 2, none⟩, ⟨456, none, 1, none⟩] 0 3 hc817 hc818 (by decide) hok817 hok818

def hc814 : HCert := HCert.splitE 0 2 hc815 hc816
theorem hok814 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 2, none⟩, ⟨456, none, 1, none⟩] hc814 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 2, none⟩, ⟨456, none, 1, none⟩] 0 2 hc815 hc816 (by decide) hok815 hok816

def hc812 : HCert := HCert.splitE 4 1 hc813 hc814
theorem hok812 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 1, none⟩, ⟨456, none, 1, none⟩] hc812 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨448, (some 448), 1, none⟩, ⟨456, none, 1, none⟩] 4 1 hc813 hc814 (by decide) hok813 hok814

def hc811 : HCert := HCert.splitE 3 1 hc812 hc881
theorem hok811 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, none⟩, ⟨448, (some 448), 1, none⟩, ⟨456, none, 1, none⟩] hc811 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, none⟩, ⟨448, (some 448), 1, none⟩, ⟨456, none, 1, none⟩] 3 1 hc812 hc881 (by decide) hok812 hok881

def hc810 : HCert := HCert.splitE 2 1 hc811 hc882
theorem hok810 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨448, (some 448), 1, none⟩, ⟨456, none, 1, none⟩] hc810 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨448, (some 448), 1, none⟩, ⟨456, none, 1, none⟩] 2 1 hc811 hc882 (by decide) hok811 hok882

def hc808 : HCert := HCert.splitE 1 1 hc809 hc810
theorem hok808 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨448, (some 448), 1, none⟩, ⟨456, none, 1, none⟩] hc808 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨448, (some 448), 1, none⟩, ⟨456, none, 1, none⟩] 1 1 hc809 hc810 (by decide) hok809 hok810

def hc806 : HCert := HCert.splitE 0 1 hc807 hc808
theorem hok806 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨448, (some 448), 1, none⟩, ⟨456, none, 1, none⟩] hc806 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨448, (some 448), 1, none⟩, ⟨456, none, 1, none⟩] 0 1 hc807 hc808 (by decide) hok807 hok808

def hc804 : HCert := HCert.splitP 5 455 hc805 hc806
theorem hok804 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨448, (some 448), 1, none⟩, ⟨449, none, 1, none⟩] hc804 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨448, (some 448), 1, none⟩, ⟨449, none, 1, none⟩] 5 455 hc805 hc806 (by decide) hok805 hok806

def hc803 : HCert := HCert.tight 4 hc804
theorem hok803 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨448, (some 448), 1, none⟩, ⟨18, none, 1, none⟩] hc803 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨448, (some 448), 1, none⟩, ⟨18, none, 1, none⟩] 4 hc804 (by decide) hok804

def hc917 : HCert := HCert.splitE 4 4 hc918 hc919
theorem hok917 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 4, none⟩, ⟨460, none, 1, none⟩] hc917 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 4, none⟩, ⟨460, none, 1, none⟩] 4 4 hc918 hc919 (by decide) hok918 hok919

def hc915 : HCert := HCert.splitE 1 5 hc916 hc917
theorem hok915 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 5, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 4, none⟩, ⟨460, none, 1, none⟩] hc915 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 5, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 4, none⟩, ⟨460, none, 1, none⟩] 1 5 hc916 hc917 (by decide) hok916 hok917

def hc913 : HCert := HCert.splitE 1 4 hc914 hc915
theorem hok913 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 4, none⟩, ⟨460, none, 1, none⟩] hc913 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 4, none⟩, ⟨460, none, 1, none⟩] 1 4 hc914 hc915 (by decide) hok914 hok915

def hc911 : HCert := HCert.splitE 0 5 hc912 hc913
theorem hok911 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 4, none⟩, ⟨460, none, 1, none⟩] hc911 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 4, none⟩, ⟨460, none, 1, none⟩] 0 5 hc912 hc913 (by decide) hok912 hok913

def hc909 : HCert := HCert.splitE 0 4 hc910 hc911
theorem hok909 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 4, none⟩, ⟨460, none, 1, none⟩] hc909 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 4, none⟩, ⟨460, none, 1, none⟩] 0 4 hc910 hc911 (by decide) hok910 hok911

def hc907 : HCert := HCert.splitE 4 3 hc908 hc909
theorem hok907 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 3, none⟩, ⟨460, none, 1, none⟩] hc907 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 3, none⟩, ⟨460, none, 1, none⟩] 4 3 hc908 hc909 (by decide) hok908 hok909

def hc905 : HCert := HCert.splitE 4 2 hc906 hc907
theorem hok905 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 2, none⟩, ⟨460, none, 1, none⟩] hc905 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 2, none⟩, ⟨460, none, 1, none⟩] 4 2 hc906 hc907 (by decide) hok906 hok907

def hc903 : HCert := HCert.splitE 1 3 hc904 hc905
theorem hok903 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 2, none⟩, ⟨460, none, 1, none⟩] hc903 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 2, none⟩, ⟨460, none, 1, none⟩] 1 3 hc904 hc905 (by decide) hok904 hok905

def hc901 : HCert := HCert.splitE 1 2 hc902 hc903
theorem hok901 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 2, none⟩, ⟨460, none, 1, none⟩] hc901 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 2, none⟩, ⟨460, none, 1, none⟩] 1 2 hc902 hc903 (by decide) hok902 hok903

def hc899 : HCert := HCert.splitE 0 3 hc900 hc901
theorem hok899 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 2, none⟩, ⟨460, none, 1, none⟩] hc899 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 2, none⟩, ⟨460, none, 1, none⟩] 0 3 hc900 hc901 (by decide) hok900 hok901

def hc897 : HCert := HCert.splitE 0 2 hc898 hc899
theorem hok897 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 2, none⟩, ⟨460, none, 1, none⟩] hc897 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 2, none⟩, ⟨460, none, 1, none⟩] 0 2 hc898 hc899 (by decide) hok898 hok899

def hc895 : HCert := HCert.splitE 4 1 hc896 hc897
theorem hok895 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 1, none⟩, ⟨460, none, 1, none⟩] hc895 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨456, (some 456), 1, none⟩, ⟨460, none, 1, none⟩] 4 1 hc896 hc897 (by decide) hok896 hok897

def hc894 : HCert := HCert.splitE 3 1 hc895 hc920
theorem hok894 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, none⟩, ⟨456, (some 456), 1, none⟩, ⟨460, none, 1, none⟩] hc894 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, none⟩, ⟨456, (some 456), 1, none⟩, ⟨460, none, 1, none⟩] 3 1 hc895 hc920 (by decide) hok895 hok920

def hc893 : HCert := HCert.splitE 2 1 hc894 hc921
theorem hok893 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨456, (some 456), 1, none⟩, ⟨460, none, 1, none⟩] hc893 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨456, (some 456), 1, none⟩, ⟨460, none, 1, none⟩] 2 1 hc894 hc921 (by decide) hok894 hok921

def hc891 : HCert := HCert.splitE 1 1 hc892 hc893
theorem hok891 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨456, (some 456), 1, none⟩, ⟨460, none, 1, none⟩] hc891 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨456, (some 456), 1, none⟩, ⟨460, none, 1, none⟩] 1 1 hc892 hc893 (by decide) hok892 hok893

def hc889 : HCert := HCert.splitE 0 1 hc890 hc891
theorem hok889 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨456, (some 456), 1, none⟩, ⟨460, none, 1, none⟩] hc889 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨456, (some 456), 1, none⟩, ⟨460, none, 1, none⟩] 0 1 hc890 hc891 (by decide) hok890 hok891

def hc887 : HCert := HCert.splitP 5 459 hc888 hc889
theorem hok887 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨456, (some 456), 1, none⟩, ⟨457, none, 1, none⟩] hc887 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨456, (some 456), 1, none⟩, ⟨457, none, 1, none⟩] 5 459 hc888 hc889 (by decide) hok888 hok889

def hc886 : HCert := HCert.tight 4 hc887
theorem hok886 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨456, (some 456), 1, none⟩, ⟨18, none, 1, none⟩] hc886 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨456, (some 456), 1, none⟩, ⟨18, none, 1, none⟩] 4 hc887 (by decide) hok887

def hc996 : HCert := HCert.splitP 4 586 hc997 hc998
theorem hok996 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨586, none, 1, none⟩, ⟨18, none, 1, none⟩] hc996 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨586, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 586 hc997 hc998 (by decide) hok997 hok998

def hc994 : HCert := HCert.splitP 4 585 hc995 hc996
theorem hok994 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨577, none, 1, none⟩, ⟨18, none, 1, none⟩] hc994 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨577, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 585 hc995 hc996 (by decide) hok995 hok996

def hc992 : HCert := HCert.splitP 4 576 hc993 hc994
theorem hok992 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨576, none, 1, none⟩, ⟨18, none, 1, none⟩] hc992 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨576, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 576 hc993 hc994 (by decide) hok993 hok994

def hc990 : HCert := HCert.splitP 4 575 hc991 hc992
theorem hok990 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨571, none, 1, none⟩, ⟨18, none, 1, none⟩] hc990 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨571, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 575 hc991 hc992 (by decide) hok991 hok992

def hc988 : HCert := HCert.splitP 4 570 hc989 hc990
theorem hok988 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨570, none, 1, none⟩, ⟨18, none, 1, none⟩] hc988 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨570, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 570 hc989 hc990 (by decide) hok989 hok990

def hc986 : HCert := HCert.splitP 4 569 hc987 hc988
theorem hok986 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨569, none, 1, none⟩, ⟨18, none, 1, none⟩] hc986 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨569, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 569 hc987 hc988 (by decide) hok987 hok988

def hc984 : HCert := HCert.splitP 4 568 hc985 hc986
theorem hok984 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨568, none, 1, none⟩, ⟨18, none, 1, none⟩] hc984 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨568, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 568 hc985 hc986 (by decide) hok985 hok986

def hc982 : HCert := HCert.splitP 4 567 hc983 hc984
theorem hok982 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨563, none, 1, none⟩, ⟨18, none, 1, none⟩] hc982 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨563, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 567 hc983 hc984 (by decide) hok983 hok984

def hc980 : HCert := HCert.splitP 4 562 hc981 hc982
theorem hok980 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨562, none, 1, none⟩, ⟨18, none, 1, none⟩] hc980 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨562, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 562 hc981 hc982 (by decide) hok981 hok982

def hc978 : HCert := HCert.splitP 4 561 hc979 hc980
theorem hok978 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨557, none, 1, none⟩, ⟨18, none, 1, none⟩] hc978 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨557, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 561 hc979 hc980 (by decide) hok979 hok980

def hc976 : HCert := HCert.splitP 4 556 hc977 hc978
theorem hok976 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨556, none, 1, none⟩, ⟨18, none, 1, none⟩] hc976 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨556, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 556 hc977 hc978 (by decide) hok977 hok978

def hc974 : HCert := HCert.splitP 4 555 hc975 hc976
theorem hok974 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨547, none, 1, none⟩, ⟨18, none, 1, none⟩] hc974 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨547, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 555 hc975 hc976 (by decide) hok975 hok976

def hc972 : HCert := HCert.splitP 4 546 hc973 hc974
theorem hok972 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨546, none, 1, none⟩, ⟨18, none, 1, none⟩] hc972 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨546, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 546 hc973 hc974 (by decide) hok973 hok974

def hc970 : HCert := HCert.splitP 4 545 hc971 hc972
theorem hok970 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨541, none, 1, none⟩, ⟨18, none, 1, none⟩] hc970 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨541, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 545 hc971 hc972 (by decide) hok971 hok972

def hc968 : HCert := HCert.splitP 4 540 hc969 hc970
theorem hok968 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨540, none, 1, none⟩, ⟨18, none, 1, none⟩] hc968 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨540, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 540 hc969 hc970 (by decide) hok969 hok970

def hc966 : HCert := HCert.splitP 4 539 hc967 hc968
theorem hok966 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨523, none, 1, none⟩, ⟨18, none, 1, none⟩] hc966 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨523, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 539 hc967 hc968 (by decide) hok967 hok968

def hc964 : HCert := HCert.splitP 4 522 hc965 hc966
theorem hok964 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨522, none, 1, none⟩, ⟨18, none, 1, none⟩] hc964 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨522, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 522 hc965 hc966 (by decide) hok965 hok966

def hc962 : HCert := HCert.splitP 4 521 hc963 hc964
theorem hok962 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨521, none, 1, none⟩, ⟨18, none, 1, none⟩] hc962 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨521, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 521 hc963 hc964 (by decide) hok963 hok964

def hc960 : HCert := HCert.splitP 4 520 hc961 hc962
theorem hok960 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨520, none, 1, none⟩, ⟨18, none, 1, none⟩] hc960 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨520, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 520 hc961 hc962 (by decide) hok961 hok962

def hc958 : HCert := HCert.splitP 4 519 hc959 hc960
theorem hok958 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨509, none, 1, none⟩, ⟨18, none, 1, none⟩] hc958 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨509, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 519 hc959 hc960 (by decide) hok959 hok960

def hc956 : HCert := HCert.splitP 4 508 hc957 hc958
theorem hok956 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨508, none, 1, none⟩, ⟨18, none, 1, none⟩] hc956 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨508, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 508 hc957 hc958 (by decide) hok957 hok958

def hc954 : HCert := HCert.splitP 4 507 hc955 hc956
theorem hok954 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨503, none, 1, none⟩, ⟨18, none, 1, none⟩] hc954 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨503, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 507 hc955 hc956 (by decide) hok955 hok956

def hc952 : HCert := HCert.splitP 4 502 hc953 hc954
theorem hok952 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨502, none, 1, none⟩, ⟨18, none, 1, none⟩] hc952 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨502, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 502 hc953 hc954 (by decide) hok953 hok954

def hc950 : HCert := HCert.splitP 4 501 hc951 hc952
theorem hok950 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨499, none, 1, none⟩, ⟨18, none, 1, none⟩] hc950 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨499, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 501 hc951 hc952 (by decide) hok951 hok952

def hc948 : HCert := HCert.splitP 4 498 hc949 hc950
theorem hok948 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨498, none, 1, none⟩, ⟨18, none, 1, none⟩] hc948 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨498, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 498 hc949 hc950 (by decide) hok949 hok950

def hc946 : HCert := HCert.splitP 4 497 hc947 hc948
theorem hok946 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨491, none, 1, none⟩, ⟨18, none, 1, none⟩] hc946 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨491, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 497 hc947 hc948 (by decide) hok947 hok948

def hc944 : HCert := HCert.splitP 4 490 hc945 hc946
theorem hok944 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨490, none, 1, none⟩, ⟨18, none, 1, none⟩] hc944 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨490, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 490 hc945 hc946 (by decide) hok945 hok946

def hc942 : HCert := HCert.splitP 4 489 hc943 hc944
theorem hok942 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨487, none, 1, none⟩, ⟨18, none, 1, none⟩] hc942 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨487, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 489 hc943 hc944 (by decide) hok943 hok944

def hc940 : HCert := HCert.splitP 4 486 hc941 hc942
theorem hok940 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨486, none, 1, none⟩, ⟨18, none, 1, none⟩] hc940 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨486, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 486 hc941 hc942 (by decide) hok941 hok942

def hc938 : HCert := HCert.splitP 4 485 hc939 hc940
theorem hok938 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨479, none, 1, none⟩, ⟨18, none, 1, none⟩] hc938 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨479, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 485 hc939 hc940 (by decide) hok939 hok940

def hc936 : HCert := HCert.splitP 4 478 hc937 hc938
theorem hok936 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨478, none, 1, none⟩, ⟨18, none, 1, none⟩] hc936 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨478, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 478 hc937 hc938 (by decide) hok937 hok938

def hc934 : HCert := HCert.splitP 4 477 hc935 hc936
theorem hok934 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨467, none, 1, none⟩, ⟨18, none, 1, none⟩] hc934 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨467, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 477 hc935 hc936 (by decide) hok935 hok936

def hc932 : HCert := HCert.splitP 4 466 hc933 hc934
theorem hok932 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨466, none, 1, none⟩, ⟨18, none, 1, none⟩] hc932 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨466, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 466 hc933 hc934 (by decide) hok933 hok934

def hc930 : HCert := HCert.splitP 4 465 hc931 hc932
theorem hok930 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨463, none, 1, none⟩, ⟨18, none, 1, none⟩] hc930 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨463, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 465 hc931 hc932 (by decide) hok931 hok932

def hc928 : HCert := HCert.splitP 4 462 hc929 hc930
theorem hok928 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨462, none, 1, none⟩, ⟨18, none, 1, none⟩] hc928 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨462, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 462 hc929 hc930 (by decide) hok929 hok930

def hc926 : HCert := HCert.splitP 4 461 hc927 hc928
theorem hok926 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨461, none, 1, none⟩, ⟨18, none, 1, none⟩] hc926 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨461, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 461 hc927 hc928 (by decide) hok927 hok928

def hc924 : HCert := HCert.splitP 4 460 hc925 hc926
theorem hok924 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨460, none, 1, none⟩, ⟨18, none, 1, none⟩] hc924 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨460, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 460 hc925 hc926 (by decide) hok925 hok926

def hc922 : HCert := HCert.splitP 4 459 hc923 hc924
theorem hok922 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨457, none, 1, none⟩, ⟨18, none, 1, none⟩] hc922 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨457, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 459 hc923 hc924 (by decide) hok923 hok924

def hc885 : HCert := HCert.splitP 4 456 hc886 hc922
theorem hok885 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨456, none, 1, none⟩, ⟨18, none, 1, none⟩] hc885 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨456, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 456 hc886 hc922 (by decide) hok886 hok922

def hc883 : HCert := HCert.splitP 4 455 hc884 hc885
theorem hok883 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨449, none, 1, none⟩, ⟨18, none, 1, none⟩] hc883 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨449, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 455 hc884 hc885 (by decide) hok884 hok885

def hc802 : HCert := HCert.splitP 4 448 hc803 hc883
theorem hok802 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨448, none, 1, none⟩, ⟨18, none, 1, none⟩] hc802 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨448, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 448 hc803 hc883 (by decide) hok803 hok883

def hc800 : HCert := HCert.splitP 4 447 hc801 hc802
theorem hok800 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨443, none, 1, none⟩, ⟨18, none, 1, none⟩] hc800 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨443, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 447 hc801 hc802 (by decide) hok801 hok802

def hc797 : HCert := HCert.splitP 4 442 hc798 hc800
theorem hok797 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨442, none, 1, none⟩, ⟨18, none, 1, none⟩] hc797 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨442, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 442 hc798 hc800 (by decide) hok798 hok800

def hc795 : HCert := HCert.splitP 4 441 hc796 hc797
theorem hok795 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨439, none, 1, none⟩, ⟨18, none, 1, none⟩] hc795 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨439, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 441 hc796 hc797 (by decide) hok796 hok797

def hc792 : HCert := HCert.splitP 4 438 hc793 hc795
theorem hok792 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨438, none, 1, none⟩, ⟨18, none, 1, none⟩] hc792 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨438, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 438 hc793 hc795 (by decide) hok793 hok795

def hc790 : HCert := HCert.splitP 4 437 hc791 hc792
theorem hok790 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨433, none, 1, none⟩, ⟨18, none, 1, none⟩] hc790 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨433, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 437 hc791 hc792 (by decide) hok791 hok792

def hc787 : HCert := HCert.splitP 4 432 hc788 hc790
theorem hok787 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨432, none, 1, none⟩, ⟨18, none, 1, none⟩] hc787 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨432, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 432 hc788 hc790 (by decide) hok788 hok790

def hc785 : HCert := HCert.splitP 4 431 hc786 hc787
theorem hok785 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨431, none, 1, none⟩, ⟨18, none, 1, none⟩] hc785 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨431, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 431 hc786 hc787 (by decide) hok786 hok787

def hc783 : HCert := HCert.splitP 4 430 hc784 hc785
theorem hok783 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨430, none, 1, none⟩, ⟨18, none, 1, none⟩] hc783 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨430, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 430 hc784 hc785 (by decide) hok784 hok785

def hc781 : HCert := HCert.splitP 4 429 hc782 hc783
theorem hok781 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨421, none, 1, none⟩, ⟨18, none, 1, none⟩] hc781 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨421, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 429 hc782 hc783 (by decide) hok782 hok783

def hc779 : HCert := HCert.splitP 4 420 hc780 hc781
theorem hok779 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨420, none, 1, none⟩, ⟨18, none, 1, none⟩] hc779 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨420, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 420 hc780 hc781 (by decide) hok780 hok781

def hc777 : HCert := HCert.splitP 4 419 hc778 hc779
theorem hok777 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨419, none, 1, none⟩, ⟨18, none, 1, none⟩] hc777 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨419, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 419 hc778 hc779 (by decide) hok778 hok779

def hc775 : HCert := HCert.splitP 4 418 hc776 hc777
theorem hok775 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨418, none, 1, none⟩, ⟨18, none, 1, none⟩] hc775 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨418, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 418 hc776 hc777 (by decide) hok776 hok777

def hc773 : HCert := HCert.splitP 4 417 hc774 hc775
theorem hok773 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨409, none, 1, none⟩, ⟨18, none, 1, none⟩] hc773 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨409, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 417 hc774 hc775 (by decide) hok774 hok775

def hc771 : HCert := HCert.splitP 4 408 hc772 hc773
theorem hok771 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨408, none, 1, none⟩, ⟨18, none, 1, none⟩] hc771 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨408, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 408 hc772 hc773 (by decide) hok772 hok773

def hc769 : HCert := HCert.splitP 4 407 hc770 hc771
theorem hok769 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨401, none, 1, none⟩, ⟨18, none, 1, none⟩] hc769 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨401, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 407 hc770 hc771 (by decide) hok770 hok771

def hc767 : HCert := HCert.splitP 4 400 hc768 hc769
theorem hok767 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨400, none, 1, none⟩, ⟨18, none, 1, none⟩] hc767 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨400, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 400 hc768 hc769 (by decide) hok768 hok769

def hc765 : HCert := HCert.splitP 4 399 hc766 hc767
theorem hok765 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨397, none, 1, none⟩, ⟨18, none, 1, none⟩] hc765 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨397, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 399 hc766 hc767 (by decide) hok766 hok767

def hc763 : HCert := HCert.splitP 4 396 hc764 hc765
theorem hok763 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨396, none, 1, none⟩, ⟨18, none, 1, none⟩] hc763 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨396, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 396 hc764 hc765 (by decide) hok764 hok765

def hc761 : HCert := HCert.splitP 4 395 hc762 hc763
theorem hok761 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨389, none, 1, none⟩, ⟨18, none, 1, none⟩] hc761 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨389, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 395 hc762 hc763 (by decide) hok762 hok763

def hc759 : HCert := HCert.splitP 4 388 hc760 hc761
theorem hok759 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨388, none, 1, none⟩, ⟨18, none, 1, none⟩] hc759 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨388, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 388 hc760 hc761 (by decide) hok760 hok761

def hc757 : HCert := HCert.splitP 4 387 hc758 hc759
theorem hok757 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨383, none, 1, none⟩, ⟨18, none, 1, none⟩] hc757 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨383, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 387 hc758 hc759 (by decide) hok758 hok759

def hc755 : HCert := HCert.splitP 4 382 hc756 hc757
theorem hok755 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨382, none, 1, none⟩, ⟨18, none, 1, none⟩] hc755 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨382, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 382 hc756 hc757 (by decide) hok756 hok757

def hc753 : HCert := HCert.splitP 4 381 hc754 hc755
theorem hok753 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨379, none, 1, none⟩, ⟨18, none, 1, none⟩] hc753 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨379, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 381 hc754 hc755 (by decide) hok754 hok755

def hc751 : HCert := HCert.splitP 4 378 hc752 hc753
theorem hok751 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨378, none, 1, none⟩, ⟨18, none, 1, none⟩] hc751 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨378, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 378 hc752 hc753 (by decide) hok752 hok753

def hc749 : HCert := HCert.splitP 4 377 hc750 hc751
theorem hok749 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨373, none, 1, none⟩, ⟨18, none, 1, none⟩] hc749 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨373, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 377 hc750 hc751 (by decide) hok750 hok751

def hc747 : HCert := HCert.splitP 4 372 hc748 hc749
theorem hok747 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨372, none, 1, none⟩, ⟨18, none, 1, none⟩] hc747 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨372, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 372 hc748 hc749 (by decide) hok748 hok749

def hc745 : HCert := HCert.splitP 4 371 hc746 hc747
theorem hok745 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨367, none, 1, none⟩, ⟨18, none, 1, none⟩] hc745 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨367, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 371 hc746 hc747 (by decide) hok746 hok747

def hc743 : HCert := HCert.splitP 4 366 hc744 hc745
theorem hok743 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨366, none, 1, none⟩, ⟨18, none, 1, none⟩] hc743 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨366, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 366 hc744 hc745 (by decide) hok744 hok745

def hc741 : HCert := HCert.splitP 4 365 hc742 hc743
theorem hok741 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨359, none, 1, none⟩, ⟨18, none, 1, none⟩] hc741 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨359, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 365 hc742 hc743 (by decide) hok742 hok743

def hc739 : HCert := HCert.splitP 4 358 hc740 hc741
theorem hok739 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨358, none, 1, none⟩, ⟨18, none, 1, none⟩] hc739 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨358, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 358 hc740 hc741 (by decide) hok740 hok741

def hc737 : HCert := HCert.splitP 4 357 hc738 hc739
theorem hok737 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨353, none, 1, none⟩, ⟨18, none, 1, none⟩] hc737 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨353, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 357 hc738 hc739 (by decide) hok738 hok739

def hc735 : HCert := HCert.splitP 4 352 hc736 hc737
theorem hok735 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨352, none, 1, none⟩, ⟨18, none, 1, none⟩] hc735 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨352, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 352 hc736 hc737 (by decide) hok736 hok737

def hc733 : HCert := HCert.splitP 4 351 hc734 hc735
theorem hok733 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨349, none, 1, none⟩, ⟨18, none, 1, none⟩] hc733 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨349, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 351 hc734 hc735 (by decide) hok734 hok735

def hc731 : HCert := HCert.splitP 4 348 hc732 hc733
theorem hok731 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨348, none, 1, none⟩, ⟨18, none, 1, none⟩] hc731 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨348, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 348 hc732 hc733 (by decide) hok732 hok733

def hc729 : HCert := HCert.splitP 4 347 hc730 hc731
theorem hok729 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨347, none, 1, none⟩, ⟨18, none, 1, none⟩] hc729 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨347, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 347 hc730 hc731 (by decide) hok730 hok731

def hc727 : HCert := HCert.splitP 4 346 hc728 hc729
theorem hok727 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨346, none, 1, none⟩, ⟨18, none, 1, none⟩] hc727 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨346, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 346 hc728 hc729 (by decide) hok728 hok729

def hc725 : HCert := HCert.splitP 4 345 hc726 hc727
theorem hok725 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨337, none, 1, none⟩, ⟨18, none, 1, none⟩] hc725 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨337, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 345 hc726 hc727 (by decide) hok726 hok727

def hc723 : HCert := HCert.splitP 4 336 hc724 hc725
theorem hok723 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨336, none, 1, none⟩, ⟨18, none, 1, none⟩] hc723 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨336, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 336 hc724 hc725 (by decide) hok724 hok725

def hc721 : HCert := HCert.splitP 4 335 hc722 hc723
theorem hok721 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨331, none, 1, none⟩, ⟨18, none, 1, none⟩] hc721 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨331, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 335 hc722 hc723 (by decide) hok722 hok723

def hc719 : HCert := HCert.splitP 4 330 hc720 hc721
theorem hok719 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨330, none, 1, none⟩, ⟨18, none, 1, none⟩] hc719 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨330, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 330 hc720 hc721 (by decide) hok720 hok721

def hc717 : HCert := HCert.splitP 4 329 hc718 hc719
theorem hok717 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨317, none, 1, none⟩, ⟨18, none, 1, none⟩] hc717 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨317, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 329 hc718 hc719 (by decide) hok718 hok719

def hc715 : HCert := HCert.splitP 4 316 hc716 hc717
theorem hok715 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨316, none, 1, none⟩, ⟨18, none, 1, none⟩] hc715 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨316, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 316 hc716 hc717 (by decide) hok716 hok717

def hc713 : HCert := HCert.splitP 4 315 hc714 hc715
theorem hok713 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨313, none, 1, none⟩, ⟨18, none, 1, none⟩] hc713 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨313, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 315 hc714 hc715 (by decide) hok714 hok715

def hc711 : HCert := HCert.splitP 4 312 hc712 hc713
theorem hok711 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨312, none, 1, none⟩, ⟨18, none, 1, none⟩] hc711 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨312, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 312 hc712 hc713 (by decide) hok712 hok713

def hc709 : HCert := HCert.splitP 4 311 hc710 hc711
theorem hok709 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨311, none, 1, none⟩, ⟨18, none, 1, none⟩] hc709 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨311, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 311 hc710 hc711 (by decide) hok710 hok711

def hc707 : HCert := HCert.splitP 4 310 hc708 hc709
theorem hok707 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨310, none, 1, none⟩, ⟨18, none, 1, none⟩] hc707 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨310, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 310 hc708 hc709 (by decide) hok708 hok709

def hc705 : HCert := HCert.splitP 4 309 hc706 hc707
theorem hok705 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨307, none, 1, none⟩, ⟨18, none, 1, none⟩] hc705 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨307, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 309 hc706 hc707 (by decide) hok706 hok707

def hc703 : HCert := HCert.splitP 4 306 hc704 hc705
theorem hok703 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨306, none, 1, none⟩, ⟨18, none, 1, none⟩] hc703 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨306, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 306 hc704 hc705 (by decide) hok704 hok705

def hc701 : HCert := HCert.splitP 4 305 hc702 hc703
theorem hok701 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨293, none, 1, none⟩, ⟨18, none, 1, none⟩] hc701 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨293, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 305 hc702 hc703 (by decide) hok702 hok703

def hc699 : HCert := HCert.splitP 4 292 hc700 hc701
theorem hok699 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨292, none, 1, none⟩, ⟨18, none, 1, none⟩] hc699 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨292, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 292 hc700 hc701 (by decide) hok700 hok701

def hc697 : HCert := HCert.splitP 4 291 hc698 hc699
theorem hok697 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨283, none, 1, none⟩, ⟨18, none, 1, none⟩] hc697 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨283, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 291 hc698 hc699 (by decide) hok698 hok699

def hc695 : HCert := HCert.splitP 4 282 hc696 hc697
theorem hok695 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨282, none, 1, none⟩, ⟨18, none, 1, none⟩] hc695 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨282, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 282 hc696 hc697 (by decide) hok696 hok697

def hc693 : HCert := HCert.splitP 4 281 hc694 hc695
theorem hok693 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨281, none, 1, none⟩, ⟨18, none, 1, none⟩] hc693 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨281, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 281 hc694 hc695 (by decide) hok694 hok695

def hc691 : HCert := HCert.splitP 4 280 hc692 hc693
theorem hok691 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨280, none, 1, none⟩, ⟨18, none, 1, none⟩] hc691 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨280, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 280 hc692 hc693 (by decide) hok692 hok693

def hc689 : HCert := HCert.splitP 4 279 hc690 hc691
theorem hok689 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨277, none, 1, none⟩, ⟨18, none, 1, none⟩] hc689 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨277, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 279 hc690 hc691 (by decide) hok690 hok691

def hc687 : HCert := HCert.splitP 4 276 hc688 hc689
theorem hok687 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨276, none, 1, none⟩, ⟨18, none, 1, none⟩] hc687 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨276, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 276 hc688 hc689 (by decide) hok688 hok689

def hc685 : HCert := HCert.splitP 4 275 hc686 hc687
theorem hok685 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨271, none, 1, none⟩, ⟨18, none, 1, none⟩] hc685 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨271, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 275 hc686 hc687 (by decide) hok686 hok687

def hc683 : HCert := HCert.splitP 4 270 hc684 hc685
theorem hok683 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨270, none, 1, none⟩, ⟨18, none, 1, none⟩] hc683 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨270, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 270 hc684 hc685 (by decide) hok684 hok685

def hc681 : HCert := HCert.splitP 4 269 hc682 hc683
theorem hok681 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨269, none, 1, none⟩, ⟨18, none, 1, none⟩] hc681 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨269, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 269 hc682 hc683 (by decide) hok682 hok683

def hc679 : HCert := HCert.splitP 4 268 hc680 hc681
theorem hok679 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨268, none, 1, none⟩, ⟨18, none, 1, none⟩] hc679 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨268, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 268 hc680 hc681 (by decide) hok680 hok681

def hc677 : HCert := HCert.splitP 4 267 hc678 hc679
theorem hok677 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨263, none, 1, none⟩, ⟨18, none, 1, none⟩] hc677 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨263, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 267 hc678 hc679 (by decide) hok678 hok679

def hc675 : HCert := HCert.splitP 4 262 hc676 hc677
theorem hok675 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨262, none, 1, none⟩, ⟨18, none, 1, none⟩] hc675 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨262, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 262 hc676 hc677 (by decide) hok676 hok677

def hc673 : HCert := HCert.splitP 4 261 hc674 hc675
theorem hok673 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨257, none, 1, none⟩, ⟨18, none, 1, none⟩] hc673 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨257, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 261 hc674 hc675 (by decide) hok674 hok675

def hc671 : HCert := HCert.splitP 4 256 hc672 hc673
theorem hok671 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨256, none, 1, none⟩, ⟨18, none, 1, none⟩] hc671 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨256, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 256 hc672 hc673 (by decide) hok672 hok673

def hc669 : HCert := HCert.splitP 4 255 hc670 hc671
theorem hok669 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨251, none, 1, none⟩, ⟨18, none, 1, none⟩] hc669 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨251, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 255 hc670 hc671 (by decide) hok670 hok671

def hc667 : HCert := HCert.splitP 4 250 hc668 hc669
theorem hok667 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨250, none, 1, none⟩, ⟨18, none, 1, none⟩] hc667 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨250, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 250 hc668 hc669 (by decide) hok668 hok669

def hc665 : HCert := HCert.splitP 4 249 hc666 hc667
theorem hok665 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨241, none, 1, none⟩, ⟨18, none, 1, none⟩] hc665 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨241, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 249 hc666 hc667 (by decide) hok666 hok667

def hc663 : HCert := HCert.splitP 4 240 hc664 hc665
theorem hok663 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨240, none, 1, none⟩, ⟨18, none, 1, none⟩] hc663 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨240, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 240 hc664 hc665 (by decide) hok664 hok665

def hc661 : HCert := HCert.splitP 4 239 hc662 hc663
theorem hok661 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨239, none, 1, none⟩, ⟨18, none, 1, none⟩] hc661 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨239, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 239 hc662 hc663 (by decide) hok662 hok663

def hc659 : HCert := HCert.splitP 4 238 hc660 hc661
theorem hok659 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨238, none, 1, none⟩, ⟨18, none, 1, none⟩] hc659 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨238, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 238 hc660 hc661 (by decide) hok660 hok661

def hc657 : HCert := HCert.splitP 4 237 hc658 hc659
theorem hok657 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨233, none, 1, none⟩, ⟨18, none, 1, none⟩] hc657 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨233, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 237 hc658 hc659 (by decide) hok658 hok659

def hc655 : HCert := HCert.splitP 4 232 hc656 hc657
theorem hok655 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨232, none, 1, none⟩, ⟨18, none, 1, none⟩] hc655 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨232, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 232 hc656 hc657 (by decide) hok656 hok657

def hc653 : HCert := HCert.splitP 4 231 hc654 hc655
theorem hok653 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨229, none, 1, none⟩, ⟨18, none, 1, none⟩] hc653 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨229, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 231 hc654 hc655 (by decide) hok654 hok655

def hc651 : HCert := HCert.splitP 4 228 hc652 hc653
theorem hok651 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨228, none, 1, none⟩, ⟨18, none, 1, none⟩] hc651 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨228, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 228 hc652 hc653 (by decide) hok652 hok653

def hc649 : HCert := HCert.splitP 4 227 hc650 hc651
theorem hok649 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨227, none, 1, none⟩, ⟨18, none, 1, none⟩] hc649 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨227, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 227 hc650 hc651 (by decide) hok650 hok651

def hc647 : HCert := HCert.splitP 4 226 hc648 hc649
theorem hok647 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨226, none, 1, none⟩, ⟨18, none, 1, none⟩] hc647 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨226, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 226 hc648 hc649 (by decide) hok648 hok649

def hc645 : HCert := HCert.splitP 4 225 hc646 hc647
theorem hok645 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨223, none, 1, none⟩, ⟨18, none, 1, none⟩] hc645 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨223, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 225 hc646 hc647 (by decide) hok646 hok647

def hc643 : HCert := HCert.splitP 4 222 hc644 hc645
theorem hok643 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨222, none, 1, none⟩, ⟨18, none, 1, none⟩] hc643 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨222, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 222 hc644 hc645 (by decide) hok644 hok645

def hc641 : HCert := HCert.splitP 4 221 hc642 hc643
theorem hok641 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨211, none, 1, none⟩, ⟨18, none, 1, none⟩] hc641 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨211, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 221 hc642 hc643 (by decide) hok642 hok643

def hc639 : HCert := HCert.splitP 4 210 hc640 hc641
theorem hok639 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨210, none, 1, none⟩, ⟨18, none, 1, none⟩] hc639 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨210, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 210 hc640 hc641 (by decide) hok640 hok641

def hc637 : HCert := HCert.splitP 4 209 hc638 hc639
theorem hok637 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨199, none, 1, none⟩, ⟨18, none, 1, none⟩] hc637 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨199, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 209 hc638 hc639 (by decide) hok638 hok639

def hc635 : HCert := HCert.splitP 4 198 hc636 hc637
theorem hok635 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨198, none, 1, none⟩, ⟨18, none, 1, none⟩] hc635 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨198, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 198 hc636 hc637 (by decide) hok636 hok637

def hc633 : HCert := HCert.splitP 4 197 hc634 hc635
theorem hok633 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨197, none, 1, none⟩, ⟨18, none, 1, none⟩] hc633 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨197, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 197 hc634 hc635 (by decide) hok634 hok635

def hc631 : HCert := HCert.splitP 4 196 hc632 hc633
theorem hok631 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨196, none, 1, none⟩, ⟨18, none, 1, none⟩] hc631 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨196, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 196 hc632 hc633 (by decide) hok632 hok633

def hc629 : HCert := HCert.splitP 4 195 hc630 hc631
theorem hok629 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨193, none, 1, none⟩, ⟨18, none, 1, none⟩] hc629 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨193, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 195 hc630 hc631 (by decide) hok630 hok631

def hc627 : HCert := HCert.splitP 4 192 hc628 hc629
theorem hok627 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨192, none, 1, none⟩, ⟨18, none, 1, none⟩] hc627 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨192, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 192 hc628 hc629 (by decide) hok628 hok629

def hc625 : HCert := HCert.splitP 4 191 hc626 hc627
theorem hok625 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨191, none, 1, none⟩, ⟨18, none, 1, none⟩] hc625 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨191, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 191 hc626 hc627 (by decide) hok626 hok627

def hc623 : HCert := HCert.splitP 4 190 hc624 hc625
theorem hok623 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, none, 1, none⟩, ⟨18, none, 1, none⟩] hc623 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨190, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 190 hc624 hc625 (by decide) hok624 hok625

def hc621 : HCert := HCert.splitP 4 189 hc622 hc623
theorem hok621 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨181, none, 1, none⟩, ⟨18, none, 1, none⟩] hc621 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨181, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 189 hc622 hc623 (by decide) hok622 hok623

def hc619 : HCert := HCert.splitP 4 180 hc620 hc621
theorem hok619 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨180, none, 1, none⟩, ⟨18, none, 1, none⟩] hc619 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨180, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 180 hc620 hc621 (by decide) hok620 hok621

def hc617 : HCert := HCert.splitP 4 179 hc618 hc619
theorem hok617 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨179, none, 1, none⟩, ⟨18, none, 1, none⟩] hc617 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨179, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 179 hc618 hc619 (by decide) hok618 hok619

def hc615 : HCert := HCert.splitP 4 178 hc616 hc617
theorem hok615 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨178, none, 1, none⟩, ⟨18, none, 1, none⟩] hc615 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨178, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 178 hc616 hc617 (by decide) hok616 hok617

def hc613 : HCert := HCert.splitP 4 177 hc614 hc615
theorem hok613 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨173, none, 1, none⟩, ⟨18, none, 1, none⟩] hc613 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨173, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 177 hc614 hc615 (by decide) hok614 hok615

def hc611 : HCert := HCert.splitP 4 172 hc612 hc613
theorem hok611 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨172, none, 1, none⟩, ⟨18, none, 1, none⟩] hc611 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨172, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 172 hc612 hc613 (by decide) hok612 hok613

def hc609 : HCert := HCert.splitP 4 171 hc610 hc611
theorem hok609 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨167, none, 1, none⟩, ⟨18, none, 1, none⟩] hc609 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨167, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 171 hc610 hc611 (by decide) hok610 hok611

def hc607 : HCert := HCert.splitP 4 166 hc608 hc609
theorem hok607 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨166, none, 1, none⟩, ⟨18, none, 1, none⟩] hc607 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨166, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 166 hc608 hc609 (by decide) hok608 hok609

def hc605 : HCert := HCert.splitP 4 165 hc606 hc607
theorem hok605 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨163, none, 1, none⟩, ⟨18, none, 1, none⟩] hc605 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨163, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 165 hc606 hc607 (by decide) hok606 hok607

def hc603 : HCert := HCert.splitP 4 162 hc604 hc605
theorem hok603 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨162, none, 1, none⟩, ⟨18, none, 1, none⟩] hc603 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨162, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 162 hc604 hc605 (by decide) hok604 hok605

def hc601 : HCert := HCert.splitP 4 161 hc602 hc603
theorem hok601 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨157, none, 1, none⟩, ⟨18, none, 1, none⟩] hc601 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨157, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 161 hc602 hc603 (by decide) hok602 hok603

def hc599 : HCert := HCert.splitP 4 156 hc600 hc601
theorem hok599 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨156, none, 1, none⟩, ⟨18, none, 1, none⟩] hc599 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨156, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 156 hc600 hc601 (by decide) hok600 hok601

def hc597 : HCert := HCert.splitP 4 155 hc598 hc599
theorem hok597 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨151, none, 1, none⟩, ⟨18, none, 1, none⟩] hc597 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨151, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 155 hc598 hc599 (by decide) hok598 hok599

def hc595 : HCert := HCert.splitP 4 150 hc596 hc597
theorem hok595 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨150, none, 1, none⟩, ⟨18, none, 1, none⟩] hc595 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨150, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 150 hc596 hc597 (by decide) hok596 hok597

def hc593 : HCert := HCert.splitP 4 149 hc594 hc595
theorem hok593 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨149, none, 1, none⟩, ⟨18, none, 1, none⟩] hc593 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨149, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 149 hc594 hc595 (by decide) hok594 hok595

def hc591 : HCert := HCert.splitP 4 148 hc592 hc593
theorem hok591 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨148, none, 1, none⟩, ⟨18, none, 1, none⟩] hc591 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨148, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 148 hc592 hc593 (by decide) hok592 hok593

def hc589 : HCert := HCert.splitP 4 147 hc590 hc591
theorem hok589 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨139, none, 1, none⟩, ⟨18, none, 1, none⟩] hc589 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨139, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 147 hc590 hc591 (by decide) hok590 hok591

def hc587 : HCert := HCert.splitP 4 138 hc588 hc589
theorem hok587 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨138, none, 1, none⟩, ⟨18, none, 1, none⟩] hc587 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨138, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 138 hc588 hc589 (by decide) hok588 hok589

def hc585 : HCert := HCert.splitP 4 137 hc586 hc587
theorem hok585 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨137, none, 1, none⟩, ⟨18, none, 1, none⟩] hc585 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨137, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 137 hc586 hc587 (by decide) hok586 hok587

def hc583 : HCert := HCert.splitP 4 136 hc584 hc585
theorem hok583 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨136, none, 1, none⟩, ⟨18, none, 1, none⟩] hc583 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨136, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 136 hc584 hc585 (by decide) hok584 hok585

def hc581 : HCert := HCert.splitP 4 135 hc582 hc583
theorem hok581 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨131, none, 1, none⟩, ⟨18, none, 1, none⟩] hc581 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨131, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 135 hc582 hc583 (by decide) hok582 hok583

def hc579 : HCert := HCert.splitP 4 130 hc580 hc581
theorem hok579 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨130, none, 1, none⟩, ⟨18, none, 1, none⟩] hc579 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨130, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 130 hc580 hc581 (by decide) hok580 hok581

def hc577 : HCert := HCert.splitP 4 129 hc578 hc579
theorem hok577 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨127, none, 1, none⟩, ⟨18, none, 1, none⟩] hc577 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨127, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 129 hc578 hc579 (by decide) hok578 hok579

def hc575 : HCert := HCert.splitP 4 126 hc576 hc577
theorem hok575 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨126, none, 1, none⟩, ⟨18, none, 1, none⟩] hc575 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨126, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 126 hc576 hc577 (by decide) hok576 hok577

def hc573 : HCert := HCert.splitP 4 125 hc574 hc575
theorem hok573 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨113, none, 1, none⟩, ⟨18, none, 1, none⟩] hc573 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨113, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 125 hc574 hc575 (by decide) hok574 hok575

def hc571 : HCert := HCert.splitP 4 112 hc572 hc573
theorem hok571 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨112, none, 1, none⟩, ⟨18, none, 1, none⟩] hc571 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨112, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 112 hc572 hc573 (by decide) hok572 hok573

def hc569 : HCert := HCert.splitP 4 111 hc570 hc571
theorem hok569 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨109, none, 1, none⟩, ⟨18, none, 1, none⟩] hc569 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨109, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 111 hc570 hc571 (by decide) hok570 hok571

def hc567 : HCert := HCert.splitP 4 108 hc568 hc569
theorem hok567 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨108, none, 1, none⟩, ⟨18, none, 1, none⟩] hc567 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨108, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 108 hc568 hc569 (by decide) hok568 hok569

def hc565 : HCert := HCert.splitP 4 107 hc566 hc567
theorem hok565 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨107, none, 1, none⟩, ⟨18, none, 1, none⟩] hc565 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨107, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 107 hc566 hc567 (by decide) hok566 hok567

def hc563 : HCert := HCert.splitP 4 106 hc564 hc565
theorem hok563 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨106, none, 1, none⟩, ⟨18, none, 1, none⟩] hc563 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨106, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 106 hc564 hc565 (by decide) hok564 hok565

def hc561 : HCert := HCert.splitP 4 105 hc562 hc563
theorem hok561 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨103, none, 1, none⟩, ⟨18, none, 1, none⟩] hc561 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨103, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 105 hc562 hc563 (by decide) hok562 hok563

def hc559 : HCert := HCert.splitP 4 102 hc560 hc561
theorem hok559 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨102, none, 1, none⟩, ⟨18, none, 1, none⟩] hc559 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨102, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 102 hc560 hc561 (by decide) hok560 hok561

def hc557 : HCert := HCert.splitP 4 101 hc558 hc559
theorem hok557 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨101, none, 1, none⟩, ⟨18, none, 1, none⟩] hc557 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨101, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 101 hc558 hc559 (by decide) hok558 hok559

def hc555 : HCert := HCert.splitP 4 100 hc556 hc557
theorem hok555 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨100, none, 1, none⟩, ⟨18, none, 1, none⟩] hc555 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨100, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 100 hc556 hc557 (by decide) hok556 hok557

def hc553 : HCert := HCert.splitP 4 99 hc554 hc555
theorem hok553 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨97, none, 1, none⟩, ⟨18, none, 1, none⟩] hc553 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨97, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 99 hc554 hc555 (by decide) hok554 hok555

def hc551 : HCert := HCert.splitP 4 96 hc552 hc553
theorem hok551 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨96, none, 1, none⟩, ⟨18, none, 1, none⟩] hc551 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨96, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 96 hc552 hc553 (by decide) hok552 hok553

def hc549 : HCert := HCert.splitP 4 95 hc550 hc551
theorem hok549 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨89, none, 1, none⟩, ⟨18, none, 1, none⟩] hc549 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨89, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 95 hc550 hc551 (by decide) hok550 hok551

def hc547 : HCert := HCert.splitP 4 88 hc548 hc549
theorem hok547 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨88, none, 1, none⟩, ⟨18, none, 1, none⟩] hc547 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨88, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 88 hc548 hc549 (by decide) hok548 hok549

def hc545 : HCert := HCert.splitP 4 87 hc546 hc547
theorem hok545 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨83, none, 1, none⟩, ⟨18, none, 1, none⟩] hc545 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨83, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 87 hc546 hc547 (by decide) hok546 hok547

def hc543 : HCert := HCert.splitP 4 82 hc544 hc545
theorem hok543 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨82, none, 1, none⟩, ⟨18, none, 1, none⟩] hc543 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨82, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 82 hc544 hc545 (by decide) hok544 hok545

def hc541 : HCert := HCert.splitP 4 81 hc542 hc543
theorem hok541 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨79, none, 1, none⟩, ⟨18, none, 1, none⟩] hc541 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨79, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 81 hc542 hc543 (by decide) hok542 hok543

def hc539 : HCert := HCert.splitP 4 78 hc540 hc541
theorem hok539 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨78, none, 1, none⟩, ⟨18, none, 1, none⟩] hc539 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨78, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 78 hc540 hc541 (by decide) hok540 hok541

def hc537 : HCert := HCert.splitP 4 77 hc538 hc539
theorem hok537 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨73, none, 1, none⟩, ⟨18, none, 1, none⟩] hc537 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨73, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 77 hc538 hc539 (by decide) hok538 hok539

def hc535 : HCert := HCert.splitP 4 72 hc536 hc537
theorem hok535 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨72, none, 1, none⟩, ⟨18, none, 1, none⟩] hc535 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨72, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 72 hc536 hc537 (by decide) hok536 hok537

def hc533 : HCert := HCert.splitP 4 71 hc534 hc535
theorem hok533 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨71, none, 1, none⟩, ⟨18, none, 1, none⟩] hc533 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨71, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 71 hc534 hc535 (by decide) hok534 hok535

def hc531 : HCert := HCert.splitP 4 70 hc532 hc533
theorem hok531 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨70, none, 1, none⟩, ⟨18, none, 1, none⟩] hc531 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨70, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 70 hc532 hc533 (by decide) hok532 hok533

def hc529 : HCert := HCert.splitP 4 69 hc530 hc531
theorem hok529 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨67, none, 1, none⟩, ⟨18, none, 1, none⟩] hc529 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨67, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 69 hc530 hc531 (by decide) hok530 hok531

def hc527 : HCert := HCert.splitP 4 66 hc528 hc529
theorem hok527 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨66, none, 1, none⟩, ⟨18, none, 1, none⟩] hc527 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨66, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 66 hc528 hc529 (by decide) hok528 hok529

def hc525 : HCert := HCert.splitP 4 65 hc526 hc527
theorem hok525 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨61, none, 1, none⟩, ⟨18, none, 1, none⟩] hc525 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨61, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 65 hc526 hc527 (by decide) hok526 hok527

def hc523 : HCert := HCert.splitP 4 60 hc524 hc525
theorem hok523 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨60, none, 1, none⟩, ⟨18, none, 1, none⟩] hc523 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨60, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 60 hc524 hc525 (by decide) hok524 hok525

def hc521 : HCert := HCert.splitP 4 59 hc522 hc523
theorem hok521 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨59, none, 1, none⟩, ⟨18, none, 1, none⟩] hc521 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨59, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 59 hc522 hc523 (by decide) hok522 hok523

def hc519 : HCert := HCert.splitP 4 58 hc520 hc521
theorem hok519 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨58, none, 1, none⟩, ⟨18, none, 1, none⟩] hc519 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨58, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 58 hc520 hc521 (by decide) hok520 hok521

def hc517 : HCert := HCert.splitP 4 57 hc518 hc519
theorem hok517 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨53, none, 1, none⟩, ⟨18, none, 1, none⟩] hc517 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨53, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 57 hc518 hc519 (by decide) hok518 hok519

def hc515 : HCert := HCert.splitP 4 52 hc516 hc517
theorem hok515 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨52, none, 1, none⟩, ⟨18, none, 1, none⟩] hc515 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨52, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 52 hc516 hc517 (by decide) hok516 hok517

def hc513 : HCert := HCert.splitP 4 51 hc514 hc515
theorem hok513 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨47, none, 1, none⟩, ⟨18, none, 1, none⟩] hc513 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨47, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 51 hc514 hc515 (by decide) hok514 hok515

def hc511 : HCert := HCert.splitP 4 46 hc512 hc513
theorem hok511 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨46, none, 1, none⟩, ⟨18, none, 1, none⟩] hc511 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨46, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 46 hc512 hc513 (by decide) hok512 hok513

def hc509 : HCert := HCert.splitP 4 45 hc510 hc511
theorem hok509 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨43, none, 1, none⟩, ⟨18, none, 1, none⟩] hc509 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨43, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 45 hc510 hc511 (by decide) hok510 hok511

def hc507 : HCert := HCert.splitP 4 42 hc508 hc509
theorem hok507 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨42, none, 1, none⟩, ⟨18, none, 1, none⟩] hc507 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨42, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 42 hc508 hc509 (by decide) hok508 hok509

def hc505 : HCert := HCert.splitP 4 41 hc506 hc507
theorem hok505 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨41, none, 1, none⟩, ⟨18, none, 1, none⟩] hc505 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨41, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 41 hc506 hc507 (by decide) hok506 hok507

def hc503 : HCert := HCert.splitP 4 40 hc504 hc505
theorem hok503 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨40, none, 1, none⟩, ⟨18, none, 1, none⟩] hc503 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨40, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 40 hc504 hc505 (by decide) hok504 hok505

def hc501 : HCert := HCert.splitP 4 39 hc502 hc503
theorem hok501 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨37, none, 1, none⟩, ⟨18, none, 1, none⟩] hc501 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨37, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 39 hc502 hc503 (by decide) hok502 hok503

def hc499 : HCert := HCert.splitP 4 36 hc500 hc501
theorem hok499 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨36, none, 1, none⟩, ⟨18, none, 1, none⟩] hc499 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨36, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 36 hc500 hc501 (by decide) hok500 hok501

def hc497 : HCert := HCert.splitP 4 35 hc498 hc499
theorem hok497 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨31, none, 1, none⟩, ⟨18, none, 1, none⟩] hc497 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨31, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 35 hc498 hc499 (by decide) hok498 hok499

def hc495 : HCert := HCert.splitP 4 30 hc496 hc497
theorem hok495 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨30, none, 1, none⟩, ⟨18, none, 1, none⟩] hc495 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨30, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 30 hc496 hc497 (by decide) hok496 hok497

def hc493 : HCert := HCert.splitP 4 29 hc494 hc495
theorem hok493 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨29, none, 1, none⟩, ⟨18, none, 1, none⟩] hc493 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨29, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 29 hc494 hc495 (by decide) hok494 hok495

def hc491 : HCert := HCert.splitP 4 28 hc492 hc493
theorem hok491 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, none, 1, none⟩, ⟨18, none, 1, none⟩] hc491 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨28, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 28 hc492 hc493 (by decide) hok492 hok493

def hc489 : HCert := HCert.splitP 4 27 hc490 hc491
theorem hok489 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨23, none, 1, none⟩, ⟨18, none, 1, none⟩] hc489 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨23, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 27 hc490 hc491 (by decide) hok490 hok491

def hc487 : HCert := HCert.splitP 4 22 hc488 hc489
theorem hok487 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, none, 1, none⟩, ⟨18, none, 1, none⟩] hc487 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨22, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 22 hc488 hc489 (by decide) hok488 hok489

def hc485 : HCert := HCert.splitP 4 21 hc486 hc487
theorem hok485 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨19, none, 1, none⟩, ⟨18, none, 1, none⟩] hc485 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨19, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 21 hc486 hc487 (by decide) hok486 hok487

def hc483 : HCert := HCert.splitP 4 18 hc484 hc485
theorem hok483 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨18, none, 1, none⟩] hc483 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 18 hc484 hc485 (by decide) hok484 hok485

def hc481 : HCert := HCert.splitP 4 17 hc482 hc483
theorem hok481 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩] hc481 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 17 hc482 hc483 (by decide) hok482 hok483

def hc480 : HCert := HCert.tight 4 hc481
theorem hok480 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨15, none, 1, none⟩] hc480 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨15, none, 1, none⟩] 4 hc481 (by decide) hok481

def hc479 : HCert := HCert.tight 3 hc480
theorem hok479 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc479 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 hc480 (by decide) hok480

def hc1295 : HCert := HCert.tight 4 hc1296
theorem hok1295 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨418, (some 418), 1, none⟩, ⟨20, none, 1, none⟩] hc1295 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨418, (some 418), 1, none⟩, ⟨20, none, 1, none⟩] 4 hc1296 (by decide) hok1296

def hc1300 : HCert := HCert.tight 4 hc1301
theorem hok1300 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨420, (some 420), 1, none⟩, ⟨20, none, 1, none⟩] hc1300 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨420, (some 420), 1, none⟩, ⟨20, none, 1, none⟩] 4 hc1301 (by decide) hok1301

def hc1389 : HCert := HCert.splitP 5 21212 hc1390 hc1391
theorem hok1389 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨14142, (some 28282), 1, none⟩] hc1389 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨14142, (some 28282), 1, none⟩] 5 21212 hc1390 hc1391 (by decide) hok1390 hok1391

def hc1388 : HCert := HCert.splitP 5 28282 hc1389 hc1392
theorem hok1388 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨14142, (some 28285), 1, none⟩] hc1388 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨14142, (some 28285), 1, none⟩] 5 28282 hc1389 hc1392 (by decide) hok1389 hok1392

def hc1399 : HCert := HCert.splitP 5 35348 hc1400 hc1401
theorem hok1399 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨28288, (some 42408), 1, none⟩] hc1399 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨28288, (some 42408), 1, none⟩] 5 35348 hc1400 hc1401 (by decide) hok1400 hok1401

def hc1398 : HCert := HCert.splitP 5 42408 hc1399 hc1402
theorem hok1398 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨28288, (some 42428), 1, none⟩] hc1398 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨28288, (some 42428), 1, none⟩] 5 42408 hc1399 hc1402 (by decide) hok1399 hok1402

def hc1407 : HCert := HCert.splitP 5 45965 hc1408 hc1409
theorem hok1407 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨42432, (some 49498), 1, none⟩] hc1407 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨42432, (some 49498), 1, none⟩] 5 45965 hc1408 hc1409 (by decide) hok1408 hok1409

def hc1406 : HCert := HCert.splitP 5 49498 hc1407 hc1410
theorem hok1406 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨42432, (some 49500), 1, none⟩] hc1406 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨42432, (some 49500), 1, none⟩] 5 49498 hc1407 hc1410 (by decide) hok1407 hok1410

def hc1413 : HCert := HCert.splitP 5 53045 hc1414 hc1415
theorem hok1413 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨49522, (some 56568), 1, none⟩] hc1413 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨49522, (some 56568), 1, none⟩] 5 53045 hc1414 hc1415 (by decide) hok1414 hok1415

def hc1411 : HCert := HCert.splitP 5 49521 hc1412 hc1413
theorem hok1411 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨49501, (some 56568), 1, none⟩] hc1411 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨49501, (some 56568), 1, none⟩] 5 49521 hc1412 hc1413 (by decide) hok1412 hok1413

def hc1405 : HCert := HCert.splitP 5 49500 hc1406 hc1411
theorem hok1405 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨42432, (some 56568), 1, none⟩] hc1405 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨42432, (some 56568), 1, none⟩] 5 49500 hc1406 hc1411 (by decide) hok1406 hok1411

def hc1403 : HCert := HCert.splitP 5 42431 hc1404 hc1405
theorem hok1403 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨42429, (some 56568), 1, none⟩] hc1403 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨42429, (some 56568), 1, none⟩] 5 42431 hc1404 hc1405 (by decide) hok1404 hok1405

def hc1397 : HCert := HCert.splitP 5 42428 hc1398 hc1403
theorem hok1397 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨28288, (some 56568), 1, none⟩] hc1397 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨28288, (some 56568), 1, none⟩] 5 42428 hc1398 hc1403 (by decide) hok1398 hok1403

def hc1396 : HCert := HCert.splitP 5 56568 hc1397 hc1416
theorem hok1396 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨28288, (some 56577), 1, none⟩] hc1396 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨28288, (some 56577), 1, none⟩] 5 56568 hc1397 hc1416 (by decide) hok1397 hok1416

def hc1395 : HCert := HCert.splitP 5 56577 hc1396 hc1417
theorem hok1395 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨28288, none, 1, none⟩] hc1395 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨28288, none, 1, none⟩] 5 56577 hc1396 hc1417 (by decide) hok1396 hok1417

def hc1393 : HCert := HCert.splitP 5 28287 hc1394 hc1395
theorem hok1393 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨28286, none, 1, none⟩] hc1393 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨28286, none, 1, none⟩] 5 28287 hc1394 hc1395 (by decide) hok1394 hok1395

def hc1387 : HCert := HCert.splitP 5 28285 hc1388 hc1393
theorem hok1387 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨14142, none, 1, none⟩] hc1387 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨14142, none, 1, none⟩] 5 28285 hc1388 hc1393 (by decide) hok1388 hok1393

def hc1385 : HCert := HCert.splitP 5 14141 hc1386 hc1387
theorem hok1385 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨14114, none, 1, none⟩] hc1385 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨14114, none, 1, none⟩] 5 14141 hc1386 hc1387 (by decide) hok1386 hok1387

def hc1383 : HCert := HCert.splitP 5 14113 hc1384 hc1385
theorem hok1383 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨7056, none, 1, none⟩] hc1383 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨7056, none, 1, none⟩] 5 14113 hc1384 hc1385 (by decide) hok1384 hok1385

def hc1381 : HCert := HCert.splitP 5 7055 hc1382 hc1383
theorem hok1381 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨7054, none, 1, none⟩] hc1381 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨7054, none, 1, none⟩] 5 7055 hc1382 hc1383 (by decide) hok1382 hok1383

def hc1379 : HCert := HCert.splitP 5 7053 hc1380 hc1381
theorem hok1379 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨3526, none, 1, none⟩] hc1379 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨3526, none, 1, none⟩] 5 7053 hc1380 hc1381 (by decide) hok1380 hok1381

def hc1377 : HCert := HCert.splitP 5 3525 hc1378 hc1379
theorem hok1377 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨3518, none, 1, none⟩] hc1377 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨3518, none, 1, none⟩] 5 3525 hc1378 hc1379 (by decide) hok1378 hok1379

def hc1375 : HCert := HCert.splitP 5 3517 hc1376 hc1377
theorem hok1375 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨1758, none, 1, none⟩] hc1375 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨1758, none, 1, none⟩] 5 3517 hc1376 hc1377 (by decide) hok1376 hok1377

def hc1373 : HCert := HCert.splitP 5 1757 hc1374 hc1375
theorem hok1373 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨1754, none, 1, none⟩] hc1373 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨1754, none, 1, none⟩] 5 1757 hc1374 hc1375 (by decide) hok1374 hok1375

def hc1371 : HCert := HCert.splitP 5 1753 hc1372 hc1373
theorem hok1371 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨876, none, 1, none⟩] hc1371 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨876, none, 1, none⟩] 5 1753 hc1372 hc1373 (by decide) hok1372 hok1373

def hc1369 : HCert := HCert.splitP 5 875 hc1370 hc1371
theorem hok1369 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨866, none, 1, none⟩] hc1369 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨866, none, 1, none⟩] 5 875 hc1370 hc1371 (by decide) hok1370 hok1371

def hc1367 : HCert := HCert.splitP 5 865 hc1368 hc1369
theorem hok1367 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨432, none, 1, none⟩] hc1367 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 8, none⟩, ⟨432, none, 1, none⟩] 5 865 hc1368 hc1369 (by decide) hok1368 hok1369

def hc1365 : HCert := HCert.splitE 4 7 hc1366 hc1367
theorem hok1365 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 7, none⟩, ⟨432, none, 1, none⟩] hc1365 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 7, none⟩, ⟨432, none, 1, none⟩] 4 7 hc1366 hc1367 (by decide) hok1366 hok1367

def hc1363 : HCert := HCert.splitE 4 6 hc1364 hc1365
theorem hok1363 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] hc1363 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] 4 6 hc1364 hc1365 (by decide) hok1364 hok1365

def hc1361 : HCert := HCert.splitE 3 7 hc1362 hc1363
theorem hok1361 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] hc1361 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] 3 7 hc1362 hc1363 (by decide) hok1362 hok1363

def hc1359 : HCert := HCert.splitE 3 6 hc1360 hc1361
theorem hok1359 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] hc1359 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] 3 6 hc1360 hc1361 (by decide) hok1360 hok1361

def hc1357 : HCert := HCert.splitE 2 7 hc1358 hc1359
theorem hok1357 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] hc1357 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] 2 7 hc1358 hc1359 (by decide) hok1358 hok1359

def hc1355 : HCert := HCert.splitE 2 6 hc1356 hc1357
theorem hok1355 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] hc1355 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] 2 6 hc1356 hc1357 (by decide) hok1356 hok1357

def hc1353 : HCert := HCert.splitE 0 7 hc1354 hc1355
theorem hok1353 : checkH holes [⟨2, (some 2), 7, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] hc1353 = true :=
  @splitE_okH holes [⟨2, (some 2), 7, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] 0 7 hc1354 hc1355 (by decide) hok1354 hok1355

def hc1351 : HCert := HCert.splitE 0 6 hc1352 hc1353
theorem hok1351 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] hc1351 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] 0 6 hc1352 hc1353 (by decide) hok1352 hok1353

def hc1349 : HCert := HCert.splitE 2 5 hc1350 hc1351
theorem hok1349 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] hc1349 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 6, none⟩, ⟨432, none, 1, none⟩] 2 5 hc1350 hc1351 (by decide) hok1350 hok1351

def hc1347 : HCert := HCert.splitE 4 5 hc1348 hc1349
theorem hok1347 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 5, none⟩, ⟨432, none, 1, none⟩] hc1347 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 5, none⟩, ⟨432, none, 1, none⟩] 4 5 hc1348 hc1349 (by decide) hok1348 hok1349

def hc1345 : HCert := HCert.splitE 4 4 hc1346 hc1347
theorem hok1345 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 4, none⟩, ⟨432, none, 1, none⟩] hc1345 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨430, (some 430), 4, none⟩, ⟨432, none, 1, none⟩] 4 4 hc1346 hc1347 (by decide) hok1346 hok1347

def hc1343 : HCert := HCert.splitE 3 5 hc1344 hc1345
theorem hok1343 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨430, (some 430), 4, none⟩, ⟨432, none, 1, none⟩] hc1343 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨430, (some 430), 4, none⟩, ⟨432, none, 1, none⟩] 3 5 hc1344 hc1345 (by decide) hok1344 hok1345

def hc1341 : HCert := HCert.splitE 3 4 hc1342 hc1343
theorem hok1341 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨430, (some 430), 4, none⟩, ⟨432, none, 1, none⟩] hc1341 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨430, (some 430), 4, none⟩, ⟨432, none, 1, none⟩] 3 4 hc1342 hc1343 (by decide) hok1342 hok1343

def hc1339 : HCert := HCert.splitE 2 4 hc1340 hc1341
theorem hok1339 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨430, (some 430), 4, none⟩, ⟨432, none, 1, none⟩] hc1339 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨430, (some 430), 4, none⟩, ⟨432, none, 1, none⟩] 2 4 hc1340 hc1341 (by decide) hok1340 hok1341

def hc1337 : HCert := HCert.splitE 0 5 hc1338 hc1339
theorem hok1337 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨430, (some 430), 4, none⟩, ⟨432, none, 1, none⟩] hc1337 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨430, (some 430), 4, none⟩, ⟨432, none, 1, none⟩] 0 5 hc1338 hc1339 (by decide) hok1338 hok1339

def hc1335 : HCert := HCert.splitE 0 4 hc1336 hc1337
theorem hok1335 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨430, (some 430), 4, none⟩, ⟨432, none, 1, none⟩] hc1335 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨430, (some 430), 4, none⟩, ⟨432, none, 1, none⟩] 0 4 hc1336 hc1337 (by decide) hok1336 hok1337

def hc1333 : HCert := HCert.splitE 4 3 hc1334 hc1335
theorem hok1333 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨430, (some 430), 3, none⟩, ⟨432, none, 1, none⟩] hc1333 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨430, (some 430), 3, none⟩, ⟨432, none, 1, none⟩] 4 3 hc1334 hc1335 (by decide) hok1334 hok1335

def hc1331 : HCert := HCert.splitE 4 2 hc1332 hc1333
theorem hok1331 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] hc1331 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] 4 2 hc1332 hc1333 (by decide) hok1332 hok1333

def hc1329 : HCert := HCert.splitE 3 3 hc1330 hc1331
theorem hok1329 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] hc1329 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] 3 3 hc1330 hc1331 (by decide) hok1330 hok1331

def hc1327 : HCert := HCert.splitE 3 2 hc1328 hc1329
theorem hok1327 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] hc1327 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] 3 2 hc1328 hc1329 (by decide) hok1328 hok1329

def hc1325 : HCert := HCert.splitE 2 3 hc1326 hc1327
theorem hok1325 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] hc1325 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] 2 3 hc1326 hc1327 (by decide) hok1326 hok1327

def hc1323 : HCert := HCert.splitE 2 2 hc1324 hc1325
theorem hok1323 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] hc1323 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] 2 2 hc1324 hc1325 (by decide) hok1324 hok1325

def hc1322 : HCert := HCert.splitE 1 2 hc1323 hc1418
theorem hok1322 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] hc1322 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] 1 2 hc1323 hc1418 (by decide) hok1323 hok1418

def hc1320 : HCert := HCert.splitE 0 3 hc1321 hc1322
theorem hok1320 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] hc1320 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] 0 3 hc1321 hc1322 (by decide) hok1321 hok1322

def hc1318 : HCert := HCert.splitE 0 2 hc1319 hc1320
theorem hok1318 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] hc1318 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] 0 2 hc1319 hc1320 (by decide) hok1319 hok1320

def hc1316 : HCert := HCert.splitE 2 1 hc1317 hc1318
theorem hok1316 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] hc1316 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 2, none⟩, ⟨432, none, 1, none⟩] 2 1 hc1317 hc1318 (by decide) hok1317 hok1318

def hc1314 : HCert := HCert.splitE 4 1 hc1315 hc1316
theorem hok1314 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 1, none⟩, ⟨432, none, 1, none⟩] hc1314 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨430, (some 430), 1, none⟩, ⟨432, none, 1, none⟩] 4 1 hc1315 hc1316 (by decide) hok1315 hok1316

def hc1312 : HCert := HCert.splitE 3 1 hc1313 hc1314
theorem hok1312 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨430, (some 430), 1, none⟩, ⟨432, none, 1, none⟩] hc1312 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨430, (some 430), 1, none⟩, ⟨432, none, 1, none⟩] 3 1 hc1313 hc1314 (by decide) hok1313 hok1314

def hc1310 : HCert := HCert.splitE 1 1 hc1311 hc1312
theorem hok1310 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨430, (some 430), 1, none⟩, ⟨432, none, 1, none⟩] hc1310 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨430, (some 430), 1, none⟩, ⟨432, none, 1, none⟩] 1 1 hc1311 hc1312 (by decide) hok1311 hok1312

def hc1308 : HCert := HCert.splitE 0 1 hc1309 hc1310
theorem hok1308 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨430, (some 430), 1, none⟩, ⟨432, none, 1, none⟩] hc1308 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨430, (some 430), 1, none⟩, ⟨432, none, 1, none⟩] 0 1 hc1309 hc1310 (by decide) hok1309 hok1310

def hc1306 : HCert := HCert.splitP 5 431 hc1307 hc1308
theorem hok1306 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨430, (some 430), 1, none⟩, ⟨431, none, 1, none⟩] hc1306 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨430, (some 430), 1, none⟩, ⟨431, none, 1, none⟩] 5 431 hc1307 hc1308 (by decide) hok1307 hok1308

def hc1305 : HCert := HCert.tight 4 hc1306
theorem hok1305 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨430, (some 430), 1, none⟩, ⟨20, none, 1, none⟩] hc1305 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨430, (some 430), 1, none⟩, ⟨20, none, 1, none⟩] 4 hc1306 (by decide) hok1306

def hc1504 : HCert := HCert.splitP 5 21359 hc1505 hc1506
theorem hok1504 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨14242, (some 28476), 1, none⟩] hc1504 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨14242, (some 28476), 1, none⟩] 5 21359 hc1505 hc1506 (by decide) hok1505 hok1506

def hc1503 : HCert := HCert.splitP 5 28476 hc1504 hc1507
theorem hok1503 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨14242, (some 28485), 1, none⟩] hc1503 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨14242, (some 28485), 1, none⟩] 5 28476 hc1504 hc1507 (by decide) hok1504 hok1507

def hc1516 : HCert := HCert.splitP 5 32047 hc1517 hc1518
theorem hok1516 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨28492, (some 35602), 1, none⟩] hc1516 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨28492, (some 35602), 1, none⟩] 5 32047 hc1517 hc1518 (by decide) hok1517 hok1518

def hc1515 : HCert := HCert.splitP 5 35602 hc1516 hc1519
theorem hok1515 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨28492, (some 35614), 1, none⟩] hc1515 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨28492, (some 35614), 1, none⟩] 5 35602 hc1516 hc1519 (by decide) hok1516 hok1519

def hc1514 : HCert := HCert.splitP 5 35614 hc1515 hc1520
theorem hok1514 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨28492, (some 42736), 1, none⟩] hc1514 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨28492, (some 42736), 1, none⟩] 5 35614 hc1515 hc1520 (by decide) hok1515 hok1520

def hc1513 : HCert := HCert.splitP 5 42736 hc1514 hc1521
theorem hok1513 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨28492, (some 42737), 1, none⟩] hc1513 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨28492, (some 42737), 1, none⟩] 5 42736 hc1514 hc1521 (by decide) hok1514 hok1521

def hc1512 : HCert := HCert.splitP 5 42737 hc1513 hc1522
theorem hok1512 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨28492, (some 56982), 1, none⟩] hc1512 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨28492, (some 56982), 1, none⟩] 5 42737 hc1513 hc1522 (by decide) hok1513 hok1522

def hc1511 : HCert := HCert.splitP 5 56982 hc1512 hc1523
theorem hok1511 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨28492, (some 56985), 1, none⟩] hc1511 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨28492, (some 56985), 1, none⟩] 5 56982 hc1512 hc1523 (by decide) hok1512 hok1523

def hc1510 : HCert := HCert.splitP 5 56985 hc1511 hc1524
theorem hok1510 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨28492, none, 1, none⟩] hc1510 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨28492, none, 1, none⟩] 5 56985 hc1511 hc1524 (by decide) hok1511 hok1524

def hc1508 : HCert := HCert.splitP 5 28491 hc1509 hc1510
theorem hok1508 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨28486, none, 1, none⟩] hc1508 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨28486, none, 1, none⟩] 5 28491 hc1509 hc1510 (by decide) hok1509 hok1510

def hc1502 : HCert := HCert.splitP 5 28485 hc1503 hc1508
theorem hok1502 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨14242, none, 1, none⟩] hc1502 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨14242, none, 1, none⟩] 5 28485 hc1503 hc1508 (by decide) hok1503 hok1508

def hc1500 : HCert := HCert.splitP 5 14241 hc1501 hc1502
theorem hok1500 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨7120, none, 1, none⟩] hc1500 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨7120, none, 1, none⟩] 5 14241 hc1501 hc1502 (by decide) hok1501 hok1502

def hc1498 : HCert := HCert.splitP 5 7119 hc1499 hc1500
theorem hok1498 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨7114, none, 1, none⟩] hc1498 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨7114, none, 1, none⟩] 5 7119 hc1499 hc1500 (by decide) hok1499 hok1500

def hc1496 : HCert := HCert.splitP 5 7113 hc1497 hc1498
theorem hok1496 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨3556, none, 1, none⟩] hc1496 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨3556, none, 1, none⟩] 5 7113 hc1497 hc1498 (by decide) hok1497 hok1498

def hc1494 : HCert := HCert.splitP 5 3555 hc1495 hc1496
theorem hok1494 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨3554, none, 1, none⟩] hc1494 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨3554, none, 1, none⟩] 5 3555 hc1495 hc1496 (by decide) hok1495 hok1496

def hc1492 : HCert := HCert.splitP 5 3553 hc1493 hc1494
theorem hok1492 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨1776, none, 1, none⟩] hc1492 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨1776, none, 1, none⟩] 5 3553 hc1493 hc1494 (by decide) hok1493 hok1494

def hc1490 : HCert := HCert.splitP 5 1775 hc1491 hc1492
theorem hok1490 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨1762, none, 1, none⟩] hc1490 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨1762, none, 1, none⟩] 5 1775 hc1491 hc1492 (by decide) hok1491 hok1492

def hc1488 : HCert := HCert.splitP 5 1761 hc1489 hc1490
theorem hok1488 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨880, none, 1, none⟩] hc1488 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨880, none, 1, none⟩] 5 1761 hc1489 hc1490 (by decide) hok1489 hok1490

def hc1486 : HCert := HCert.splitP 5 879 hc1487 hc1488
theorem hok1486 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨878, none, 1, none⟩] hc1486 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨878, none, 1, none⟩] 5 879 hc1487 hc1488 (by decide) hok1487 hok1488

def hc1484 : HCert := HCert.splitP 5 877 hc1485 hc1486
theorem hok1484 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨438, none, 1, none⟩] hc1484 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 8, none⟩, ⟨438, none, 1, none⟩] 5 877 hc1485 hc1486 (by decide) hok1485 hok1486

def hc1482 : HCert := HCert.splitE 4 7 hc1483 hc1484
theorem hok1482 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 7, none⟩, ⟨438, none, 1, none⟩] hc1482 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 7, none⟩, ⟨438, none, 1, none⟩] 4 7 hc1483 hc1484 (by decide) hok1483 hok1484

def hc1480 : HCert := HCert.splitE 4 6 hc1481 hc1482
theorem hok1480 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 6, none⟩, ⟨438, none, 1, none⟩] hc1480 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨432, (some 432), 6, none⟩, ⟨438, none, 1, none⟩] 4 6 hc1481 hc1482 (by decide) hok1481 hok1482

def hc1478 : HCert := HCert.splitE 3 7 hc1479 hc1480
theorem hok1478 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨432, (some 432), 6, none⟩, ⟨438, none, 1, none⟩] hc1478 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨432, (some 432), 6, none⟩, ⟨438, none, 1, none⟩] 3 7 hc1479 hc1480 (by decide) hok1479 hok1480

def hc1476 : HCert := HCert.splitE 3 6 hc1477 hc1478
theorem hok1476 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 6, none⟩, ⟨438, none, 1, none⟩] hc1476 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 6, none⟩, ⟨438, none, 1, none⟩] 3 6 hc1477 hc1478 (by decide) hok1477 hok1478

def hc1474 : HCert := HCert.splitE 2 7 hc1475 hc1476
theorem hok1474 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 6, none⟩, ⟨438, none, 1, none⟩] hc1474 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 6, none⟩, ⟨438, none, 1, none⟩] 2 7 hc1475 hc1476 (by decide) hok1475 hok1476

def hc1472 : HCert := HCert.splitE 2 6 hc1473 hc1474
theorem hok1472 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 6, none⟩, ⟨438, none, 1, none⟩] hc1472 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 6, none⟩, ⟨438, none, 1, none⟩] 2 6 hc1473 hc1474 (by decide) hok1473 hok1474

def hc1470 : HCert := HCert.splitE 0 7 hc1471 hc1472
theorem hok1470 : checkH holes [⟨2, (some 2), 7, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 6, none⟩, ⟨438, none, 1, none⟩] hc1470 = true :=
  @splitE_okH holes [⟨2, (some 2), 7, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 6, none⟩, ⟨438, none, 1, none⟩] 0 7 hc1471 hc1472 (by decide) hok1471 hok1472

def hc1468 : HCert := HCert.splitE 0 6 hc1469 hc1470
theorem hok1468 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 6, none⟩, ⟨438, none, 1, none⟩] hc1468 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 6, none⟩, ⟨438, none, 1, none⟩] 0 6 hc1469 hc1470 (by decide) hok1469 hok1470

def hc1466 : HCert := HCert.splitE 4 5 hc1467 hc1468
theorem hok1466 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 5, none⟩, ⟨438, none, 1, none⟩] hc1466 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 5, none⟩, ⟨438, none, 1, none⟩] 4 5 hc1467 hc1468 (by decide) hok1467 hok1468

def hc1464 : HCert := HCert.splitE 2 5 hc1465 hc1466
theorem hok1464 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 5, none⟩, ⟨438, none, 1, none⟩] hc1464 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 5, none⟩, ⟨438, none, 1, none⟩] 2 5 hc1465 hc1466 (by decide) hok1465 hok1466

def hc1462 : HCert := HCert.splitE 4 4 hc1463 hc1464
theorem hok1462 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 4, none⟩, ⟨438, none, 1, none⟩] hc1462 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨432, (some 432), 4, none⟩, ⟨438, none, 1, none⟩] 4 4 hc1463 hc1464 (by decide) hok1463 hok1464

def hc1460 : HCert := HCert.splitE 3 5 hc1461 hc1462
theorem hok1460 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨432, (some 432), 4, none⟩, ⟨438, none, 1, none⟩] hc1460 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨432, (some 432), 4, none⟩, ⟨438, none, 1, none⟩] 3 5 hc1461 hc1462 (by decide) hok1461 hok1462

def hc1458 : HCert := HCert.splitE 3 4 hc1459 hc1460
theorem hok1458 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨432, (some 432), 4, none⟩, ⟨438, none, 1, none⟩] hc1458 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨432, (some 432), 4, none⟩, ⟨438, none, 1, none⟩] 3 4 hc1459 hc1460 (by decide) hok1459 hok1460

def hc1456 : HCert := HCert.splitE 2 4 hc1457 hc1458
theorem hok1456 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨432, (some 432), 4, none⟩, ⟨438, none, 1, none⟩] hc1456 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨432, (some 432), 4, none⟩, ⟨438, none, 1, none⟩] 2 4 hc1457 hc1458 (by decide) hok1457 hok1458

def hc1454 : HCert := HCert.splitE 0 5 hc1455 hc1456
theorem hok1454 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨432, (some 432), 4, none⟩, ⟨438, none, 1, none⟩] hc1454 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨432, (some 432), 4, none⟩, ⟨438, none, 1, none⟩] 0 5 hc1455 hc1456 (by decide) hok1455 hok1456

def hc1452 : HCert := HCert.splitE 0 4 hc1453 hc1454
theorem hok1452 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨432, (some 432), 4, none⟩, ⟨438, none, 1, none⟩] hc1452 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨432, (some 432), 4, none⟩, ⟨438, none, 1, none⟩] 0 4 hc1453 hc1454 (by decide) hok1453 hok1454

def hc1450 : HCert := HCert.splitE 4 3 hc1451 hc1452
theorem hok1450 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨432, (some 432), 3, none⟩, ⟨438, none, 1, none⟩] hc1450 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨432, (some 432), 3, none⟩, ⟨438, none, 1, none⟩] 4 3 hc1451 hc1452 (by decide) hok1451 hok1452

def hc1448 : HCert := HCert.splitE 4 2 hc1449 hc1450
theorem hok1448 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] hc1448 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] 4 2 hc1449 hc1450 (by decide) hok1449 hok1450

def hc1446 : HCert := HCert.splitE 3 3 hc1447 hc1448
theorem hok1446 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] hc1446 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] 3 3 hc1447 hc1448 (by decide) hok1447 hok1448

def hc1444 : HCert := HCert.splitE 3 2 hc1445 hc1446
theorem hok1444 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] hc1444 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] 3 2 hc1445 hc1446 (by decide) hok1445 hok1446

def hc1442 : HCert := HCert.splitE 2 3 hc1443 hc1444
theorem hok1442 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] hc1442 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] 2 3 hc1443 hc1444 (by decide) hok1443 hok1444

def hc1440 : HCert := HCert.splitE 2 2 hc1441 hc1442
theorem hok1440 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] hc1440 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] 2 2 hc1441 hc1442 (by decide) hok1441 hok1442

def hc1439 : HCert := HCert.splitE 1 2 hc1440 hc1525
theorem hok1439 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] hc1439 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] 1 2 hc1440 hc1525 (by decide) hok1440 hok1525

def hc1437 : HCert := HCert.splitE 0 3 hc1438 hc1439
theorem hok1437 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] hc1437 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] 0 3 hc1438 hc1439 (by decide) hok1438 hok1439

def hc1435 : HCert := HCert.splitE 0 2 hc1436 hc1437
theorem hok1435 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] hc1435 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 2, none⟩, ⟨438, none, 1, none⟩] 0 2 hc1436 hc1437 (by decide) hok1436 hok1437

def hc1433 : HCert := HCert.splitE 4 1 hc1434 hc1435
theorem hok1433 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 1, none⟩, ⟨438, none, 1, none⟩] hc1433 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 1, none⟩, ⟨438, none, 1, none⟩] 4 1 hc1434 hc1435 (by decide) hok1434 hok1435

def hc1431 : HCert := HCert.splitE 2 1 hc1432 hc1433
theorem hok1431 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 1, none⟩, ⟨438, none, 1, none⟩] hc1431 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨432, (some 432), 1, none⟩, ⟨438, none, 1, none⟩] 2 1 hc1432 hc1433 (by decide) hok1432 hok1433

def hc1429 : HCert := HCert.splitE 3 1 hc1430 hc1431
theorem hok1429 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨438, none, 1, none⟩] hc1429 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨438, none, 1, none⟩] 3 1 hc1430 hc1431 (by decide) hok1430 hok1431

def hc1427 : HCert := HCert.splitE 1 1 hc1428 hc1429
theorem hok1427 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨438, none, 1, none⟩] hc1427 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨438, none, 1, none⟩] 1 1 hc1428 hc1429 (by decide) hok1428 hok1429

def hc1425 : HCert := HCert.splitE 0 1 hc1426 hc1427
theorem hok1425 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨438, none, 1, none⟩] hc1425 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨438, none, 1, none⟩] 0 1 hc1426 hc1427 (by decide) hok1426 hok1427

def hc1423 : HCert := HCert.splitP 5 437 hc1424 hc1425
theorem hok1423 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨433, none, 1, none⟩] hc1423 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨433, none, 1, none⟩] 5 437 hc1424 hc1425 (by decide) hok1424 hok1425

def hc1422 : HCert := HCert.tight 4 hc1423
theorem hok1422 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨20, none, 1, none⟩] hc1422 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨432, (some 432), 1, none⟩, ⟨20, none, 1, none⟩] 4 hc1423 (by decide) hok1423

def hc1605 : HCert := HCert.splitP 5 14241 hc1606 hc1607
theorem hok1605 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨7120, none, 1, none⟩] hc1605 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨7120, none, 1, none⟩] 5 14241 hc1606 hc1607 (by decide) hok1606 hok1607

def hc1603 : HCert := HCert.splitP 5 7119 hc1604 hc1605
theorem hok1603 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨7114, none, 1, none⟩] hc1603 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨7114, none, 1, none⟩] 5 7119 hc1604 hc1605 (by decide) hok1604 hok1605

def hc1601 : HCert := HCert.splitP 5 7113 hc1602 hc1603
theorem hok1601 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨3556, none, 1, none⟩] hc1601 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨3556, none, 1, none⟩] 5 7113 hc1602 hc1603 (by decide) hok1602 hok1603

def hc1599 : HCert := HCert.splitP 5 3555 hc1600 hc1601
theorem hok1599 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨3554, none, 1, none⟩] hc1599 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨3554, none, 1, none⟩] 5 3555 hc1600 hc1601 (by decide) hok1600 hok1601

def hc1597 : HCert := HCert.splitP 5 3553 hc1598 hc1599
theorem hok1597 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨1776, none, 1, none⟩] hc1597 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨1776, none, 1, none⟩] 5 3553 hc1598 hc1599 (by decide) hok1598 hok1599

def hc1595 : HCert := HCert.splitP 5 1775 hc1596 hc1597
theorem hok1595 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨1774, none, 1, none⟩] hc1595 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨1774, none, 1, none⟩] 5 1775 hc1596 hc1597 (by decide) hok1596 hok1597

def hc1593 : HCert := HCert.splitP 5 1773 hc1594 hc1595
theorem hok1593 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨886, none, 1, none⟩] hc1593 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨886, none, 1, none⟩] 5 1773 hc1594 hc1595 (by decide) hok1594 hok1595

def hc1591 : HCert := HCert.splitP 5 885 hc1592 hc1593
theorem hok1591 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨442, none, 1, none⟩] hc1591 = true :=
  @splitP_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 8, none⟩, ⟨442, none, 1, none⟩] 5 885 hc1592 hc1593 (by decide) hok1592 hok1593

def hc1589 : HCert := HCert.splitE 4 7 hc1590 hc1591
theorem hok1589 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 7, none⟩, ⟨442, none, 1, none⟩] hc1589 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 7, none⟩, ⟨442, none, 1, none⟩] 4 7 hc1590 hc1591 (by decide) hok1590 hok1591

def hc1587 : HCert := HCert.splitE 4 6 hc1588 hc1589
theorem hok1587 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] hc1587 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] 4 6 hc1588 hc1589 (by decide) hok1588 hok1589

def hc1585 : HCert := HCert.splitE 3 7 hc1586 hc1587
theorem hok1585 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] hc1585 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] 3 7 hc1586 hc1587 (by decide) hok1586 hok1587

def hc1583 : HCert := HCert.splitE 3 6 hc1584 hc1585
theorem hok1583 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] hc1583 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] 3 6 hc1584 hc1585 (by decide) hok1584 hok1585

def hc1581 : HCert := HCert.splitE 2 7 hc1582 hc1583
theorem hok1581 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] hc1581 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] 2 7 hc1582 hc1583 (by decide) hok1582 hok1583

def hc1579 : HCert := HCert.splitE 2 6 hc1580 hc1581
theorem hok1579 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] hc1579 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] 2 6 hc1580 hc1581 (by decide) hok1580 hok1581

def hc1577 : HCert := HCert.splitE 0 7 hc1578 hc1579
theorem hok1577 : checkH holes [⟨2, (some 2), 7, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] hc1577 = true :=
  @splitE_okH holes [⟨2, (some 2), 7, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] 0 7 hc1578 hc1579 (by decide) hok1578 hok1579

def hc1575 : HCert := HCert.splitE 0 6 hc1576 hc1577
theorem hok1575 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] hc1575 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] 0 6 hc1576 hc1577 (by decide) hok1576 hok1577

def hc1573 : HCert := HCert.splitE 2 5 hc1574 hc1575
theorem hok1573 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] hc1573 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 6, none⟩, ⟨442, none, 1, none⟩] 2 5 hc1574 hc1575 (by decide) hok1574 hok1575

def hc1571 : HCert := HCert.splitE 4 5 hc1572 hc1573
theorem hok1571 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 5, none⟩, ⟨442, none, 1, none⟩] hc1571 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 5, none⟩, ⟨442, none, 1, none⟩] 4 5 hc1572 hc1573 (by decide) hok1572 hok1573

def hc1569 : HCert := HCert.splitE 4 4 hc1570 hc1571
theorem hok1569 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 4, none⟩, ⟨442, none, 1, none⟩] hc1569 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨438, (some 438), 4, none⟩, ⟨442, none, 1, none⟩] 4 4 hc1570 hc1571 (by decide) hok1570 hok1571

def hc1567 : HCert := HCert.splitE 3 5 hc1568 hc1569
theorem hok1567 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨438, (some 438), 4, none⟩, ⟨442, none, 1, none⟩] hc1567 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨438, (some 438), 4, none⟩, ⟨442, none, 1, none⟩] 3 5 hc1568 hc1569 (by decide) hok1568 hok1569

def hc1565 : HCert := HCert.splitE 3 4 hc1566 hc1567
theorem hok1565 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨438, (some 438), 4, none⟩, ⟨442, none, 1, none⟩] hc1565 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨438, (some 438), 4, none⟩, ⟨442, none, 1, none⟩] 3 4 hc1566 hc1567 (by decide) hok1566 hok1567

def hc1563 : HCert := HCert.splitE 2 4 hc1564 hc1565
theorem hok1563 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨438, (some 438), 4, none⟩, ⟨442, none, 1, none⟩] hc1563 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨438, (some 438), 4, none⟩, ⟨442, none, 1, none⟩] 2 4 hc1564 hc1565 (by decide) hok1564 hok1565

def hc1561 : HCert := HCert.splitE 0 5 hc1562 hc1563
theorem hok1561 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨438, (some 438), 4, none⟩, ⟨442, none, 1, none⟩] hc1561 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨438, (some 438), 4, none⟩, ⟨442, none, 1, none⟩] 0 5 hc1562 hc1563 (by decide) hok1562 hok1563

def hc1559 : HCert := HCert.splitE 0 4 hc1560 hc1561
theorem hok1559 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨438, (some 438), 4, none⟩, ⟨442, none, 1, none⟩] hc1559 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨438, (some 438), 4, none⟩, ⟨442, none, 1, none⟩] 0 4 hc1560 hc1561 (by decide) hok1560 hok1561

def hc1557 : HCert := HCert.splitE 4 3 hc1558 hc1559
theorem hok1557 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨438, (some 438), 3, none⟩, ⟨442, none, 1, none⟩] hc1557 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨438, (some 438), 3, none⟩, ⟨442, none, 1, none⟩] 4 3 hc1558 hc1559 (by decide) hok1558 hok1559

def hc1555 : HCert := HCert.splitE 4 2 hc1556 hc1557
theorem hok1555 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] hc1555 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] 4 2 hc1556 hc1557 (by decide) hok1556 hok1557

def hc1553 : HCert := HCert.splitE 3 3 hc1554 hc1555
theorem hok1553 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] hc1553 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] 3 3 hc1554 hc1555 (by decide) hok1554 hok1555

def hc1551 : HCert := HCert.splitE 3 2 hc1552 hc1553
theorem hok1551 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] hc1551 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] 3 2 hc1552 hc1553 (by decide) hok1552 hok1553

def hc1549 : HCert := HCert.splitE 2 3 hc1550 hc1551
theorem hok1549 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] hc1549 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] 2 3 hc1550 hc1551 (by decide) hok1550 hok1551

def hc1547 : HCert := HCert.splitE 2 2 hc1548 hc1549
theorem hok1547 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] hc1547 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] 2 2 hc1548 hc1549 (by decide) hok1548 hok1549

def hc1546 : HCert := HCert.splitE 1 2 hc1547 hc1608
theorem hok1546 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] hc1546 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] 1 2 hc1547 hc1608 (by decide) hok1547 hok1608

def hc1544 : HCert := HCert.splitE 0 3 hc1545 hc1546
theorem hok1544 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] hc1544 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] 0 3 hc1545 hc1546 (by decide) hok1545 hok1546

def hc1542 : HCert := HCert.splitE 0 2 hc1543 hc1544
theorem hok1542 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] hc1542 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] 0 2 hc1543 hc1544 (by decide) hok1543 hok1544

def hc1540 : HCert := HCert.splitE 2 1 hc1541 hc1542
theorem hok1540 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] hc1540 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 2, none⟩, ⟨442, none, 1, none⟩] 2 1 hc1541 hc1542 (by decide) hok1541 hok1542

def hc1538 : HCert := HCert.splitE 4 1 hc1539 hc1540
theorem hok1538 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 1, none⟩, ⟨442, none, 1, none⟩] hc1538 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨438, (some 438), 1, none⟩, ⟨442, none, 1, none⟩] 4 1 hc1539 hc1540 (by decide) hok1539 hok1540

def hc1536 : HCert := HCert.splitE 3 1 hc1537 hc1538
theorem hok1536 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨442, none, 1, none⟩] hc1536 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨442, none, 1, none⟩] 3 1 hc1537 hc1538 (by decide) hok1537 hok1538

def hc1534 : HCert := HCert.splitE 1 1 hc1535 hc1536
theorem hok1534 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨442, none, 1, none⟩] hc1534 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨442, none, 1, none⟩] 1 1 hc1535 hc1536 (by decide) hok1535 hok1536

def hc1532 : HCert := HCert.splitE 0 1 hc1533 hc1534
theorem hok1532 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨442, none, 1, none⟩] hc1532 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨442, none, 1, none⟩] 0 1 hc1533 hc1534 (by decide) hok1533 hok1534

def hc1530 : HCert := HCert.splitP 5 441 hc1531 hc1532
theorem hok1530 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨439, none, 1, none⟩] hc1530 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨439, none, 1, none⟩] 5 441 hc1531 hc1532 (by decide) hok1531 hok1532

def hc1529 : HCert := HCert.tight 4 hc1530
theorem hok1529 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨20, none, 1, none⟩] hc1529 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨438, (some 438), 1, none⟩, ⟨20, none, 1, none⟩] 4 hc1530 (by decide) hok1530

def hc1670 : HCert := HCert.splitE 4 6 hc1671 hc1672
theorem hok1670 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] hc1670 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] 4 6 hc1671 hc1672 (by decide) hok1671 hok1672

def hc1668 : HCert := HCert.splitE 3 7 hc1669 hc1670
theorem hok1668 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] hc1668 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] 3 7 hc1669 hc1670 (by decide) hok1669 hok1670

def hc1666 : HCert := HCert.splitE 3 6 hc1667 hc1668
theorem hok1666 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] hc1666 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] 3 6 hc1667 hc1668 (by decide) hok1667 hok1668

def hc1664 : HCert := HCert.splitE 2 7 hc1665 hc1666
theorem hok1664 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] hc1664 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 7, none⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] 2 7 hc1665 hc1666 (by decide) hok1665 hok1666

def hc1662 : HCert := HCert.splitE 2 6 hc1663 hc1664
theorem hok1662 : checkH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] hc1662 = true :=
  @splitE_okH holes [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] 2 6 hc1663 hc1664 (by decide) hok1663 hok1664

def hc1660 : HCert := HCert.splitE 0 7 hc1661 hc1662
theorem hok1660 : checkH holes [⟨2, (some 2), 7, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] hc1660 = true :=
  @splitE_okH holes [⟨2, (some 2), 7, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] 0 7 hc1661 hc1662 (by decide) hok1661 hok1662

def hc1658 : HCert := HCert.splitE 0 6 hc1659 hc1660
theorem hok1658 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] hc1658 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 6, none⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] 0 6 hc1659 hc1660 (by decide) hok1659 hok1660

def hc1656 : HCert := HCert.splitE 2 5 hc1657 hc1658
theorem hok1656 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] hc1656 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] 2 5 hc1657 hc1658 (by decide) hok1657 hok1658

def hc1654 : HCert := HCert.splitE 4 5 hc1655 hc1656
theorem hok1654 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 5, none⟩, ⟨448, none, 1, none⟩] hc1654 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 5, none⟩, ⟨448, none, 1, none⟩] 4 5 hc1655 hc1656 (by decide) hok1655 hok1656

def hc1652 : HCert := HCert.splitE 4 4 hc1653 hc1654
theorem hok1652 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] hc1652 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 6, none⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] 4 4 hc1653 hc1654 (by decide) hok1653 hok1654

def hc1650 : HCert := HCert.splitE 3 5 hc1651 hc1652
theorem hok1650 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] hc1650 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 5, none⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] 3 5 hc1651 hc1652 (by decide) hok1651 hok1652

def hc1648 : HCert := HCert.splitE 3 4 hc1649 hc1650
theorem hok1648 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] hc1648 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 5, none⟩, ⟨18, (some 18), 4, none⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] 3 4 hc1649 hc1650 (by decide) hok1649 hok1650

def hc1646 : HCert := HCert.splitE 2 4 hc1647 hc1648
theorem hok1646 : checkH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] hc1646 = true :=
  @splitE_okH holes [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] 2 4 hc1647 hc1648 (by decide) hok1647 hok1648

def hc1644 : HCert := HCert.splitE 0 5 hc1645 hc1646
theorem hok1644 : checkH holes [⟨2, (some 2), 5, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] hc1644 = true :=
  @splitE_okH holes [⟨2, (some 2), 5, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] 0 5 hc1645 hc1646 (by decide) hok1645 hok1646

def hc1642 : HCert := HCert.splitE 0 4 hc1643 hc1644
theorem hok1642 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] hc1642 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] 0 4 hc1643 hc1644 (by decide) hok1643 hok1644

def hc1640 : HCert := HCert.splitE 4 3 hc1641 hc1642
theorem hok1640 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨442, (some 442), 3, none⟩, ⟨448, none, 1, none⟩] hc1640 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨442, (some 442), 3, none⟩, ⟨448, none, 1, none⟩] 4 3 hc1641 hc1642 (by decide) hok1641 hok1642

def hc1638 : HCert := HCert.splitE 4 2 hc1639 hc1640
theorem hok1638 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] hc1638 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 4, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] 4 2 hc1639 hc1640 (by decide) hok1639 hok1640

def hc1636 : HCert := HCert.splitE 3 3 hc1637 hc1638
theorem hok1636 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] hc1636 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 3, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] 3 3 hc1637 hc1638 (by decide) hok1637 hok1638

def hc1634 : HCert := HCert.splitE 3 2 hc1635 hc1636
theorem hok1634 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] hc1634 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 4, none⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] 3 2 hc1635 hc1636 (by decide) hok1635 hok1636

def hc1632 : HCert := HCert.splitE 2 3 hc1633 hc1634
theorem hok1632 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] hc1632 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 3, none⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] 2 3 hc1633 hc1634 (by decide) hok1633 hok1634

def hc1630 : HCert := HCert.splitE 2 2 hc1631 hc1632
theorem hok1630 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] hc1630 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, (some 2)⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] 2 2 hc1631 hc1632 (by decide) hok1631 hok1632

def hc1629 : HCert := HCert.splitE 1 2 hc1630 hc1673
theorem hok1629 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] hc1629 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] 1 2 hc1630 hc1673 (by decide) hok1630 hok1673

def hc1627 : HCert := HCert.splitE 0 3 hc1628 hc1629
theorem hok1627 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] hc1627 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] 0 3 hc1628 hc1629 (by decide) hok1628 hok1629

def hc1625 : HCert := HCert.splitE 0 2 hc1626 hc1627
theorem hok1625 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] hc1625 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 2, none⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] 0 2 hc1626 hc1627 (by decide) hok1626 hok1627

def hc1623 : HCert := HCert.splitE 2 1 hc1624 hc1625
theorem hok1623 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] hc1623 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] 2 1 hc1624 hc1625 (by decide) hok1624 hok1625

def hc1621 : HCert := HCert.splitE 4 1 hc1622 hc1623
theorem hok1621 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 1, none⟩, ⟨448, none, 1, none⟩] hc1621 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 2, none⟩, ⟨442, (some 442), 1, none⟩, ⟨448, none, 1, none⟩] 4 1 hc1622 hc1623 (by decide) hok1622 hok1623

def hc1619 : HCert := HCert.splitE 3 1 hc1620 hc1621
theorem hok1619 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨448, none, 1, none⟩] hc1619 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨448, none, 1, none⟩] 3 1 hc1620 hc1621 (by decide) hok1620 hok1621

def hc1617 : HCert := HCert.splitE 1 1 hc1618 hc1619
theorem hok1617 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨448, none, 1, none⟩] hc1617 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨448, none, 1, none⟩] 1 1 hc1618 hc1619 (by decide) hok1618 hok1619

def hc1615 : HCert := HCert.splitE 0 1 hc1616 hc1617
theorem hok1615 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨448, none, 1, none⟩] hc1615 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨448, none, 1, none⟩] 0 1 hc1616 hc1617 (by decide) hok1616 hok1617

def hc1613 : HCert := HCert.splitP 5 447 hc1614 hc1615
theorem hok1613 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨443, none, 1, none⟩] hc1613 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨443, none, 1, none⟩] 5 447 hc1614 hc1615 (by decide) hok1614 hok1615

def hc1612 : HCert := HCert.tight 4 hc1613
theorem hok1612 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨20, none, 1, none⟩] hc1612 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨20, none, 1, none⟩] 4 hc1613 (by decide) hok1613

def hc1740 : HCert := HCert.splitP 4 562 hc1741 hc1742
theorem hok1740 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨562, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1740 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨562, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 562 hc1741 hc1742 (by decide) hok1741 hok1742

def hc1738 : HCert := HCert.splitP 4 561 hc1739 hc1740
theorem hok1738 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨557, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1738 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨557, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 561 hc1739 hc1740 (by decide) hok1739 hok1740

def hc1736 : HCert := HCert.splitP 4 556 hc1737 hc1738
theorem hok1736 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨556, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1736 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨556, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 556 hc1737 hc1738 (by decide) hok1737 hok1738

def hc1734 : HCert := HCert.splitP 4 555 hc1735 hc1736
theorem hok1734 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨547, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1734 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨547, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 555 hc1735 hc1736 (by decide) hok1735 hok1736

def hc1732 : HCert := HCert.splitP 4 546 hc1733 hc1734
theorem hok1732 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨546, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1732 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨546, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 546 hc1733 hc1734 (by decide) hok1733 hok1734

def hc1730 : HCert := HCert.splitP 4 545 hc1731 hc1732
theorem hok1730 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨541, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1730 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨541, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 545 hc1731 hc1732 (by decide) hok1731 hok1732

def hc1728 : HCert := HCert.splitP 4 540 hc1729 hc1730
theorem hok1728 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨540, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1728 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨540, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 540 hc1729 hc1730 (by decide) hok1729 hok1730

def hc1726 : HCert := HCert.splitP 4 539 hc1727 hc1728
theorem hok1726 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨523, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1726 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨523, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 539 hc1727 hc1728 (by decide) hok1727 hok1728

def hc1724 : HCert := HCert.splitP 4 522 hc1725 hc1726
theorem hok1724 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨522, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1724 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨522, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 522 hc1725 hc1726 (by decide) hok1725 hok1726

def hc1722 : HCert := HCert.splitP 4 521 hc1723 hc1724
theorem hok1722 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨521, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1722 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨521, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 521 hc1723 hc1724 (by decide) hok1723 hok1724

def hc1720 : HCert := HCert.splitP 4 520 hc1721 hc1722
theorem hok1720 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨520, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1720 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨520, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 520 hc1721 hc1722 (by decide) hok1721 hok1722

def hc1718 : HCert := HCert.splitP 4 519 hc1719 hc1720
theorem hok1718 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨509, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1718 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨509, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 519 hc1719 hc1720 (by decide) hok1719 hok1720

def hc1716 : HCert := HCert.splitP 4 508 hc1717 hc1718
theorem hok1716 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨508, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1716 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨508, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 508 hc1717 hc1718 (by decide) hok1717 hok1718

def hc1714 : HCert := HCert.splitP 4 507 hc1715 hc1716
theorem hok1714 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨503, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1714 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨503, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 507 hc1715 hc1716 (by decide) hok1715 hok1716

def hc1712 : HCert := HCert.splitP 4 502 hc1713 hc1714
theorem hok1712 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨502, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1712 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨502, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 502 hc1713 hc1714 (by decide) hok1713 hok1714

def hc1710 : HCert := HCert.splitP 4 501 hc1711 hc1712
theorem hok1710 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨499, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1710 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨499, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 501 hc1711 hc1712 (by decide) hok1711 hok1712

def hc1708 : HCert := HCert.splitP 4 498 hc1709 hc1710
theorem hok1708 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨498, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1708 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨498, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 498 hc1709 hc1710 (by decide) hok1709 hok1710

def hc1706 : HCert := HCert.splitP 4 497 hc1707 hc1708
theorem hok1706 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨491, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1706 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨491, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 497 hc1707 hc1708 (by decide) hok1707 hok1708

def hc1704 : HCert := HCert.splitP 4 490 hc1705 hc1706
theorem hok1704 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨490, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1704 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨490, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 490 hc1705 hc1706 (by decide) hok1705 hok1706

def hc1702 : HCert := HCert.splitP 4 489 hc1703 hc1704
theorem hok1702 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨487, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1702 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨487, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 489 hc1703 hc1704 (by decide) hok1703 hok1704

def hc1700 : HCert := HCert.splitP 4 486 hc1701 hc1702
theorem hok1700 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨486, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1700 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨486, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 486 hc1701 hc1702 (by decide) hok1701 hok1702

def hc1698 : HCert := HCert.splitP 4 485 hc1699 hc1700
theorem hok1698 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨479, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1698 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨479, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 485 hc1699 hc1700 (by decide) hok1699 hok1700

def hc1696 : HCert := HCert.splitP 4 478 hc1697 hc1698
theorem hok1696 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨478, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1696 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨478, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 478 hc1697 hc1698 (by decide) hok1697 hok1698

def hc1694 : HCert := HCert.splitP 4 477 hc1695 hc1696
theorem hok1694 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨467, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1694 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨467, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 477 hc1695 hc1696 (by decide) hok1695 hok1696

def hc1692 : HCert := HCert.splitP 4 466 hc1693 hc1694
theorem hok1692 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨466, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1692 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨466, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 466 hc1693 hc1694 (by decide) hok1693 hok1694

def hc1690 : HCert := HCert.splitP 4 465 hc1691 hc1692
theorem hok1690 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨463, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1690 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨463, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 465 hc1691 hc1692 (by decide) hok1691 hok1692

def hc1688 : HCert := HCert.splitP 4 462 hc1689 hc1690
theorem hok1688 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨462, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1688 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨462, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 462 hc1689 hc1690 (by decide) hok1689 hok1690

def hc1686 : HCert := HCert.splitP 4 461 hc1687 hc1688
theorem hok1686 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨461, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1686 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨461, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 461 hc1687 hc1688 (by decide) hok1687 hok1688

def hc1684 : HCert := HCert.splitP 4 460 hc1685 hc1686
theorem hok1684 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨460, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1684 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨460, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 460 hc1685 hc1686 (by decide) hok1685 hok1686

def hc1682 : HCert := HCert.splitP 4 459 hc1683 hc1684
theorem hok1682 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨457, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1682 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨457, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 459 hc1683 hc1684 (by decide) hok1683 hok1684

def hc1680 : HCert := HCert.splitP 4 456 hc1681 hc1682
theorem hok1680 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨456, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1680 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨456, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 456 hc1681 hc1682 (by decide) hok1681 hok1682

def hc1678 : HCert := HCert.splitP 4 455 hc1679 hc1680
theorem hok1678 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨449, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1678 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨449, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 455 hc1679 hc1680 (by decide) hok1679 hok1680

def hc1676 : HCert := HCert.splitP 4 448 hc1677 hc1678
theorem hok1676 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨448, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1676 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨448, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 448 hc1677 hc1678 (by decide) hok1677 hok1678

def hc1674 : HCert := HCert.splitP 4 447 hc1675 hc1676
theorem hok1674 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨443, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1674 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨443, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 447 hc1675 hc1676 (by decide) hok1675 hok1676

def hc1611 : HCert := HCert.splitP 4 442 hc1612 hc1674
theorem hok1611 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨442, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1611 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨442, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 442 hc1612 hc1674 (by decide) hok1612 hok1674

def hc1609 : HCert := HCert.splitP 4 441 hc1610 hc1611
theorem hok1609 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨439, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1609 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨439, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 441 hc1610 hc1611 (by decide) hok1610 hok1611

def hc1528 : HCert := HCert.splitP 4 438 hc1529 hc1609
theorem hok1528 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨438, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1528 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨438, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 438 hc1529 hc1609 (by decide) hok1529 hok1609

def hc1526 : HCert := HCert.splitP 4 437 hc1527 hc1528
theorem hok1526 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨433, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1526 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨433, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 437 hc1527 hc1528 (by decide) hok1527 hok1528

def hc1421 : HCert := HCert.splitP 4 432 hc1422 hc1526
theorem hok1421 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨432, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1421 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨432, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 432 hc1422 hc1526 (by decide) hok1422 hok1526

def hc1419 : HCert := HCert.splitP 4 431 hc1420 hc1421
theorem hok1419 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨431, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1419 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨431, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 431 hc1420 hc1421 (by decide) hok1420 hok1421

def hc1304 : HCert := HCert.splitP 4 430 hc1305 hc1419
theorem hok1304 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨430, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1304 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨430, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 430 hc1305 hc1419 (by decide) hok1305 hok1419

def hc1302 : HCert := HCert.splitP 4 429 hc1303 hc1304
theorem hok1302 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨421, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1302 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨421, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 429 hc1303 hc1304 (by decide) hok1303 hok1304

def hc1299 : HCert := HCert.splitP 4 420 hc1300 hc1302
theorem hok1299 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨420, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1299 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨420, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 420 hc1300 hc1302 (by decide) hok1300 hok1302

def hc1297 : HCert := HCert.splitP 4 419 hc1298 hc1299
theorem hok1297 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨419, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1297 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨419, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 419 hc1298 hc1299 (by decide) hok1298 hok1299

def hc1294 : HCert := HCert.splitP 4 418 hc1295 hc1297
theorem hok1294 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨418, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1294 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨418, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 418 hc1295 hc1297 (by decide) hok1295 hok1297

def hc1292 : HCert := HCert.splitP 4 417 hc1293 hc1294
theorem hok1292 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨409, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1292 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨409, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 417 hc1293 hc1294 (by decide) hok1293 hok1294

def hc1290 : HCert := HCert.splitP 4 408 hc1291 hc1292
theorem hok1290 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨408, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1290 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨408, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 408 hc1291 hc1292 (by decide) hok1291 hok1292

def hc1288 : HCert := HCert.splitP 4 407 hc1289 hc1290
theorem hok1288 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨401, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1288 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨401, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 407 hc1289 hc1290 (by decide) hok1289 hok1290

def hc1286 : HCert := HCert.splitP 4 400 hc1287 hc1288
theorem hok1286 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨400, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1286 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨400, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 400 hc1287 hc1288 (by decide) hok1287 hok1288

def hc1284 : HCert := HCert.splitP 4 399 hc1285 hc1286
theorem hok1284 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨397, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1284 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨397, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 399 hc1285 hc1286 (by decide) hok1285 hok1286

def hc1282 : HCert := HCert.splitP 4 396 hc1283 hc1284
theorem hok1282 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨396, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1282 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨396, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 396 hc1283 hc1284 (by decide) hok1283 hok1284

def hc1280 : HCert := HCert.splitP 4 395 hc1281 hc1282
theorem hok1280 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨389, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1280 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨389, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 395 hc1281 hc1282 (by decide) hok1281 hok1282

def hc1278 : HCert := HCert.splitP 4 388 hc1279 hc1280
theorem hok1278 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨388, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1278 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨388, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 388 hc1279 hc1280 (by decide) hok1279 hok1280

def hc1276 : HCert := HCert.splitP 4 387 hc1277 hc1278
theorem hok1276 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨383, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1276 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨383, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 387 hc1277 hc1278 (by decide) hok1277 hok1278

def hc1274 : HCert := HCert.splitP 4 382 hc1275 hc1276
theorem hok1274 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨382, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1274 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨382, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 382 hc1275 hc1276 (by decide) hok1275 hok1276

def hc1272 : HCert := HCert.splitP 4 381 hc1273 hc1274
theorem hok1272 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨379, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1272 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨379, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 381 hc1273 hc1274 (by decide) hok1273 hok1274

def hc1270 : HCert := HCert.splitP 4 378 hc1271 hc1272
theorem hok1270 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨378, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1270 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨378, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 378 hc1271 hc1272 (by decide) hok1271 hok1272

def hc1268 : HCert := HCert.splitP 4 377 hc1269 hc1270
theorem hok1268 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨373, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1268 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨373, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 377 hc1269 hc1270 (by decide) hok1269 hok1270

def hc1266 : HCert := HCert.splitP 4 372 hc1267 hc1268
theorem hok1266 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨372, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1266 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨372, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 372 hc1267 hc1268 (by decide) hok1267 hok1268

def hc1264 : HCert := HCert.splitP 4 371 hc1265 hc1266
theorem hok1264 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨367, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1264 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨367, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 371 hc1265 hc1266 (by decide) hok1265 hok1266

def hc1262 : HCert := HCert.splitP 4 366 hc1263 hc1264
theorem hok1262 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨366, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1262 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨366, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 366 hc1263 hc1264 (by decide) hok1263 hok1264

def hc1260 : HCert := HCert.splitP 4 365 hc1261 hc1262
theorem hok1260 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨359, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1260 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨359, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 365 hc1261 hc1262 (by decide) hok1261 hok1262

def hc1258 : HCert := HCert.splitP 4 358 hc1259 hc1260
theorem hok1258 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨358, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1258 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨358, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 358 hc1259 hc1260 (by decide) hok1259 hok1260

def hc1256 : HCert := HCert.splitP 4 357 hc1257 hc1258
theorem hok1256 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨353, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1256 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨353, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 357 hc1257 hc1258 (by decide) hok1257 hok1258

def hc1254 : HCert := HCert.splitP 4 352 hc1255 hc1256
theorem hok1254 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨352, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1254 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨352, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 352 hc1255 hc1256 (by decide) hok1255 hok1256

def hc1252 : HCert := HCert.splitP 4 351 hc1253 hc1254
theorem hok1252 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨349, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1252 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨349, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 351 hc1253 hc1254 (by decide) hok1253 hok1254

def hc1250 : HCert := HCert.splitP 4 348 hc1251 hc1252
theorem hok1250 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨348, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1250 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨348, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 348 hc1251 hc1252 (by decide) hok1251 hok1252

def hc1248 : HCert := HCert.splitP 4 347 hc1249 hc1250
theorem hok1248 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨347, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1248 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨347, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 347 hc1249 hc1250 (by decide) hok1249 hok1250

def hc1246 : HCert := HCert.splitP 4 346 hc1247 hc1248
theorem hok1246 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨346, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1246 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨346, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 346 hc1247 hc1248 (by decide) hok1247 hok1248

def hc1244 : HCert := HCert.splitP 4 345 hc1245 hc1246
theorem hok1244 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨337, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1244 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨337, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 345 hc1245 hc1246 (by decide) hok1245 hok1246

def hc1242 : HCert := HCert.splitP 4 336 hc1243 hc1244
theorem hok1242 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨336, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1242 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨336, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 336 hc1243 hc1244 (by decide) hok1243 hok1244

def hc1240 : HCert := HCert.splitP 4 335 hc1241 hc1242
theorem hok1240 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨331, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1240 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨331, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 335 hc1241 hc1242 (by decide) hok1241 hok1242

def hc1238 : HCert := HCert.splitP 4 330 hc1239 hc1240
theorem hok1238 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨330, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1238 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨330, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 330 hc1239 hc1240 (by decide) hok1239 hok1240

def hc1236 : HCert := HCert.splitP 4 329 hc1237 hc1238
theorem hok1236 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨317, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1236 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨317, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 329 hc1237 hc1238 (by decide) hok1237 hok1238

def hc1234 : HCert := HCert.splitP 4 316 hc1235 hc1236
theorem hok1234 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨316, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1234 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨316, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 316 hc1235 hc1236 (by decide) hok1235 hok1236

def hc1232 : HCert := HCert.splitP 4 315 hc1233 hc1234
theorem hok1232 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨313, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1232 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨313, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 315 hc1233 hc1234 (by decide) hok1233 hok1234

def hc1230 : HCert := HCert.splitP 4 312 hc1231 hc1232
theorem hok1230 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨312, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1230 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨312, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 312 hc1231 hc1232 (by decide) hok1231 hok1232

def hc1228 : HCert := HCert.splitP 4 311 hc1229 hc1230
theorem hok1228 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨311, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1228 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨311, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 311 hc1229 hc1230 (by decide) hok1229 hok1230

def hc1226 : HCert := HCert.splitP 4 310 hc1227 hc1228
theorem hok1226 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨310, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1226 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨310, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 310 hc1227 hc1228 (by decide) hok1227 hok1228

def hc1224 : HCert := HCert.splitP 4 309 hc1225 hc1226
theorem hok1224 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨307, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1224 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨307, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 309 hc1225 hc1226 (by decide) hok1225 hok1226

def hc1222 : HCert := HCert.splitP 4 306 hc1223 hc1224
theorem hok1222 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨306, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1222 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨306, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 306 hc1223 hc1224 (by decide) hok1223 hok1224

def hc1220 : HCert := HCert.splitP 4 305 hc1221 hc1222
theorem hok1220 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨293, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1220 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨293, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 305 hc1221 hc1222 (by decide) hok1221 hok1222

def hc1218 : HCert := HCert.splitP 4 292 hc1219 hc1220
theorem hok1218 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨292, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1218 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨292, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 292 hc1219 hc1220 (by decide) hok1219 hok1220

def hc1216 : HCert := HCert.splitP 4 291 hc1217 hc1218
theorem hok1216 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨283, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1216 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨283, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 291 hc1217 hc1218 (by decide) hok1217 hok1218

def hc1214 : HCert := HCert.splitP 4 282 hc1215 hc1216
theorem hok1214 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨282, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1214 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨282, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 282 hc1215 hc1216 (by decide) hok1215 hok1216

def hc1212 : HCert := HCert.splitP 4 281 hc1213 hc1214
theorem hok1212 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨281, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1212 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨281, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 281 hc1213 hc1214 (by decide) hok1213 hok1214

def hc1210 : HCert := HCert.splitP 4 280 hc1211 hc1212
theorem hok1210 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨280, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1210 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨280, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 280 hc1211 hc1212 (by decide) hok1211 hok1212

def hc1208 : HCert := HCert.splitP 4 279 hc1209 hc1210
theorem hok1208 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨277, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1208 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨277, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 279 hc1209 hc1210 (by decide) hok1209 hok1210

def hc1206 : HCert := HCert.splitP 4 276 hc1207 hc1208
theorem hok1206 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨276, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1206 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨276, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 276 hc1207 hc1208 (by decide) hok1207 hok1208

def hc1204 : HCert := HCert.splitP 4 275 hc1205 hc1206
theorem hok1204 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨271, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1204 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨271, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 275 hc1205 hc1206 (by decide) hok1205 hok1206

def hc1202 : HCert := HCert.splitP 4 270 hc1203 hc1204
theorem hok1202 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨270, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1202 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨270, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 270 hc1203 hc1204 (by decide) hok1203 hok1204

def hc1200 : HCert := HCert.splitP 4 269 hc1201 hc1202
theorem hok1200 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨269, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1200 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨269, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 269 hc1201 hc1202 (by decide) hok1201 hok1202

def hc1198 : HCert := HCert.splitP 4 268 hc1199 hc1200
theorem hok1198 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨268, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1198 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨268, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 268 hc1199 hc1200 (by decide) hok1199 hok1200

def hc1196 : HCert := HCert.splitP 4 267 hc1197 hc1198
theorem hok1196 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨263, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1196 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨263, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 267 hc1197 hc1198 (by decide) hok1197 hok1198

def hc1194 : HCert := HCert.splitP 4 262 hc1195 hc1196
theorem hok1194 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨262, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1194 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨262, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 262 hc1195 hc1196 (by decide) hok1195 hok1196

def hc1192 : HCert := HCert.splitP 4 261 hc1193 hc1194
theorem hok1192 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨257, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1192 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨257, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 261 hc1193 hc1194 (by decide) hok1193 hok1194

def hc1190 : HCert := HCert.splitP 4 256 hc1191 hc1192
theorem hok1190 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨256, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1190 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨256, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 256 hc1191 hc1192 (by decide) hok1191 hok1192

def hc1188 : HCert := HCert.splitP 4 255 hc1189 hc1190
theorem hok1188 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨251, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1188 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨251, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 255 hc1189 hc1190 (by decide) hok1189 hok1190

def hc1186 : HCert := HCert.splitP 4 250 hc1187 hc1188
theorem hok1186 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨250, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1186 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨250, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 250 hc1187 hc1188 (by decide) hok1187 hok1188

def hc1184 : HCert := HCert.splitP 4 249 hc1185 hc1186
theorem hok1184 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨241, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1184 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨241, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 249 hc1185 hc1186 (by decide) hok1185 hok1186

def hc1182 : HCert := HCert.splitP 4 240 hc1183 hc1184
theorem hok1182 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨240, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1182 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨240, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 240 hc1183 hc1184 (by decide) hok1183 hok1184

def hc1180 : HCert := HCert.splitP 4 239 hc1181 hc1182
theorem hok1180 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨239, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1180 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨239, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 239 hc1181 hc1182 (by decide) hok1181 hok1182

def hc1178 : HCert := HCert.splitP 4 238 hc1179 hc1180
theorem hok1178 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨238, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1178 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨238, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 238 hc1179 hc1180 (by decide) hok1179 hok1180

def hc1176 : HCert := HCert.splitP 4 237 hc1177 hc1178
theorem hok1176 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨233, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1176 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨233, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 237 hc1177 hc1178 (by decide) hok1177 hok1178

def hc1174 : HCert := HCert.splitP 4 232 hc1175 hc1176
theorem hok1174 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨232, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1174 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨232, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 232 hc1175 hc1176 (by decide) hok1175 hok1176

def hc1172 : HCert := HCert.splitP 4 231 hc1173 hc1174
theorem hok1172 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨229, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1172 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨229, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 231 hc1173 hc1174 (by decide) hok1173 hok1174

def hc1170 : HCert := HCert.splitP 4 228 hc1171 hc1172
theorem hok1170 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨228, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1170 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨228, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 228 hc1171 hc1172 (by decide) hok1171 hok1172

def hc1168 : HCert := HCert.splitP 4 227 hc1169 hc1170
theorem hok1168 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨227, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1168 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨227, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 227 hc1169 hc1170 (by decide) hok1169 hok1170

def hc1166 : HCert := HCert.splitP 4 226 hc1167 hc1168
theorem hok1166 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨226, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1166 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨226, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 226 hc1167 hc1168 (by decide) hok1167 hok1168

def hc1164 : HCert := HCert.splitP 4 225 hc1165 hc1166
theorem hok1164 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨223, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1164 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨223, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 225 hc1165 hc1166 (by decide) hok1165 hok1166

def hc1162 : HCert := HCert.splitP 4 222 hc1163 hc1164
theorem hok1162 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨222, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1162 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨222, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 222 hc1163 hc1164 (by decide) hok1163 hok1164

def hc1160 : HCert := HCert.splitP 4 221 hc1161 hc1162
theorem hok1160 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨211, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1160 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨211, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 221 hc1161 hc1162 (by decide) hok1161 hok1162

def hc1158 : HCert := HCert.splitP 4 210 hc1159 hc1160
theorem hok1158 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨210, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1158 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨210, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 210 hc1159 hc1160 (by decide) hok1159 hok1160

def hc1156 : HCert := HCert.splitP 4 209 hc1157 hc1158
theorem hok1156 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨199, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1156 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨199, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 209 hc1157 hc1158 (by decide) hok1157 hok1158

def hc1154 : HCert := HCert.splitP 4 198 hc1155 hc1156
theorem hok1154 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨198, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1154 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨198, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 198 hc1155 hc1156 (by decide) hok1155 hok1156

def hc1152 : HCert := HCert.splitP 4 197 hc1153 hc1154
theorem hok1152 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨197, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1152 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨197, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 197 hc1153 hc1154 (by decide) hok1153 hok1154

def hc1150 : HCert := HCert.splitP 4 196 hc1151 hc1152
theorem hok1150 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨196, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1150 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨196, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 196 hc1151 hc1152 (by decide) hok1151 hok1152

def hc1148 : HCert := HCert.splitP 4 195 hc1149 hc1150
theorem hok1148 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨193, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1148 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨193, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 195 hc1149 hc1150 (by decide) hok1149 hok1150

def hc1146 : HCert := HCert.splitP 4 192 hc1147 hc1148
theorem hok1146 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1146 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨192, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 192 hc1147 hc1148 (by decide) hok1147 hok1148

def hc1144 : HCert := HCert.splitP 4 191 hc1145 hc1146
theorem hok1144 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨191, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1144 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨191, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 191 hc1145 hc1146 (by decide) hok1145 hok1146

def hc1142 : HCert := HCert.splitP 4 190 hc1143 hc1144
theorem hok1142 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1142 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨190, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 190 hc1143 hc1144 (by decide) hok1143 hok1144

def hc1140 : HCert := HCert.splitP 4 189 hc1141 hc1142
theorem hok1140 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨181, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1140 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨181, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 189 hc1141 hc1142 (by decide) hok1141 hok1142

def hc1138 : HCert := HCert.splitP 4 180 hc1139 hc1140
theorem hok1138 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨180, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1138 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨180, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 180 hc1139 hc1140 (by decide) hok1139 hok1140

def hc1136 : HCert := HCert.splitP 4 179 hc1137 hc1138
theorem hok1136 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨179, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1136 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨179, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 179 hc1137 hc1138 (by decide) hok1137 hok1138

def hc1134 : HCert := HCert.splitP 4 178 hc1135 hc1136
theorem hok1134 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨178, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1134 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨178, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 178 hc1135 hc1136 (by decide) hok1135 hok1136

def hc1132 : HCert := HCert.splitP 4 177 hc1133 hc1134
theorem hok1132 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨173, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1132 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨173, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 177 hc1133 hc1134 (by decide) hok1133 hok1134

def hc1130 : HCert := HCert.splitP 4 172 hc1131 hc1132
theorem hok1130 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1130 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨172, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 172 hc1131 hc1132 (by decide) hok1131 hok1132

def hc1128 : HCert := HCert.splitP 4 171 hc1129 hc1130
theorem hok1128 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨167, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1128 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨167, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 171 hc1129 hc1130 (by decide) hok1129 hok1130

def hc1126 : HCert := HCert.splitP 4 166 hc1127 hc1128
theorem hok1126 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1126 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨166, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 166 hc1127 hc1128 (by decide) hok1127 hok1128

def hc1124 : HCert := HCert.splitP 4 165 hc1125 hc1126
theorem hok1124 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨163, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1124 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨163, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 165 hc1125 hc1126 (by decide) hok1125 hok1126

def hc1122 : HCert := HCert.splitP 4 162 hc1123 hc1124
theorem hok1122 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨162, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1122 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨162, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 162 hc1123 hc1124 (by decide) hok1123 hok1124

def hc1120 : HCert := HCert.splitP 4 161 hc1121 hc1122
theorem hok1120 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨157, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1120 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨157, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 161 hc1121 hc1122 (by decide) hok1121 hok1122

def hc1118 : HCert := HCert.splitP 4 156 hc1119 hc1120
theorem hok1118 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1118 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨156, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 156 hc1119 hc1120 (by decide) hok1119 hok1120

def hc1116 : HCert := HCert.splitP 4 155 hc1117 hc1118
theorem hok1116 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨151, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1116 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨151, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 155 hc1117 hc1118 (by decide) hok1117 hok1118

def hc1114 : HCert := HCert.splitP 4 150 hc1115 hc1116
theorem hok1114 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨150, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1114 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨150, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 150 hc1115 hc1116 (by decide) hok1115 hok1116

def hc1112 : HCert := HCert.splitP 4 149 hc1113 hc1114
theorem hok1112 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨149, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1112 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨149, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 149 hc1113 hc1114 (by decide) hok1113 hok1114

def hc1110 : HCert := HCert.splitP 4 148 hc1111 hc1112
theorem hok1110 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨148, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1110 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨148, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 148 hc1111 hc1112 (by decide) hok1111 hok1112

def hc1108 : HCert := HCert.splitP 4 147 hc1109 hc1110
theorem hok1108 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨139, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1108 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨139, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 147 hc1109 hc1110 (by decide) hok1109 hok1110

def hc1106 : HCert := HCert.splitP 4 138 hc1107 hc1108
theorem hok1106 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1106 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨138, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 138 hc1107 hc1108 (by decide) hok1107 hok1108

def hc1104 : HCert := HCert.splitP 4 137 hc1105 hc1106
theorem hok1104 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨137, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1104 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨137, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 137 hc1105 hc1106 (by decide) hok1105 hok1106

def hc1102 : HCert := HCert.splitP 4 136 hc1103 hc1104
theorem hok1102 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨136, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1102 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨136, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 136 hc1103 hc1104 (by decide) hok1103 hok1104

def hc1100 : HCert := HCert.splitP 4 135 hc1101 hc1102
theorem hok1100 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨131, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1100 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨131, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 135 hc1101 hc1102 (by decide) hok1101 hok1102

def hc1098 : HCert := HCert.splitP 4 130 hc1099 hc1100
theorem hok1098 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨130, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1098 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨130, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 130 hc1099 hc1100 (by decide) hok1099 hok1100

def hc1096 : HCert := HCert.splitP 4 129 hc1097 hc1098
theorem hok1096 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨127, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1096 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨127, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 129 hc1097 hc1098 (by decide) hok1097 hok1098

def hc1094 : HCert := HCert.splitP 4 126 hc1095 hc1096
theorem hok1094 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨126, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1094 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨126, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 126 hc1095 hc1096 (by decide) hok1095 hok1096

def hc1092 : HCert := HCert.splitP 4 125 hc1093 hc1094
theorem hok1092 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨113, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1092 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨113, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 125 hc1093 hc1094 (by decide) hok1093 hok1094

def hc1090 : HCert := HCert.splitP 4 112 hc1091 hc1092
theorem hok1090 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨112, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1090 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨112, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 112 hc1091 hc1092 (by decide) hok1091 hok1092

def hc1088 : HCert := HCert.splitP 4 111 hc1089 hc1090
theorem hok1088 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨109, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1088 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨109, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 111 hc1089 hc1090 (by decide) hok1089 hok1090

def hc1086 : HCert := HCert.splitP 4 108 hc1087 hc1088
theorem hok1086 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨108, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1086 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨108, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 108 hc1087 hc1088 (by decide) hok1087 hok1088

def hc1084 : HCert := HCert.splitP 4 107 hc1085 hc1086
theorem hok1084 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨107, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1084 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨107, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 107 hc1085 hc1086 (by decide) hok1085 hok1086

def hc1082 : HCert := HCert.splitP 4 106 hc1083 hc1084
theorem hok1082 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨106, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1082 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨106, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 106 hc1083 hc1084 (by decide) hok1083 hok1084

def hc1080 : HCert := HCert.splitP 4 105 hc1081 hc1082
theorem hok1080 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨103, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1080 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨103, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 105 hc1081 hc1082 (by decide) hok1081 hok1082

def hc1078 : HCert := HCert.splitP 4 102 hc1079 hc1080
theorem hok1078 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨102, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1078 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨102, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 102 hc1079 hc1080 (by decide) hok1079 hok1080

def hc1076 : HCert := HCert.splitP 4 101 hc1077 hc1078
theorem hok1076 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨101, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1076 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨101, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 101 hc1077 hc1078 (by decide) hok1077 hok1078

def hc1074 : HCert := HCert.splitP 4 100 hc1075 hc1076
theorem hok1074 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨100, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1074 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨100, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 100 hc1075 hc1076 (by decide) hok1075 hok1076

def hc1072 : HCert := HCert.splitP 4 99 hc1073 hc1074
theorem hok1072 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨97, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1072 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨97, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 99 hc1073 hc1074 (by decide) hok1073 hok1074

def hc1070 : HCert := HCert.splitP 4 96 hc1071 hc1072
theorem hok1070 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨96, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1070 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨96, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 96 hc1071 hc1072 (by decide) hok1071 hok1072

def hc1068 : HCert := HCert.splitP 4 95 hc1069 hc1070
theorem hok1068 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨89, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1068 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨89, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 95 hc1069 hc1070 (by decide) hok1069 hok1070

def hc1066 : HCert := HCert.splitP 4 88 hc1067 hc1068
theorem hok1066 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨88, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1066 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨88, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 88 hc1067 hc1068 (by decide) hok1067 hok1068

def hc1064 : HCert := HCert.splitP 4 87 hc1065 hc1066
theorem hok1064 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨83, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1064 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨83, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 87 hc1065 hc1066 (by decide) hok1065 hok1066

def hc1062 : HCert := HCert.splitP 4 82 hc1063 hc1064
theorem hok1062 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨82, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1062 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨82, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 82 hc1063 hc1064 (by decide) hok1063 hok1064

def hc1060 : HCert := HCert.splitP 4 81 hc1061 hc1062
theorem hok1060 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨79, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1060 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨79, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 81 hc1061 hc1062 (by decide) hok1061 hok1062

def hc1058 : HCert := HCert.splitP 4 78 hc1059 hc1060
theorem hok1058 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨78, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1058 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨78, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 78 hc1059 hc1060 (by decide) hok1059 hok1060

def hc1056 : HCert := HCert.splitP 4 77 hc1057 hc1058
theorem hok1056 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨73, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1056 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨73, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 77 hc1057 hc1058 (by decide) hok1057 hok1058

def hc1054 : HCert := HCert.splitP 4 72 hc1055 hc1056
theorem hok1054 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨72, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1054 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨72, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 72 hc1055 hc1056 (by decide) hok1055 hok1056

def hc1052 : HCert := HCert.splitP 4 71 hc1053 hc1054
theorem hok1052 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨71, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1052 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨71, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 71 hc1053 hc1054 (by decide) hok1053 hok1054

def hc1050 : HCert := HCert.splitP 4 70 hc1051 hc1052
theorem hok1050 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨70, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1050 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨70, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 70 hc1051 hc1052 (by decide) hok1051 hok1052

def hc1048 : HCert := HCert.splitP 4 69 hc1049 hc1050
theorem hok1048 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨67, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1048 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨67, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 69 hc1049 hc1050 (by decide) hok1049 hok1050

def hc1046 : HCert := HCert.splitP 4 66 hc1047 hc1048
theorem hok1046 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨66, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1046 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨66, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 66 hc1047 hc1048 (by decide) hok1047 hok1048

def hc1044 : HCert := HCert.splitP 4 65 hc1045 hc1046
theorem hok1044 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨61, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1044 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨61, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 65 hc1045 hc1046 (by decide) hok1045 hok1046

def hc1042 : HCert := HCert.splitP 4 60 hc1043 hc1044
theorem hok1042 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨60, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1042 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨60, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 60 hc1043 hc1044 (by decide) hok1043 hok1044

def hc1040 : HCert := HCert.splitP 4 59 hc1041 hc1042
theorem hok1040 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨59, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1040 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨59, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 59 hc1041 hc1042 (by decide) hok1041 hok1042

def hc1038 : HCert := HCert.splitP 4 58 hc1039 hc1040
theorem hok1038 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨58, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1038 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨58, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 58 hc1039 hc1040 (by decide) hok1039 hok1040

def hc1036 : HCert := HCert.splitP 4 57 hc1037 hc1038
theorem hok1036 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨53, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1036 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨53, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 57 hc1037 hc1038 (by decide) hok1037 hok1038

def hc1034 : HCert := HCert.splitP 4 52 hc1035 hc1036
theorem hok1034 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨52, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1034 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨52, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 52 hc1035 hc1036 (by decide) hok1035 hok1036

def hc1032 : HCert := HCert.splitP 4 51 hc1033 hc1034
theorem hok1032 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨47, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1032 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨47, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 51 hc1033 hc1034 (by decide) hok1033 hok1034

def hc1030 : HCert := HCert.splitP 4 46 hc1031 hc1032
theorem hok1030 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨46, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1030 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨46, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 46 hc1031 hc1032 (by decide) hok1031 hok1032

def hc1028 : HCert := HCert.splitP 4 45 hc1029 hc1030
theorem hok1028 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨43, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1028 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨43, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 45 hc1029 hc1030 (by decide) hok1029 hok1030

def hc1026 : HCert := HCert.splitP 4 42 hc1027 hc1028
theorem hok1026 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨42, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1026 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨42, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 42 hc1027 hc1028 (by decide) hok1027 hok1028

def hc1024 : HCert := HCert.splitP 4 41 hc1025 hc1026
theorem hok1024 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨41, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1024 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨41, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 41 hc1025 hc1026 (by decide) hok1025 hok1026

def hc1022 : HCert := HCert.splitP 4 40 hc1023 hc1024
theorem hok1022 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨40, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1022 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨40, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 40 hc1023 hc1024 (by decide) hok1023 hok1024

def hc1020 : HCert := HCert.splitP 4 39 hc1021 hc1022
theorem hok1020 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨37, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1020 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨37, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 39 hc1021 hc1022 (by decide) hok1021 hok1022

def hc1018 : HCert := HCert.splitP 4 36 hc1019 hc1020
theorem hok1018 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨36, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1018 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨36, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 36 hc1019 hc1020 (by decide) hok1019 hok1020

def hc1016 : HCert := HCert.splitP 4 35 hc1017 hc1018
theorem hok1016 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨31, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1016 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨31, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 35 hc1017 hc1018 (by decide) hok1017 hok1018

def hc1014 : HCert := HCert.splitP 4 30 hc1015 hc1016
theorem hok1014 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨30, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1014 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨30, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 30 hc1015 hc1016 (by decide) hok1015 hok1016

def hc1012 : HCert := HCert.splitP 4 29 hc1013 hc1014
theorem hok1012 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨29, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1012 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨29, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 29 hc1013 hc1014 (by decide) hok1013 hok1014

def hc1010 : HCert := HCert.splitP 4 28 hc1011 hc1012
theorem hok1010 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨28, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1010 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨28, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 28 hc1011 hc1012 (by decide) hok1011 hok1012

def hc1008 : HCert := HCert.splitP 4 27 hc1009 hc1010
theorem hok1008 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨23, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1008 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨23, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 27 hc1009 hc1010 (by decide) hok1009 hok1010

def hc1006 : HCert := HCert.splitP 4 22 hc1007 hc1008
theorem hok1006 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1006 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 22 hc1007 hc1008 (by decide) hok1007 hok1008

def hc1004 : HCert := HCert.splitP 4 21 hc1005 hc1006
theorem hok1004 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨19, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1004 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨19, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 21 hc1005 hc1006 (by decide) hok1005 hok1006

def hc1003 : HCert := HCert.tight 4 hc1004
theorem hok1003 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨19, none, 1, none⟩, ⟨15, none, 1, none⟩] hc1003 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨19, none, 1, none⟩, ⟨15, none, 1, none⟩] 4 hc1004 (by decide) hok1004

def hc1002 : HCert := HCert.tight 3 hc1003
theorem hok1002 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc1002 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, (some 18), 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 hc1003 (by decide) hok1003

def hc1749 : HCert := HCert.splitP 3 28 hc1750 hc1751
theorem hok1749 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨28, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc1749 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨28, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 28 hc1750 hc1751 (by decide) hok1750 hok1751

def hc1747 : HCert := HCert.splitP 3 27 hc1748 hc1749
theorem hok1747 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨23, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc1747 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨23, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 27 hc1748 hc1749 (by decide) hok1748 hok1749

def hc1745 : HCert := HCert.splitP 3 22 hc1746 hc1747
theorem hok1745 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨22, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc1745 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨22, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 22 hc1746 hc1747 (by decide) hok1746 hok1747

def hc1743 : HCert := HCert.splitP 3 21 hc1744 hc1745
theorem hok1743 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨19, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc1743 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨19, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 21 hc1744 hc1745 (by decide) hok1744 hok1745

def hc1001 : HCert := HCert.splitP 3 18 hc1002 hc1743
theorem hok1001 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc1001 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨18, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 18 hc1002 hc1743 (by decide) hok1002 hok1743

def hc999 : HCert := HCert.splitP 3 17 hc1000 hc1001
theorem hok999 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨17, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc999 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨17, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 17 hc1000 hc1001 (by decide) hok1000 hok1001

def hc478 : HCert := HCert.splitP 3 16 hc479 hc999
theorem hok478 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc478 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 16 hc479 hc999 (by decide) hok479 hok999

def hc476 : HCert := HCert.splitP 3 15 hc477 hc478
theorem hok476 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] hc476 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 15 hc477 hc478 (by decide) hok477 hok478

def hc475 : HCert := HCert.tight 4 hc476
theorem hok475 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨10, none, 1, none⟩] hc475 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨10, none, 1, none⟩] 4 hc476 (by decide) hok476

def hc474 : HCert := HCert.tight 3 hc475
theorem hok474 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨13, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc474 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨13, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 3 hc475 (by decide) hok475

def hc473 : HCert := HCert.tight 2 hc474
theorem hok473 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc473 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 2 hc474 (by decide) hok474

def hc1777 : HCert := HCert.splitE 1 2 hc1778 hc1779
theorem hok1777 : checkH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc1777 = true :=
  @splitE_okH holes [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] 1 2 hc1778 hc1779 (by decide) hok1778 hok1779

def hc1775 : HCert := HCert.splitE 0 3 hc1776 hc1777
theorem hok1775 : checkH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc1775 = true :=
  @splitE_okH holes [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] 0 3 hc1776 hc1777 (by decide) hok1776 hok1777

def hc1773 : HCert := HCert.splitE 0 2 hc1774 hc1775
theorem hok1773 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc1773 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] 0 2 hc1774 hc1775 (by decide) hok1774 hok1775

def hc1771 : HCert := HCert.splitE 2 1 hc1772 hc1773
theorem hok1771 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc1771 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] 2 1 hc1772 hc1773 (by decide) hok1772 hok1773

def hc1769 : HCert := HCert.splitE 1 1 hc1770 hc1771
theorem hok1769 : checkH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc1769 = true :=
  @splitE_okH holes [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] 1 1 hc1770 hc1771 (by decide) hok1770 hok1771

def hc1767 : HCert := HCert.splitE 0 1 hc1768 hc1769
theorem hok1767 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] hc1767 = true :=
  @splitE_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] 0 1 hc1768 hc1769 (by decide) hok1768 hok1769

def hc1765 : HCert := HCert.splitP 5 27 hc1766 hc1767
theorem hok1765 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨23, none, 1, none⟩] hc1765 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨23, none, 1, none⟩] 5 27 hc1766 hc1767 (by decide) hok1766 hok1767

def hc1764 : HCert := HCert.tight 4 hc1765
theorem hok1764 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1764 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 hc1765 (by decide) hok1765

def hc1762 : HCert := HCert.splitP 4 21 hc1763 hc1764
theorem hok1762 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩, ⟨20, none, 1, none⟩] hc1762 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩, ⟨20, none, 1, none⟩] 4 21 hc1763 hc1764 (by decide) hok1763 hok1764

def hc1761 : HCert := HCert.tight 4 hc1762
theorem hok1761 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩, ⟨19, none, 1, none⟩] hc1761 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 hc1762 (by decide) hok1762

def hc1760 : HCert := HCert.tight 3 hc1761
theorem hok1760 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc1760 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 hc1761 (by decide) hok1761

def hc1758 : HCert := HCert.splitP 3 17 hc1759 hc1760
theorem hok1758 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] hc1758 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 3 17 hc1759 hc1760 (by decide) hok1759 hok1760

def hc1757 : HCert := HCert.tight 4 hc1758
theorem hok1757 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨10, none, 1, none⟩] hc1757 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨10, none, 1, none⟩] 4 hc1758 (by decide) hok1758

def hc1756 : HCert := HCert.tight 3 hc1757
theorem hok1756 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc1756 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨17, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 3 hc1757 (by decide) hok1757

def hc1755 : HCert := HCert.tight 2 hc1756
theorem hok1755 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc1755 = true :=
  @tight_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 2 hc1756 (by decide) hok1756

def hc1754 : HCert := HCert.splitP 2 16 hc1755 hc1780
theorem hok1754 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc1754 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨16, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 2 16 hc1755 hc1780 (by decide) hok1755 hok1780

def hc1752 : HCert := HCert.splitP 2 15 hc1753 hc1754
theorem hok1752 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨13, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc1752 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨13, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 2 15 hc1753 hc1754 (by decide) hok1753 hok1754

def hc472 : HCert := HCert.splitP 2 12 hc473 hc1752
theorem hok472 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc472 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 2 12 hc473 hc1752 (by decide) hok473 hok1752

def hc470 : HCert := HCert.splitP 2 11 hc471 hc472
theorem hok470 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨11, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc470 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨11, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 2 11 hc471 hc472 (by decide) hok471 hok472

def hc2 : HCert := HCert.splitP 2 10 hc3 hc470
theorem hok2 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc2 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 2 10 hc3 hc470 (by decide) hok3 hok470

def hc0 : HCert := HCert.splitP 2 9 hc1 hc2
theorem hok0 : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc0 = true :=
  @splitP_okH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] 2 9 hc1 hc2 (by decide) hok1 hok2

/-- The whole certificate with holes on the open box. -/
theorem cert_ok : checkH holes [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩, ⟨9, none, 1, none⟩, ⟨10, none, 1, none⟩] hc0 = true := hok0

end LibAOmega6Q7TBox

#print axioms LibAOmega6Q7TBox.cert_ok
